#!/usr/bin/env python3
"""Deterministic Pure-Init Lean 4.36.0 package verifier for Foundation-0/ground0.

Static mode checks package layout, source purity, theorem-to-VerifyAxioms parity,
and axiom-manifest allowlists with identical output across -I -B, -I -O -B, and
-I -B -W error. With --build, copies each package into a temporary directory,
runs isolated `lake build`, `lake env lean VerifyAxioms.lean`, and
`leanchecker --fresh` on every compiled module without touching the repo tree.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGES_DIR = ROOT / "packages"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
ALLOWED_OPTIONS = frozenset({"maxRecDepth", "maxHeartbeats", "linter.unusedSimpArgs"})
FORBIDDEN_WORDS = (
    "axiom",
    "opaque",
    "unsafe",
    "partial",
    "noncomputable",
    "extern",
    "implemented_by",
    "csimp",
    "native_decide",
    "bv_decide",
    "sorry",
    "admit",
    "lemma",
    "example",
    "Classical.choice",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)
FORBIDDEN_COMMANDS = ("#eval", "#reduce", "run_cmd", "run_meta")

NS_DECL_RE = re.compile(
    r"(?m)^(?P<indent>[ \t]*)(?:(?P<kind>namespace|section|end)\s+(?P<name>[A-Za-z0-9_.]+)"
    r"|(?P<priv>private\s+)?theorem\s+(?P<tname>[A-Za-z0-9_.']+))\b"
)
PRINT_AX_RE = re.compile(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$")
IMPORT_RE = re.compile(r"(?m)^\s*import\s+([A-Za-z0-9_.]+)\s*$")
SET_OPT_RE = re.compile(r"(?m)^\s*set_option\s+([A-Za-z0-9_.]+)\b")
AX_NONE_RE = re.compile(r"^(?:info: [^:]+:\d+:\d+:\s*)?'([^']+)' does not depend on any axioms$")
AX_LIST_RE = re.compile(r"^(?:info: [^:]+:\d+:\d+:\s*)?'([^']+)' depends on axioms: \[([^\]]+)\]$")
LAKE_LIB_RE = re.compile(r'(?m)^\[\[lean_lib\]\]\s*\nname\s*=\s*"([A-Za-z0-9_]+)"')


def strip_lean_comments_and_strings(text: str) -> str:
    """Replace Lean comments and string literals with spaces preserving newlines."""
    out = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line = False
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(" ")
                out.append("\n" if nxt == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def extract_theorem_names(code: str) -> tuple[list[str], list[str]]:
    """Return (public_fq_names, private_fq_names) tracking Lean namespaces/sections."""
    public_names: list[str] = []
    private_names: list[str] = []
    scope_stack: list[tuple[str, str]] = []
    for m in NS_DECL_RE.finditer(code):
        kind = m.group("kind")
        if kind in ("namespace", "section"):
            scope_stack.append((kind, m.group("name")))
        elif kind == "end":
            end_name = m.group("name")
            for idx in range(len(scope_stack) - 1, -1, -1):
                if scope_stack[idx][1] == end_name:
                    del scope_stack[idx:]
                    break
        else:
            ns_parts = [n for k, n in scope_stack if k == "namespace"]
            tname = m.group("tname")
            fq = ".".join(ns_parts + [tname]) if ns_parts else tname
            if m.group("priv"):
                private_names.append(fq)
            else:
                public_names.append(fq)
    return public_names, private_names


def parse_axiom_lines(stdout: str, pkg_slug: str) -> tuple[list[str], dict[str, int]]:
    """Parse `lake env lean VerifyAxioms.lean` output and validate allowed axioms."""
    names: list[str] = []
    buckets = {"zero_axioms": 0, "propext_only": 0, "quot_only": 0, "propext_quot": 0}
    for lineno, line in enumerate(stdout.splitlines(), 1):
        if not line.strip():
            continue
        m_none = AX_NONE_RE.match(line)
        if m_none:
            names.append(m_none.group(1))
            buckets["zero_axioms"] += 1
            continue
        m_list = AX_LIST_RE.match(line)
        if m_list:
            tname = m_list.group(1)
            raw_axs = [x.strip() for x in m_list.group(2).split(",") if x.strip()]
            ax_set = set(raw_axs)
            disallowed = sorted(ax_set - ALLOWED_AXIOMS)
            if disallowed:
                raise ValueError(f"{pkg_slug}: disallowed axioms on {tname}: {disallowed}")
            names.append(tname)
            if ax_set == {"propext"}:
                buckets["propext_only"] += 1
            elif ax_set == {"Quot.sound"}:
                buckets["quot_only"] += 1
            elif ax_set == {"propext", "Quot.sound"}:
                buckets["propext_quot"] += 1
            else:
                raise ValueError(f"{pkg_slug}: unexpected axiom subset on {tname}: {sorted(ax_set)}")
            continue
        raise ValueError(f"{pkg_slug}: unparsed VerifyAxioms output line {lineno}: {line}")
    return names, buckets


def validate_package_static(pkg_dir: Path) -> dict[str, object]:
    slug = pkg_dir.name
    for req in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "VerifyAxioms.lean", "LICENSE", "README.md"):
        if not (pkg_dir / req).is_file():
            raise ValueError(f"{slug}: missing required file {req}")

    for item in sorted(pkg_dir.rglob("*")):
        if item.is_symlink():
            raise ValueError(f"{slug}: symlink forbidden: {item.relative_to(ROOT)}")
        if ".lake" in item.parts or "__pycache__" in item.parts or item.suffix in (".pyc", ".pyo", ".olean", ".ilean"):
            raise ValueError(f"{slug}: build/bytecode artifact forbidden: {item.relative_to(ROOT)}")
        if item.is_file():
            raw = item.read_bytes()
            if raw.startswith(b"\x7fELF"):
                raise ValueError(f"{slug}: ELF binary forbidden: {item.relative_to(ROOT)}")
            if b"\r" in raw:
                raise ValueError(f"{slug}: CRLF forbidden: {item.relative_to(ROOT)}")
            raw.decode("utf-8")

    tc = (pkg_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    if tc != EXPECTED_TOOLCHAIN:
        raise ValueError(f"{slug}: lean-toolchain {tc!r} != {EXPECTED_TOOLCHAIN!r}")

    lm = json.loads((pkg_dir / "lake-manifest.json").read_text(encoding="utf-8"))
    if lm.get("packages") != []:
        raise ValueError(f"{slug}: lake-manifest.json must have empty packages list")

    lakefile_txt = (pkg_dir / "lakefile.toml").read_text(encoding="utf-8")
    libs = LAKE_LIB_RE.findall(lakefile_txt)
    if "VerifyAxioms" not in libs or len(libs) < 2:
        raise ValueError(f"{slug}: unexpected lakefile.toml targets {libs}")
    proof_libs = [x for x in libs if x != "VerifyAxioms"]

    all_public: list[str] = []
    all_private: list[str] = []
    for mod in proof_libs:
        mod_path = pkg_dir / f"{mod}.lean"
        if not mod_path.is_file():
            raise ValueError(f"{slug}: missing module file {mod}.lean")
        code = strip_lean_comments_and_strings(mod_path.read_text(encoding="utf-8"))
        imports = IMPORT_RE.findall(code)
        allowed_imports = {"Init"} | (set(proof_libs) - {mod})
        bad_imports = [imp for imp in imports if imp not in allowed_imports]
        if bad_imports:
            raise ValueError(f"{slug}/{mod}.lean: non-Init/non-local imports forbidden: {bad_imports}")
        for opt in SET_OPT_RE.findall(code):
            if opt not in ALLOWED_OPTIONS:
                raise ValueError(f"{slug}/{mod}.lean: disallowed set_option {opt}")
        for word in FORBIDDEN_WORDS:
            if re.search(rf"(?<![A-Za-z0-9_.']){re.escape(word)}(?![A-Za-z0-9_.'])", code):
                raise ValueError(f"{slug}/{mod}.lean: forbidden token {word!r}")
        for cmd in FORBIDDEN_COMMANDS:
            if cmd in code:
                raise ValueError(f"{slug}/{mod}.lean: forbidden command {cmd!r}")
        pub, priv = extract_theorem_names(code)
        if not pub:
            raise ValueError(f"{slug}/{mod}.lean: 0 public theorems found")
        all_public.extend(pub)
        all_private.extend(priv)

    va_code = strip_lean_comments_and_strings((pkg_dir / "VerifyAxioms.lean").read_text(encoding="utf-8"))
    va_imports = IMPORT_RE.findall(va_code)
    if set(va_imports) != set(proof_libs) or len(va_imports) != len(proof_libs):
        raise ValueError(f"{slug}/VerifyAxioms.lean: imports {va_imports} != {proof_libs}")
    va_queries = PRINT_AX_RE.findall(va_code)
    if len(set(va_queries)) != len(va_queries):
        raise ValueError(f"{slug}/VerifyAxioms.lean: duplicate #print axioms query")
    if set(va_queries) != set(all_public) or len(va_queries) != len(all_public):
        missing = sorted(set(all_public) - set(va_queries))
        extra = sorted(set(va_queries) - set(all_public))
        raise ValueError(f"{slug}: theorem/VerifyAxioms mismatch missing={missing[:5]} extra={extra[:5]}")

    ax_manifest_path = pkg_dir / "axioms_manifest.txt"
    buckets: dict[str, int] = {}
    manifest_sha256 = None
    if ax_manifest_path.is_file():
        manifest_txt = ax_manifest_path.read_text(encoding="utf-8")
        ax_names, buckets = parse_axiom_lines(manifest_txt, slug)
        if ax_names != va_queries:
            raise ValueError(f"{slug}: axioms_manifest.txt order/names diverge from VerifyAxioms.lean ({len(ax_names)} vs {len(va_queries)})")
        manifest_sha256 = hashlib.sha256(manifest_txt.encode("utf-8")).hexdigest()

    return {
        "slug": slug,
        "modules": proof_libs,
        "targets": libs,
        "public_theorems": len(all_public),
        "private_theorems": len(all_private),
        "buckets": buckets,
        "manifest_sha256": manifest_sha256,
    }


def resolve_leanchecker() -> str:
    found = shutil.which("leanchecker")
    if found:
        return found
    local_bin = Path.home() / ".local" / "bin" / "leanchecker"
    if local_bin.exists():
        return str(local_bin)
    elan_bin = Path.home() / ".elan" / "bin" / "leanchecker"
    if elan_bin.exists():
        return str(elan_bin)
    raise FileNotFoundError("leanchecker binary not found in PATH or user toolchain")


def run_build_and_kernel_replay(pkg_dir: Path, targets: list[str], write_manifest: bool) -> tuple[str, int]:
    leanchecker = resolve_leanchecker()
    env = dict(os.environ)
    env["LEAN_NUM_THREADS"] = "1"
    env["OMP_NUM_THREADS"] = "1"

    with tempfile.TemporaryDirectory(prefix=f"ground0_{pkg_dir.name}_") as td:
        proj = Path(td) / "proj"
        shutil.copytree(pkg_dir, proj, ignore=shutil.ignore_patterns(".lake", "__pycache__"))

        bld = subprocess.run(["lake", "build"], cwd=proj, env=env, capture_output=True, text=True)
        if bld.returncode != 0:
            raise RuntimeError(f"{pkg_dir.name}: lake build failed rc={bld.returncode}\n{bld.stdout}\n{bld.stderr}")
        if bld.stderr.strip():
            raise RuntimeError(f"{pkg_dir.name}: lake build emitted stderr:\n{bld.stderr}")
        if re.search(r"(?m)^warning:", bld.stdout):
            raise RuntimeError(f"{pkg_dir.name}: lake build emitted warnings:\n{bld.stdout}")

        ax = subprocess.run(["lake", "env", "lean", "VerifyAxioms.lean"], cwd=proj, env=env, capture_output=True, text=True)
        if ax.returncode != 0 or ax.stderr.strip():
            raise RuntimeError(f"{pkg_dir.name}: VerifyAxioms.lean failed rc={ax.returncode} stderr={ax.stderr!r}")
        parse_axiom_lines(ax.stdout, pkg_dir.name)

        manifest_path = pkg_dir / "axioms_manifest.txt"
        if write_manifest:
            manifest_path.write_text(ax.stdout, encoding="utf-8")
        else:
            if not manifest_path.is_file():
                raise FileNotFoundError(f"{pkg_dir.name}: missing axioms_manifest.txt")
            expected = manifest_path.read_text(encoding="utf-8")
            if ax.stdout != expected:
                raise RuntimeError(f"{pkg_dir.name}: VerifyAxioms.lean stdout != axioms_manifest.txt")

        replayed = 0
        for mod in targets:
            lc = subprocess.run(["lake", "env", leanchecker, "--fresh", mod], cwd=proj, env=env, capture_output=True, text=True)
            if lc.returncode != 0 or lc.stdout.strip() or lc.stderr.strip():
                raise RuntimeError(
                    f"{pkg_dir.name}: leanchecker --fresh {mod} failed rc={lc.returncode} "
                    f"stdout={lc.stdout!r} stderr={lc.stderr!r}"
                )
            replayed += 1
        return hashlib.sha256(ax.stdout.encode("utf-8")).hexdigest(), replayed


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Foundation-0/ground0 Pure-Init Lean 4.36.0 packages.")
    parser.add_argument("--package", action="append", default=[], help="Restrict verification to specific package slug(s).")
    parser.add_argument("--build", action="store_true", help="Run isolated lake build, VerifyAxioms, and leanchecker --fresh.")
    parser.add_argument("--write-manifests", action="store_true", help="Write axioms_manifest.txt from live VerifyAxioms.lean output.")
    parser.add_argument("--jobs", type=int, default=1, help="Concurrent packages when running --build.")
    args = parser.parse_args()

    if not PACKAGES_DIR.is_dir():
        print("packages directory missing", file=sys.stderr)
        return 1

    all_pkgs = sorted(p for p in PACKAGES_DIR.iterdir() if p.is_dir())
    if args.package:
        wanted = set(args.package)
        pkgs = [p for p in all_pkgs if p.name in wanted]
        missing = sorted(wanted - {p.name for p in pkgs})
        if missing:
            print(f"unknown package(s): {missing}", file=sys.stderr)
            return 1
    else:
        pkgs = all_pkgs

    if not pkgs:
        print("no packages found", file=sys.stderr)
        return 1

    summaries: dict[str, dict[str, object]] = {}
    for p in pkgs:
        info = validate_package_static(p)
        if not args.build and not args.write_manifests and info["manifest_sha256"] is None:
            raise ValueError(f"{p.name}: missing axioms_manifest.txt")
        summaries[p.name] = info

    if args.build or args.write_manifests:
        jobs = max(1, min(args.jobs, len(pkgs)))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = {
                pool.submit(run_build_and_kernel_replay, p, summaries[p.name]["targets"], args.write_manifests): p.name
                for p in pkgs
            }
            for fut in as_completed(futs):
                slug = futs[fut]
                sha, replayed = fut.result()
                summaries[slug]["live_manifest_sha256"] = sha
                summaries[slug]["leanchecker_modules"] = replayed
                if args.write_manifests:
                    refreshed = validate_package_static(PACKAGES_DIR / slug)
                    refreshed["live_manifest_sha256"] = sha
                    refreshed["leanchecker_modules"] = replayed
                    summaries[slug] = refreshed

    total_pub = sum(int(summaries[p.name]["public_theorems"]) for p in pkgs)
    total_priv = sum(int(summaries[p.name]["private_theorems"]) for p in pkgs)
    total_zero = sum(int(summaries[p.name]["buckets"].get("zero_axioms", 0)) for p in pkgs)
    total_p = sum(int(summaries[p.name]["buckets"].get("propext_only", 0)) for p in pkgs)
    total_q = sum(int(summaries[p.name]["buckets"].get("quot_only", 0)) for p in pkgs)
    total_pq = sum(int(summaries[p.name]["buckets"].get("propext_quot", 0)) for p in pkgs)
    total_replayed = sum(int(summaries[p.name].get("leanchecker_modules", 0)) for p in pkgs)

    report = {
        "toolchain": EXPECTED_TOOLCHAIN,
        "packages_checked": len(pkgs),
        "public_theorems": total_pub,
        "private_theorems": total_priv,
        "axiom_breakdown": {
            "zero_axioms": total_zero,
            "propext_only": total_p,
            "quot_only": total_q,
            "propext_quot": total_pq,
            "disallowed": 0,
        },
        "leanchecker_modules_replayed": total_replayed,
        "packages": [
            {
                "slug": p.name,
                "modules": summaries[p.name]["modules"],
                "public_theorems": summaries[p.name]["public_theorems"],
                "private_theorems": summaries[p.name]["private_theorems"],
                "buckets": summaries[p.name]["buckets"],
                "axioms_manifest_sha256": summaries[p.name]["manifest_sha256"],
                "leanchecker_modules": summaries[p.name].get("leanchecker_modules", 0),
            }
            for p in pkgs
        ],
        "verdict": "PASS",
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
