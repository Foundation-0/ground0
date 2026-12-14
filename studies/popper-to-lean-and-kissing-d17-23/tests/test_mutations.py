#!/usr/bin/env python3
"""Strict non-vacuous mutation test suite for the d=17..23 kissing atlas
and the Popper Machine -> Pure-Init Lean 4.36.0 study.

Every mutation copies the study directory into an isolated temporary folder,
applies a targeted mathematical, logical, purity, or checksum corruption, and
verifies that `python/verify_all.py` rejects it with `VerificationError`.

Stdlib-only, zero bare asserts, deterministic JSON output across
`-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile

STUDY_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(STUDY_ROOT / "python"))
import verify_all  # noqa: E402


class MutationTestFailure(RuntimeError):
    """Raised if any mutation survives or baseline fails (never uses bare assert)."""


def load_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def save_json(path, obj):
    path.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def mutate_d17_ub_tightened(root):
    p = root / "certificates" / "kissing_d17_23_certs.json"
    data = load_json(p)
    data[0]["upper_bound"] = 12217
    save_json(p, data)


def mutate_d23_ub_relaxed(root):
    p = root / "certificates" / "kissing_d17_23_certs.json"
    data = load_json(p)
    data[6]["upper_bound"] = 128096
    save_json(p, data)


def mutate_d23_coeff_perturbed(root):
    p = root / "certificates" / "kissing_d17_23_certs.json"
    data = load_json(p)
    data[6]["coeffs"][3][0] += 1
    save_json(p, data)


def mutate_d20_nonzero_remainder(root):
    p = root / "certificates" / "kissing_d17_23_certs.json"
    data = load_json(p)
    data[3]["R"] = [[1, 1000000]]
    save_json(p, data)


def mutate_d19_right_lin_invalid(root):
    p = root / "certificates" / "kissing_d17_23_certs.json"
    data = load_json(p)
    data[2]["right_lin"][0] = [1, 3]
    save_json(p, data)


def mutate_lean_d23_cnum_mismatch(root):
    p = root / "lean" / "KissingD17To23.lean"
    txt = p.read_text(encoding="utf-8")
    target = "ub := 128095"
    if target not in txt:
        raise MutationTestFailure("expected d=23 ub literal missing")
    p.write_text(txt.replace(target, "ub := 128096", 1), encoding="utf-8")


def mutate_fwht_spike_not_mc(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][0]["x"][0] = 15
    save_json(p, data)


def mutate_fwht_selfdual_broken(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][1]["x"][0] = 2
    save_json(p, data)


def mutate_primorial_composite_factor(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][2]["factors"][0] = [4, 1]
    save_json(p, data)


def mutate_abundant_sigma_forged(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][3]["exact_values"]["sigma"] += 1
    save_json(p, data)


def mutate_erdos_straus_wrong_min_x(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    # 526681 has minimal x = 131682; lowering to 131681 breaks identity
    data["refuted_empirical_survivors"][5]["es_min_x"] = 131681
    save_json(p, data)


def mutate_erdos_straus_fake_higher_min_x(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    # Raising es_min_x to 131683 must trigger non-existence check failure at x=131682
    data["refuted_empirical_survivors"][5]["es_min_x"] = 131683
    save_json(p, data)


def mutate_coprime_not_coprime(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][8]["a"] = 4
    data["refuted_empirical_survivors"][8]["b"] = 6436339
    save_json(p, data)


def mutate_sidon_not_sidon(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][9]["elems"] = [1, 2, 3, 4]
    save_json(p, data)


def mutate_css_hamming_break_orthogonality(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    data["refuted_empirical_survivors"][11]["hx"][0] ^= 1
    save_json(p, data)


def mutate_css_surface_break_distance(root):
    p = root / "certificates" / "popper_escalation_witnesses.json"
    data = load_json(p)
    # Dropping one X-stabilizer collapses Z-distance below 5 and rank below 12
    data["refuted_empirical_survivors"][12]["hx"].pop()
    save_json(p, data)


def mutate_lean_inject_sorry(root):
    p = root / "lean" / "PopperSurvivors.lean"
    p.write_text(p.read_text(encoding="utf-8") + "\n-- test\ntheorem bogus : True := by sorry\n", encoding="utf-8")


def mutate_lean_inject_native_decide(root):
    p = root / "lean" / "KissingD17To23.lean"
    p.write_text(
        p.read_text(encoding="utf-8") + "\ntheorem bogus_nd : 1 = 1 := by native_decide\n",
        encoding="utf-8",
    )


def mutate_verify_axioms_missing_theorem(root):
    p = root / "lean" / "VerifyAxioms.lean"
    lines = p.read_text(encoding="utf-8").splitlines()
    p.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")


def mutate_axioms_manifest_classical_choice(root):
    p = root / "lean" / "axioms_manifest.txt"
    lines = p.read_text(encoding="utf-8").splitlines()
    lines[0] = "'PopperLeanKissing.KissingD17To23.cert_valid_implies_nonpos' depends on axioms: [propext, Classical.choice]"
    p.write_text("\n".join(lines) + "\n", encoding="utf-8")


def mutate_sha256sums_corrupted(root):
    p = root / "SHA256SUMS"
    txt = p.read_text(encoding="utf-8")
    flipped = ("1" if txt[0] == "0" else "0") + txt[1:]
    p.write_text(flipped, encoding="utf-8")


MUTATIONS = (
    ("d17_ub_tightened", mutate_d17_ub_tightened, False, False),
    ("d23_ub_relaxed", mutate_d23_ub_relaxed, False, False),
    ("d23_coeff_perturbed", mutate_d23_coeff_perturbed, False, False),
    ("d20_nonzero_remainder", mutate_d20_nonzero_remainder, False, False),
    ("d19_right_lin_invalid", mutate_d19_right_lin_invalid, False, False),
    ("lean_d23_cnum_mismatch", mutate_lean_d23_cnum_mismatch, False, False),
    ("fwht_spike_not_mc", mutate_fwht_spike_not_mc, False, False),
    ("fwht_selfdual_broken", mutate_fwht_selfdual_broken, False, False),
    ("primorial_composite_factor", mutate_primorial_composite_factor, False, False),
    ("abundant_sigma_forged", mutate_abundant_sigma_forged, False, False),
    ("erdos_straus_wrong_min_x", mutate_erdos_straus_wrong_min_x, False, False),
    ("erdos_straus_fake_higher_min_x", mutate_erdos_straus_fake_higher_min_x, False, False),
    ("coprime_not_coprime", mutate_coprime_not_coprime, False, False),
    ("sidon_not_sidon", mutate_sidon_not_sidon, False, False),
    ("css_hamming_break_orthogonality", mutate_css_hamming_break_orthogonality, False, False),
    ("css_surface_break_distance", mutate_css_surface_break_distance, False, False),
    ("lean_inject_sorry", mutate_lean_inject_sorry, False, False),
    ("lean_inject_native_decide", mutate_lean_inject_native_decide, False, False),
    ("verify_axioms_missing_theorem", mutate_verify_axioms_missing_theorem, False, False),
    ("axioms_manifest_classical_choice", mutate_axioms_manifest_classical_choice, True, False),
    ("sha256sums_corrupted", mutate_sha256sums_corrupted, False, True),
)


def run_suite(study_root, skip_manifest=False, skip_checksums=False):
    baseline = verify_all.verify_all(
        study_root, skip_manifest=skip_manifest, skip_checksums=skip_checksums, do_build=False
    )
    if baseline.get("verdict") != "PASS":
        raise MutationTestFailure("baseline verification did not pass")

    results = []
    killed = 0
    total = 0
    for name, fn, needs_manifest, needs_checksums in MUTATIONS:
        if needs_manifest and skip_manifest:
            continue
        if needs_checksums and skip_checksums:
            continue
        total += 1
        with tempfile.TemporaryDirectory(prefix="popper_mut_") as tmp:
            work = Path(tmp) / "study"
            shutil.copytree(
                study_root,
                work,
                ignore=shutil.ignore_patterns(".lake", "__pycache__", "*.pyc"),
            )
            fn(work)
            survived = False
            reason = ""
            try:
                verify_all.verify_all(
                    work,
                    skip_manifest=skip_manifest,
                    skip_checksums=(skip_checksums or not needs_checksums),
                    do_build=False,
                )
                survived = True
            except verify_all.VerificationError as exc:
                reason = str(exc)
            if survived:
                raise MutationTestFailure(f"mutation survived: {name}")
            killed += 1
            results.append({"mutation": name, "killed": True, "reason": reason})

    return {
        "verdict": "PASS",
        "mutations_killed": killed,
        "mutations_total": total,
        "details": results,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description="Run strict non-vacuous mutation suite.")
    parser.add_argument("--study-root", type=Path, default=STUDY_ROOT)
    parser.add_argument("--skip-manifest", action="store_true")
    parser.add_argument("--skip-checksums", action="store_true")
    args = parser.parse_args(argv)
    try:
        out = run_suite(
            args.study_root.resolve(),
            skip_manifest=args.skip_manifest,
            skip_checksums=args.skip_checksums,
        )
    except (MutationTestFailure, verify_all.VerificationError) as exc:
        print(json.dumps({"verdict": "FAIL", "error": str(exc)}, indent=2, sort_keys=True))
        return 1
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
