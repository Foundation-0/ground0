#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for the Foundation-0/ground0 ledger.

Exit status 0 means PASS. Every failure is reported as a sorted, stable finding
code so repeated isolated runs emit byte-identical output.
"""

import hashlib
import json
import re
import sys
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER = "Foundation-0/ground0"
LABEL = "preservation-critical"
MANIFEST = "PROVENANCE_MANIFEST.json"
SUMS = "SHA256SUMS"
ROOT_FILES = ("LICENSE", "README.md", "INDEX.md", "PRESERVATION_POLICY.md", MANIFEST, SUMS)
TOPIC_RE = re.compile(r"^[0-9]{2}-[a-z0-9]+(?:-[a-z0-9]+)*$")
TS_RE = re.compile(r"^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
SLUG_RE = re.compile(r"^[a-z0-9]+(?:-[a-z0-9]+)*$")
GH_URL_RE = re.compile(r"https://github\.com/([A-Za-z0-9_.-]+)/([A-Za-z0-9_.-]+)")
TIERS = ("N1", "N2")
ORACLES = ("C11", "CUDA", "Lean4", "empirical", "exact-Q", "methodology")
STATES = ("on-main", "pull-request-head-pending-merge")
ENTRY_FIELDS = (
    "slug", "title", "topic_folder", "original_published_utc", "author_date_utc",
    "committer_date_utc", "origin_repo", "origin_commit_sha", "origin_commit_url",
    "origin_ref", "merge_status", "pull_request_url", "preservation_tag",
    "preservation_tag_url", "preservation_label", "key_files", "key_file_permalinks",
    "license", "novelty_tier", "oracle_type", "theorem_count", "summary",
    "verification_summary", "novelty_scope",
)
OPTIONAL_ENTRY_FIELDS = ("current_home",)
CURRENT_HOME_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/[A-Za-z0-9_./-]+$")

# Forbidden-token patterns are assembled from fragments so this scanner never
# matches its own source when it sweeps every tracked file, including itself.
_SLASH = chr(47)
INTERNAL_IDS = (
    ("internal_track", r"Track\s+S[0-9]"),
    ("internal_track_slug", r"track-s[0-9]"),
    ("internal_session", r"\bS2[4-9][0-9]\b"),
    ("internal_strike", r"\bSTRIKE-[0-9]"),
    ("internal_experiment", r"\bEXP-Q[0-9]"),
    ("internal_kg", r"\bKG-[0-9]"),
    ("internal_sop", r"\bSOP-[0-9]"),
    ("internal_cs", r"\bCS-[0-9]"),
    ("internal_audit", r"\bAUDIT-[0-9]"),
    ("internal_issue", r"#45[0-9][0-9]"),
    ("internal_lock", r"\bLOCK-C[0-9]"),
)
HOST_PATHS = (
    ("unix_home_path", _SLASH + "ho" + "me" + _SLASH + r"[A-Za-z0-9._-]+"),
    ("macos_users_path", _SLASH + "Us" + "ers" + _SLASH + r"[A-Za-z0-9._-]+"),
    ("root_home_path", _SLASH + "ro" + "ot" + _SLASH + r"[A-Za-z0-9._-]+"),
    ("tilde_home_path", r"(?:^|[\s(`\"'])~" + _SLASH + r"[A-Za-z0-9._-]+"),
)
CREDENTIALS = (
    ("github_classic_pat", "gh" + "p_" + r"[A-Za-z0-9]{20,}"),
    ("github_oauth_token", "gh" + "o_" + r"[A-Za-z0-9]{20,}"),
    ("github_fine_grained_pat", "github_" + "pat_" + r"[A-Za-z0-9_]{20,}"),
    ("aws_access_key", "AK" + "IA" + r"[0-9A-Z]{16}"),
    ("private_key_block", "-----BEGIN " + r"(?:RSA |EC |OPENSSH )?PRIVATE KEY-----"),
)
LOCAL_URLS = (
    ("loopback_name", "local" + "host"),
    ("loopback_v4", r"127\.0\.0\.1"),
    ("unspecified_v4", r"\b0\.0\.0\.0\b"),
    ("file_scheme", "file:" + _SLASH + _SLASH),
)
SCAN_GROUPS = (INTERNAL_IDS, HOST_PATHS, CREDENTIALS, LOCAL_URLS)


def canonical(obj):
    return json.dumps(obj, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


class Report:
    def __init__(self):
        self.findings = []
        self.checks = 0

    def check(self, condition, code, detail):
        self.checks += 1
        if not condition:
            self.findings.append((code, str(detail)))
        return bool(condition)

    def fail(self, code, detail):
        self.checks += 1
        self.findings.append((code, str(detail)))


def tracked_files():
    out = []
    for p in sorted(ROOT.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(ROOT).as_posix()
        if rel.startswith(".git/") or "__pycache__" in rel or rel.endswith(".pyc"):
            continue
        out.append(rel)
    return sorted(out)


def is_timestamp(value):
    if not isinstance(value, str) or TS_RE.match(value) is None:
        return False
    try:
        datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        return False
    return True


def load_json(rel, rep):
    path = ROOT / rel
    if not path.is_file():
        rep.fail("missing_file", rel)
        return None
    raw = path.read_bytes()
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError:
        rep.fail("not_utf8", rel)
        return None
    try:
        data = json.loads(text)
    except ValueError as exc:
        rep.fail("invalid_json", "%s: %s" % (rel, exc))
        return None
    rep.check(text == canonical(data), "non_canonical_json", rel)
    return data


def check_entry(e, rep, where, allowed_homes=None):
    if not isinstance(e, dict):
        rep.fail("entry_not_object", where)
        return
    tag = e.get("slug", "<no-slug>")
    for field in ENTRY_FIELDS:
        rep.check(field in e, "entry_missing_field", "%s/%s" % (tag, field))
    extra_fields = sorted(set(e) - set(ENTRY_FIELDS) - set(OPTIONAL_ENTRY_FIELDS))
    rep.check(not extra_fields, "entry_field_set", "%s/%r" % (tag, extra_fields))
    if "current_home" in e:
        ch = e.get("current_home")
        valid_ch = (
            isinstance(ch, str)
            and CURRENT_HOME_RE.match(ch) is not None
            and ".." not in ch.split("/")
            and not ch.endswith("/")
        )
        rep.check(valid_ch, "bad_current_home", "%s=%r" % (tag, ch))
        if valid_ch and allowed_homes is not None:
            home_repo = "/".join(ch.split("/")[:2])
            rep.check(home_repo in allowed_homes, "current_home_not_in_public_allowlist", "%s/%s" % (tag, home_repo))

    slug = e.get("slug")
    rep.check(isinstance(slug, str) and SLUG_RE.match(slug) is not None, "bad_slug", tag)
    for field in ("title", "summary", "verification_summary", "novelty_scope", "license"):
        v = e.get(field)
        rep.check(isinstance(v, str) and v.strip() != "", "empty_text_field", "%s/%s" % (tag, field))
    for field in ("original_published_utc", "author_date_utc", "committer_date_utc"):
        rep.check(is_timestamp(e.get(field)), "bad_timestamp", "%s/%s=%r" % (tag, field, e.get(field)))
    rep.check(e.get("original_published_utc") == e.get("author_date_utc"),
              "publish_date_mismatch", tag)

    sha = e.get("origin_commit_sha")
    rep.check(isinstance(sha, str) and SHA_RE.match(sha) is not None, "bad_commit_sha", tag)
    repo = e.get("origin_repo")
    rep.check(isinstance(repo, str) and re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", repo or "") is not None,
              "bad_origin_repo", tag)
    rep.check(e.get("origin_commit_url") == "https://github.com/%s/commit/%s" % (repo, sha),
              "commit_url_mismatch", tag)

    rep.check(e.get("preservation_tag") == "preserve/ground0/%s" % slug, "tag_name_mismatch", tag)
    rep.check(e.get("preservation_tag_url") ==
              "https://github.com/%s/releases/tag/preserve/ground0/%s" % (repo, slug),
              "tag_url_mismatch", tag)
    rep.check(e.get("preservation_label") == LABEL, "label_mismatch", tag)

    kf = e.get("key_files")
    ok = isinstance(kf, list) and len(kf) > 0 and all(isinstance(x, str) and x for x in kf)
    rep.check(ok, "bad_key_files", tag)
    if ok:
        rep.check(kf == sorted(set(kf)), "key_files_unsorted", tag)
        want = ["https://github.com/%s/blob/%s/%s" % (repo, sha, f) for f in kf]
        rep.check(e.get("key_file_permalinks") == want, "permalink_mismatch", tag)
        rep.check(all(not f.startswith("/") and ".." not in f.split("/") for f in kf),
                  "key_file_not_relative", tag)

    rep.check(e.get("novelty_tier") in TIERS, "bad_novelty_tier", "%s=%r" % (tag, e.get("novelty_tier")))
    rep.check(e.get("oracle_type") in ORACLES, "bad_oracle_type", "%s=%r" % (tag, e.get("oracle_type")))
    rep.check(e.get("merge_status") in STATES, "bad_merge_status", "%s=%r" % (tag, e.get("merge_status")))

    tc = e.get("theorem_count")
    rep.check(tc is None or (isinstance(tc, int) and not isinstance(tc, bool) and tc > 0),
              "bad_theorem_count", "%s=%r" % (tag, tc))

    pr = e.get("pull_request_url")
    state = e.get("merge_status")
    if state == "on-main":
        rep.check(pr is None and e.get("origin_ref") == "main", "on_main_ref_mismatch", tag)
    elif state == "pull-request-head-pending-merge":
        well_formed = isinstance(pr, str) and re.match(
            r"^https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/pull/[0-9]+$", pr) is not None
        rep.check(well_formed, "pending_pr_url_mismatch", tag)
        if well_formed:
            rep.check(pr.startswith("https://github.com/%s/pull/" % repo), "pending_pr_repo_mismatch", tag)
            rep.check(e.get("origin_ref") == "pull/%s/head" % pr.rsplit("/", 1)[-1],
                      "pending_ref_mismatch", tag)
    else:
        rep.fail("bad_merge_status", "%s=%r" % (tag, state))


def main():
    rep = Report()
    files = tracked_files()
    fileset = set(files)

    for rel in ROOT_FILES:
        rep.check(rel in fileset, "missing_root_file", rel)
    rep.check("scripts/verify_ground0.py" in fileset, "missing_verifier", "scripts/verify_ground0.py")
    rep.check(".github/workflows/verify.yml" in fileset, "missing_workflow", ".github/workflows/verify.yml")

    manifest = load_json(MANIFEST, rep)
    if manifest is None:
        return finish(rep, 0, 0, 0)

    rep.check(manifest.get("ledger_repo") == LEDGER, "manifest_ledger_repo", manifest.get("ledger_repo"))
    rep.check(manifest.get("ledger_license") == "Apache-2.0", "manifest_license", manifest.get("ledger_license"))
    rep.check(is_timestamp(manifest.get("generated_at_utc")), "manifest_timestamp", manifest.get("generated_at_utc"))

    entries = manifest.get("entries")
    if not isinstance(entries, list) or not entries:
        rep.fail("manifest_entries", "entries must be a non-empty list")
        return finish(rep, 0, 0, 0)

    allow = manifest.get("public_origin_repos")
    rep.check(isinstance(allow, list) and allow == sorted(set(allow)), "allowlist_unsorted", "public_origin_repos")
    homes = manifest.get("public_consolidated_homes", [])
    rep.check(isinstance(homes, list) and homes == sorted(set(homes)), "consolidated_homes_unsorted", "public_consolidated_homes")
    for h in homes if isinstance(homes, list) else []:
        rep.check(isinstance(h, str) and re.match(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$", h) is not None,
                  "bad_consolidated_home_repo", h)
    allowed = set(allow or []) | set(homes or []) | {LEDGER}
    repos_used = {e.get("origin_repo") for e in entries if isinstance(e, dict)}
    rep.check(repos_used <= set(allow or []), "repo_not_in_public_allowlist", sorted(repos_used - set(allow or [])))

    topics = manifest.get("topics")
    rep.check(isinstance(topics, list) and len(topics) > 0, "manifest_topics", "topics")
    topic_meta = {}
    for t in topics or []:
        folder = t.get("folder")
        topic_meta[folder] = t
        rep.check(isinstance(folder, str) and TOPIC_RE.match(folder) is not None, "bad_topic_folder", folder)
        rep.check(isinstance(t.get("title"), str) and t.get("title", "").strip() != "", "bad_topic_title", folder)

    dirs = sorted(p.name for p in ROOT.iterdir()
                  if p.is_dir() and TOPIC_RE.match(p.name) is not None)
    rep.check(dirs == sorted(topic_meta), "topic_dir_manifest_mismatch", "%r vs %r" % (dirs, sorted(topic_meta)))

    union = []
    for folder in dirs:
        base = ROOT / folder
        for name in ("README.md", "PROVENANCE.json"):
            rep.check((base / name).is_file(), "missing_topic_file", "%s/%s" % (folder, name))
        data = load_json(folder + "/PROVENANCE.json", rep)
        if data is None:
            continue
        rep.check(data.get("topic_folder") == folder, "topic_folder_field", folder)
        rep.check(data.get("ledger_repo") == LEDGER, "topic_ledger_repo", folder)
        rep.check(data.get("topic_title") == topic_meta.get(folder, {}).get("title"),
                  "topic_title_mismatch", folder)
        te = data.get("entries")
        if not isinstance(te, list) or not te:
            rep.fail("topic_entries_empty", folder)
            continue
        rep.check(data.get("entry_count") == len(te), "topic_entry_count", folder)
        rep.check(topic_meta.get(folder, {}).get("entry_count") == len(te), "topic_meta_count", folder)
        rep.check(te == sorted(te, key=lambda x: (x["original_published_utc"], x["slug"])),
                  "topic_entries_unsorted", folder)
        tsum = sum(x.get("theorem_count") or 0 for x in te)
        rep.check(data.get("theorem_count_total") == tsum, "topic_theorem_total", folder)
        rep.check(topic_meta.get(folder, {}).get("theorem_count") == tsum, "topic_meta_theorems", folder)

        readme = (base / "README.md").read_text(encoding="utf-8")
        for x in te:
            check_entry(x, rep, folder, set(homes or []))
            rep.check(x.get("topic_folder") == folder, "entry_topic_mismatch", x.get("slug"))
            for needle in (x.get("slug"), x.get("origin_commit_sha"),
                           x.get("original_published_utc"), x.get("preservation_tag")):
                rep.check(isinstance(needle, str) and needle in readme,
                          "topic_readme_missing", "%s/%s" % (folder, needle))
        union.extend(te)

    union.sort(key=lambda x: (x["topic_folder"], x["original_published_utc"], x["slug"]))
    rep.check(entries == union, "manifest_topic_parity", "%d manifest vs %d topic entries" % (len(entries), len(union)))
    rep.check(entries == sorted(entries, key=lambda x: (x["topic_folder"], x["original_published_utc"], x["slug"])),
              "manifest_entries_unsorted", "entries")
    slugs = [e.get("slug") for e in entries]
    rep.check(len(set(slugs)) == len(slugs), "duplicate_slug", len(slugs) - len(set(slugs)))
    rep.check(manifest.get("entry_count") == len(entries), "manifest_entry_count", manifest.get("entry_count"))
    rep.check(manifest.get("topic_count") == len(dirs), "manifest_topic_count", manifest.get("topic_count"))
    total = sum(e.get("theorem_count") or 0 for e in entries)
    rep.check(manifest.get("theorem_count_total") == total, "manifest_theorem_total", manifest.get("theorem_count_total"))
    tiers = {}
    oracles = {}
    for e in entries:
        tiers[e.get("novelty_tier")] = tiers.get(e.get("novelty_tier"), 0) + 1
        oracles[e.get("oracle_type")] = oracles.get(e.get("oracle_type"), 0) + 1
    rep.check(manifest.get("novelty_tier_counts") == tiers, "manifest_tier_counts", tiers)
    rep.check(manifest.get("oracle_type_counts") == oracles, "manifest_oracle_counts", oracles)

    index_text = (ROOT / "INDEX.md").read_text(encoding="utf-8")
    readme_text = (ROOT / "README.md").read_text(encoding="utf-8")
    for e in entries:
        for needle in (e.get("slug"), e.get("origin_commit_sha"), e.get("original_published_utc")):
            rep.check(isinstance(needle, str) and needle in index_text, "index_missing", needle)
    for folder in dirs:
        rep.check(folder in readme_text, "readme_missing_topic", folder)

    for rel in files:
        text = (ROOT / rel).read_text(encoding="utf-8")
        for group in SCAN_GROUPS:
            for code, pattern in group:
                rx = re.compile(pattern)
                for m in rx.finditer(text):
                    rep.fail(code, "%s: %r" % (rel, m.group(0)))
        for owner, name in GH_URL_RE.findall(text):
            slug = "%s/%s" % (owner, name)
            rep.check(slug in allowed, "unvetted_github_repo", "%s: %s" % (rel, slug))

    sums_path = ROOT / SUMS
    listed = {}
    order = []
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        parts = line.split("  ", 1)
        if len(parts) != 2:
            rep.fail("sums_line_format", line)
            continue
        digest, rel = parts
        order.append(rel)
        listed[rel] = digest
        rep.check(re.match(r"^[0-9a-f]{64}$", digest) is not None, "sums_bad_digest", rel)
    rep.check(order == sorted(order), "sums_unsorted", SUMS)
    expected = sorted(f for f in files if f != SUMS)
    rep.check(sorted(listed) == expected, "sums_file_set",
              "missing=%r extra=%r" % (sorted(set(expected) - set(listed)), sorted(set(listed) - set(expected))))
    for rel in expected:
        if rel not in listed:
            continue
        actual = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        rep.check(actual == listed[rel], "sums_digest_mismatch", rel)

    wf = (ROOT / ".github/workflows/verify.yml").read_text(encoding="utf-8")
    rep.check("python3 -I -B scripts/verify_ground0.py" in wf, "workflow_missing_verifier", "verify.yml")
    rep.check("sha256sum -c SHA256SUMS" in wf, "workflow_missing_sums", "verify.yml")

    return finish(rep, len(entries), len(dirs), total)


def finish(rep, entries, topics, theorems):
    findings = sorted(set(rep.findings))
    print("ground0 verifier")
    print("checks_run: %d" % rep.checks)
    print("entries: %d" % entries)
    print("topics: %d" % topics)
    print("theorems_indexed: %d" % theorems)
    print("findings: %d" % len(findings))
    for code, detail in findings:
        print("FAIL %s %s" % (code, detail))
    if findings:
        print("VERDICT: FAIL")
        return 1
    print("VERDICT: PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
