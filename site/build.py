#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Render the Ground Zero theorem showcase as a static GitHub Pages site.

The page is generated from the repository's own canonical records:

* ``PROVENANCE_MANIFEST.json`` for the ledger entries and topic totals,
* ``packages/README.md`` for the hosted Lean package inventory,
* ``theorems/README.md`` for the theorem-dossier index.

No external assets, fonts or scripts are used, so the output works offline
and from any subpath. Generated files are never committed.
"""

from __future__ import annotations

import argparse
import html
import json
import posixpath
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SITE_DIR = Path(__file__).resolve().parent
GITHUB = "https://github.com/"
REPO_URL = GITHUB + "Foundation-0/ground0"
BLOB_URL = REPO_URL + "/blob/main/"
TREE_URL = REPO_URL + "/tree/main/"

MD_LINK_RE = re.compile(r"\[([^\]]+)\]\(([^)\s]+)\)")
ORACLE_LABELS = {
    "Lean4": "Lean 4",
    "exact-Q": "Exact \u211a",
    "empirical": "Empirical",
    "methodology": "Method",
    "C11": "C11",
    "CUDA": "CUDA",
}
ORACLE_ORDER = ("Lean4", "exact-Q", "empirical", "methodology", "C11", "CUDA")
TIER_ORDER = ("N1", "N2")


def esc(value: object) -> str:
    return html.escape(str(value), quote=True)


def plain(text: str) -> str:
    """Strip markdown decoration for a readable plain-text label."""
    text = MD_LINK_RE.sub(r"\1", text)
    text = text.replace("`", "")
    return re.sub(r"\s+", " ", text).strip()


def mathify(text: str) -> str:
    """Escape text and mark inline math segments for quiet notation styling."""
    escaped = esc(text)
    return re.sub(r"\$([^$]+)\$", r'<span class="math">\1</span>', escaped)


def split_table_row(line: str) -> list[str]:
    """Split a markdown table row on pipes outside math, code and links."""
    cells: list[str] = []
    current: list[str] = []
    depth = 0
    in_code = False
    in_math = False
    index = 0
    while index < len(line):
        char = line[index]
        if char == "\\" and in_math and index + 1 < len(line):
            current.append(char)
            current.append(line[index + 1])
            index += 2
            continue
        if char == "`":
            in_code = not in_code
        elif char == "$" and not in_code:
            in_math = not in_math
        elif not in_code and not in_math:
            if char in "[(":
                depth += 1
            elif char in "])":
                depth = max(0, depth - 1)
            elif char == "|" and depth == 0:
                cells.append("".join(current).strip())
                current = []
                index += 1
                continue
        current.append(char)
        index += 1
    cells.append("".join(current).strip())
    if cells and cells[0] == "":
        cells = cells[1:]
    if cells and cells[-1] == "":
        cells = cells[:-1]
    return cells


def parse_manifest() -> dict:
    with (ROOT / "PROVENANCE_MANIFEST.json").open(encoding="utf-8") as handle:
        manifest = json.load(handle)
    if manifest.get("schema") != "ground0-provenance-manifest/1":
        raise SystemExit("unexpected manifest schema")
    return manifest


def parse_packages() -> list[dict]:
    text = (ROOT / "packages/README.md").read_text(encoding="utf-8")
    packages: list[dict] = []
    for line in text.splitlines():
        if not line.startswith("| [`"):
            continue
        cells = split_table_row(line)
        if len(cells) < 6:
            raise SystemExit("unexpected package table row: %s" % line)
        name_match = re.match(r"\[`([^`]+)`\]", cells[0])
        count_match = re.search(r"`(\d+)`", cells[2])
        if name_match is None or count_match is None:
            raise SystemExit("unreadable package table row: %s" % line)
        private_match = re.search(r"\+(\d+) priv", cells[2])
        packages.append(
            {
                "name": name_match.group(1),
                "modules": plain(cells[1]),
                "theorems": int(count_match.group(1)),
                "private": int(private_match.group(1)) if private_match else 0,
                "axioms": plain(cells[3]),
                "focus": plain(cells[4]),
                "upstream": [
                    (plain(label), url) for label, url in MD_LINK_RE.findall(cells[5])
                ],
            }
        )
    declared = re.search(r"`([\d,]+)` public theorems", text)
    if declared is not None:
        expected = int(declared.group(1).replace(",", ""))
        actual = sum(package["theorems"] for package in packages)
        if expected != actual:
            raise SystemExit(
                "package theorem totals disagree: inventory %d, table %d"
                % (expected, actual)
            )
    return packages


def parse_dossiers() -> list[dict]:
    text = (ROOT / "theorems/README.md").read_text(encoding="utf-8")
    dossiers: list[dict] = []
    for line in text.splitlines():
        if not line.startswith("| [`"):
            continue
        cells = split_table_row(line)
        if len(cells) < 4:
            raise SystemExit("unexpected dossier table row: %s" % line)
        cluster = re.match(r"\[`([^`]+)`\]\(([^)]+)\)", cells[0])
        if cluster is None:
            raise SystemExit("unreadable dossier table row: %s" % line)
        folder = cluster.group(1).rstrip("/")
        readme_rel = posixpath.normpath(posixpath.join("theorems", cluster.group(2)))
        links: list[tuple[str, str]] = []
        seen: set[str] = set()
        for label, target in MD_LINK_RE.findall(cells[2]):
            if target.startswith("http"):
                url = target
            else:
                url = BLOB_URL + posixpath.normpath(posixpath.join("theorems", target))
            if url in seen:
                continue
            seen.add(url)
            links.append((plain(label), url))
        dossiers.append(
            {
                "folder": folder,
                "readme_url": BLOB_URL + readme_rel,
                "domain": cells[1],
                "artifacts": plain(cells[2]),
                "scope": plain(cells[3]),
                "links": links,
            }
        )
    return dossiers


def render_stats(manifest: dict, packages: list[dict]) -> str:
    ledger_theorems = manifest["theorem_count_total"]
    hosted = sum(package["theorems"] for package in packages)
    cards = (
        (f"{manifest['entry_count']:,}", "preserved entries", "each pinned to a commit"),
        (f"{ledger_theorems:,}", "indexed Lean declarations", "in the preservation ledger"),
        (f"{len(packages):,}", "hosted Lean packages", f"{hosted:,} theorems"),
        (f"{ledger_theorems + hosted:,}", "verified declarations", "ledger and packages combined"),
    )
    return "\n".join(
        '<div class="stat"><b>%s</b><span>%s</span><small>%s</small></div>'
        % (esc(number), esc(label), esc(note))
        for number, label, note in cards
    )


def render_stats_note(manifest: dict) -> str:
    tiers: dict[str, int] = {}
    repos = set()
    for entry in manifest["entries"]:
        tiers[entry["novelty_tier"]] = tiers.get(entry["novelty_tier"], 0) + 1
        repos.add(entry["origin_repo"])
    tier_text = " / ".join(
        f"{tier} {tiers.get(tier, 0)}" for tier in TIER_ORDER if tiers.get(tier)
    )
    return "%d topics &middot; %d originating repositories &middot; %s novelty tiers" % (
        manifest["topic_count"],
        len(repos),
        esc(tier_text),
    )


def render_topic_cards(manifest: dict) -> str:
    cards = []
    for topic in manifest["topics"]:
        meta = "%d entries" % topic["entry_count"]
        if topic["theorem_count"]:
            meta += " &middot; %s declarations" % f"{topic['theorem_count']:,}"
        cards.append(
            '<a class="topic-card" href="#topic-%s" data-topic-filter="%s">'
            '<span class="topic-num">%s</span>'
            '<span class="topic-name">%s</span>'
            '<span class="topic-count">%s</span></a>'
            % (
                esc(topic["folder"]),
                esc(topic["folder"]),
                esc(topic["folder"][:2]),
                esc(topic["title"]),
                meta,
            )
        )
    return "\n".join(cards)


def render_tabs(records: dict[str, int]) -> str:
    tabs = (
        ("all", "All", records["all"]),
        ("ledger", "Ledger", records["ledger"]),
        ("package", "Packages", records["package"]),
        ("dossier", "Dossiers", records["dossier"]),
    )
    out = []
    for kind, label, count in tabs:
        active = " is-active" if kind == "all" else ""
        pressed = "true" if kind == "all" else "false"
        out.append(
            '<button type="button" class="tab%s" data-kind-filter="%s" aria-pressed="%s">'
            "%s <span class=\"tab-count\">%d</span></button>"
            % (active, kind, pressed, esc(label), count)
        )
    return "\n".join(out)


def render_topic_options(manifest: dict) -> str:
    options = ['<option value="">All topics</option>']
    for topic in manifest["topics"]:
        options.append(
            '<option value="%s">%s &middot; %s</option>'
            % (esc(topic["folder"]), esc(topic["folder"][:2]), esc(topic["title"]))
        )
    return "\n".join(options)


def render_oracle_options(manifest: dict) -> str:
    counts: dict[str, int] = {}
    for entry in manifest["entries"]:
        counts[entry["oracle_type"]] = counts.get(entry["oracle_type"], 0) + 1
    options = ['<option value="">All oracles</option>']
    for oracle in ORACLE_ORDER:
        if not counts.get(oracle):
            continue
        options.append(
            '<option value="%s">%s (%d)</option>'
            % (esc(oracle), esc(ORACLE_LABELS.get(oracle, oracle)), counts[oracle])
        )
    return "\n".join(options)


def render_tier_options(manifest: dict) -> str:
    counts: dict[str, int] = {}
    for entry in manifest["entries"]:
        counts[entry["novelty_tier"]] = counts.get(entry["novelty_tier"], 0) + 1
    options = ['<option value="">All tiers</option>']
    for tier in TIER_ORDER:
        if not counts.get(tier):
            continue
        options.append(
            '<option value="%s">%s (%d)</option>' % (esc(tier), esc(tier), counts[tier])
        )
    return "\n".join(options)


def citation_for_entry(entry: dict) -> str:
    return (
        "%s. Ground Zero ledger entry %s, originating commit %s (%s), "
        "published %s."
        % (
            entry["title"],
            entry["slug"],
            entry["origin_commit_sha"],
            entry["origin_repo"],
            entry["original_published_utc"],
        )
    )


def render_entry(entry: dict) -> str:
    oracle = entry["oracle_type"]
    oracle_label = ORACLE_LABELS.get(oracle, oracle)
    facts = []
    if entry.get("theorem_count"):
        facts.append(
            '<span class="theorems">%s theorems</span>' % f"{entry['theorem_count']:,}"
        )
    facts.append("<span>%s</span>" % esc(entry["novelty_tier"]))
    facts.append("<span>%s</span>" % esc(entry["original_published_utc"][:10]))
    if entry["merge_status"] != "on-main":
        facts.append('<span class="pending">pending merge</span>')

    repo_url = GITHUB + entry["origin_repo"]
    links = [
        ("Origin", '<a href="%s">%s</a>' % (esc(repo_url), esc(entry["origin_repo"]))),
        (
            "Commit",
            '<a href="%s"><code>%s</code></a>'
            % (esc(entry["origin_commit_url"]), esc(entry["origin_commit_sha"][:12])),
        ),
        (
            "Preservation tag",
            '<a href="%s">%s</a>'
            % (esc(entry["preservation_tag_url"]), esc(entry["preservation_tag"])),
        ),
    ]
    links_html = "".join(
        "<dt>%s</dt><dd>%s</dd>" % (esc(term), value) for term, value in links
    )
    key_files = "".join(
        '<li><a href="%s">%s</a></li>' % (esc(url), esc(path))
        for path, url in zip(entry["key_files"], entry["key_file_permalinks"])
    )
    key_files_html = (
        "<dt>Key files</dt><dd><ul class=\"file-list\">%s</ul></dd>" % key_files
        if key_files
        else ""
    )
    pull_request = ""
    if entry.get("pull_request_url"):
        pull_request = (
            '<dt>Pull request</dt><dd><a href="%s">pending merge head</a></dd>'
            % esc(entry["pull_request_url"])
        )

    return """
<details class="item" id="entry-%(slug)s" data-kind="ledger" data-topic="%(topic)s" data-oracle="%(oracle)s" data-tier="%(tier)s" data-theorems="%(theorems)d" data-slug="%(slug)s" data-cite="%(cite)s">
  <summary>
    <span class="item-badge">%(oracle_label)s</span>
    <span class="item-title">%(title)s</span>
    <span class="item-facts">%(facts)s</span>
  </summary>
  <div class="item-body">
    <p>%(summary)s</p>
    <div class="item-columns">
      <div>
        <h4>Verification</h4>
        <p class="muted">%(verification)s</p>
        <h4>Scope</h4>
        <p class="muted">%(scope)s</p>
      </div>
      <div>
        <h4>Pinned source</h4>
        <dl class="item-links">%(links)s%(key_files)s%(pull_request)s</dl>
      </div>
    </div>
    <div class="item-actions">
      <button class="copy" type="button" data-copy>Copy citation</button>
      <a href="#entry-%(slug)s">Permalink</a>
    </div>
  </div>
</details>""" % {
        "slug": esc(entry["slug"]),
        "topic": esc(entry["topic_folder"]),
        "oracle": esc(oracle),
        "tier": esc(entry["novelty_tier"]),
        "theorems": entry.get("theorem_count") or 0,
        "cite": esc(citation_for_entry(entry)),
        "oracle_label": esc(oracle_label),
        "title": esc(entry["title"]),
        "facts": "".join(facts),
        "summary": mathify(entry["summary"]),
        "verification": mathify(entry["verification_summary"]),
        "scope": mathify(entry["novelty_scope"]),
        "links": links_html,
        "key_files": key_files_html,
        "pull_request": pull_request,
    }


def render_package(package: dict) -> str:
    cite = (
        "%s. Ground Zero hosted Pure-Init Lean 4.36.0 package, %d public theorems."
        % (package["name"], package["theorems"])
    )
    upstream = ""
    if package["upstream"]:
        items = "".join(
            '<li><a href="%s">%s</a></li>' % (esc(url), esc(label))
            for label, url in package["upstream"]
        )
        upstream = '<dt>Upstream</dt><dd><ul class="file-list">%s</ul></dd>' % items
    private = (
        '<dt>Private helpers</dt><dd>%d</dd>' % package["private"]
        if package["private"]
        else ""
    )
    return """
<details class="item" id="package-%(name)s" data-kind="package" data-oracle="Lean4" data-theorems="%(theorems)d" data-slug="%(name)s" data-cite="%(cite)s">
  <summary>
    <span class="item-badge">Lean package</span>
    <span class="item-title">%(name)s</span>
    <span class="item-facts"><span class="theorems">%(theorems_fmt)s theorems</span>%(private_fact)s</span>
  </summary>
  <div class="item-body">
    <p>%(focus)s</p>
    <dl class="item-links">
      <dt>Modules</dt><dd>%(modules)s</dd>
      <dt>Axioms</dt><dd>%(axioms)s</dd>
      %(private)s
      %(upstream)s
      <dt>Source</dt><dd><a href="%(readme)s">Package README</a> &middot; <a href="%(tree)s">package directory</a></dd>
    </dl>
    <div class="item-actions">
      <button class="copy" type="button" data-copy>Copy citation</button>
      <a href="#package-%(name)s">Permalink</a>
    </div>
  </div>
</details>""" % {
        "name": esc(package["name"]),
        "theorems": package["theorems"],
        "theorems_fmt": f"{package['theorems']:,}",
        "private_fact": (
            "<span>+%d private</span>" % package["private"] if package["private"] else ""
        ),
        "cite": esc(cite),
        "focus": mathify(package["focus"]),
        "modules": esc(package["modules"]),
        "axioms": esc(package["axioms"]),
        "private": private,
        "upstream": upstream,
        "readme": esc(BLOB_URL + "packages/%s/README.md" % package["name"]),
        "tree": esc(TREE_URL + "packages/%s" % package["name"]),
    }


def render_dossier(dossier: dict) -> str:
    cite = "Ground Zero theorem dossier %s." % dossier["folder"]
    links = "".join(
        "<dt>Artifact</dt><dd><a href=\"%s\">%s</a></dd>" % (esc(url), esc(label))
        for label, url in dossier["links"]
    )
    return """
<details class="item" id="dossier-%(folder)s" data-kind="dossier" data-slug="%(folder)s" data-cite="%(cite)s">
  <summary>
    <span class="item-badge">Dossier</span>
    <span class="item-title">%(domain)s</span>
    <span class="item-facts"><span>theorem dossier</span></span>
  </summary>
  <div class="item-body">
    <p>%(artifacts)s</p>
    <div class="item-columns">
      <div>
        <h4>Scope</h4>
        <p class="muted">%(scope)s</p>
      </div>
      <div>
        <h4>Artifacts</h4>
        <dl class="item-links">
          <dt>README</dt><dd><a href="%(readme)s">%(folder)s</a></dd>
          %(links)s
        </dl>
      </div>
    </div>
    <div class="item-actions">
      <button class="copy" type="button" data-copy>Copy citation</button>
      <a href="#dossier-%(folder)s">Permalink</a>
    </div>
  </div>
</details>""" % {
        "folder": esc(dossier["folder"]),
        "cite": esc(cite),
        "domain": mathify(plain(dossier["domain"])),
        "artifacts": mathify(dossier["artifacts"]),
        "scope": mathify(dossier["scope"]),
        "readme": esc(dossier["readme_url"]),
        "links": links,
    }


def render_catalog(manifest: dict, packages: list[dict], dossiers: list[dict]) -> str:
    entries_by_topic: dict[str, list[dict]] = {}
    for entry in manifest["entries"]:
        entries_by_topic.setdefault(entry["topic_folder"], []).append(entry)

    parts = ['<section class="group" data-group="ledger">']
    parts.append(
        '<div class="group-head"><h2>Ledger entries</h2>'
        "<p>%d preserved results &middot; %s Lean declarations</p></div>"
        % (manifest["entry_count"], f"{manifest['theorem_count_total']:,}")
    )
    for topic in manifest["topics"]:
        entries = entries_by_topic.get(topic["folder"], [])
        parts.append('<div class="topic-block" data-topic-block="%s">' % esc(topic["folder"]))
        parts.append(
            '<h3 class="topic-head" id="topic-%s">'
            '<span class="topic-kicker">%s</span> %s'
            '<span class="topic-meta">%d entries &middot; %s declarations</span>'
            '<a href="%s">README</a></h3>'
            % (
                esc(topic["folder"]),
                esc(topic["folder"][:2]),
                esc(topic["title"]),
                topic["entry_count"],
                f"{topic['theorem_count']:,}",
                esc(BLOB_URL + topic["folder"] + "/README.md"),
            )
        )
        parts.extend(render_entry(entry) for entry in entries)
        parts.append("</div>")
    parts.append("</section>")

    parts.append('<section class="group" data-group="packages">')
    parts.append(
        '<div class="group-head"><h2>Hosted Lean packages</h2>'
        "<p>%d Pure-Init packages &middot; %s theorems</p></div>"
        % (len(packages), f"{sum(p['theorems'] for p in packages):,}")
    )
    parts.extend(render_package(package) for package in packages)
    parts.append("</section>")

    parts.append('<section class="group" data-group="dossiers">')
    parts.append(
        '<div class="group-head"><h2>Theorem dossiers</h2>'
        "<p>%d standalone dossiers with exact checkers</p></div>" % len(dossiers)
    )
    parts.extend(render_dossier(dossier) for dossier in dossiers)
    parts.append("</section>")
    return "\n".join(parts)


def build(out_dir: Path) -> dict:
    manifest = parse_manifest()
    packages = parse_packages()
    dossiers = parse_dossiers()

    entries = manifest["entries"]
    if manifest["entry_count"] != len(entries):
        raise SystemExit("manifest entry count disagrees with its entries")
    ledger_total = sum(entry.get("theorem_count") or 0 for entry in entries)
    if ledger_total != manifest["theorem_count_total"]:
        raise SystemExit("manifest theorem total disagrees with its entries")

    records = {
        "ledger": len(entries),
        "package": len(packages),
        "dossier": len(dossiers),
    }
    records["all"] = sum(records.values())

    template = (SITE_DIR / "template.html").read_text(encoding="utf-8")
    replacements = {
        "<!--STATS-->": render_stats(manifest, packages),
        "<!--STATS_NOTE-->": render_stats_note(manifest),
        "<!--TOPICS-->": render_topic_cards(manifest),
        "<!--TABS-->": render_tabs(records),
        "<!--TOPIC_OPTIONS-->": render_topic_options(manifest),
        "<!--ORACLE_OPTIONS-->": render_oracle_options(manifest),
        "<!--TIER_OPTIONS-->": render_tier_options(manifest),
        "<!--CATALOG-->": render_catalog(manifest, packages, dossiers),
        "<!--RECORD_COUNT-->": str(records["all"]),
    }
    for marker, value in replacements.items():
        template = template.replace(marker, value)
    if "<!--" in template:
        leftover = re.findall(r"<!--[A-Z_]+-->", template)
        if leftover:
            raise SystemExit("unfilled template markers: %s" % ", ".join(leftover))

    (out_dir / "assets").mkdir(parents=True, exist_ok=True)
    (out_dir / "index.html").write_text(template, encoding="utf-8")
    for asset in ("style.css", "app.js"):
        (out_dir / "assets" / asset).write_bytes(
            (SITE_DIR / "assets" / asset).read_bytes()
        )
    return records


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        default=str(SITE_DIR / "_site"),
        help="output directory (default: site/_site)",
    )
    args = parser.parse_args()
    out_dir = Path(args.out)
    if not out_dir.is_absolute():
        out_dir = ROOT / out_dir
    records = build(out_dir)
    print("built %s" % (out_dir / "index.html"))
    print(
        "records: %d (%d ledger, %d packages, %d dossiers)"
        % (records["all"], records["ledger"], records["package"], records["dossier"])
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
