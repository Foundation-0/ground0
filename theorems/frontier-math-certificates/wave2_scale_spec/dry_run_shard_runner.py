#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Dry-run validator and deterministic shard-plan generator for Wave-2 scale-out.

Zero network calls, zero cloud spend, zero bare asserts, zero floats.
Verifies manifest schema, disjoint/contiguous shard partitions, resource bounds,
and deterministic command generation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys


DEFAULT_MANIFEST = Path(__file__).resolve().parent / "wave2_manifest.json"


def _fail(msg: str) -> None:
    raise ValueError(msg)


def validate_manifest(data: dict) -> dict:
    if data.get("schema") != "frontier-wave2-shard-manifest-v1":
        _fail("Unexpected wave2 manifest schema")
    if int(data.get("cloud_spend_usd_wave1", -1)) != 0:
        _fail("Wave 1 cloud spend must be strictly 0")
    campaigns = data.get("campaigns", [])
    if len(campaigns) != 4:
        _fail(f"Expected 4 campaigns, got {len(campaigns)}")

    total_shards = 0
    commands = []
    seen_ids = set()

    for camp in campaigns:
        cid = str(camp["campaign_id"])
        if cid in seen_ids:
            _fail(f"Duplicate campaign_id: {cid}")
        seen_ids.add(cid)
        n_shards = int(camp["num_shards"])
        if n_shards <= 0:
            _fail(f"{cid}: non-positive num_shards")
        total_shards += n_shards

        if cid == "kissing_higher_deg_d17_23":
            shards = camp["shards"]
            if len(shards) != n_shards:
                _fail(f"{cid}: shard count mismatch")
            dims = [int(s["dim"]) for s in shards]
            if dims != list(range(17, 24)):
                _fail(f"{cid}: dims must cover 17..23 exactly")
            for s in shards:
                commands.append(f"kissing-shard --dim {s['dim']} --min-deg {s['min_deg']} --max-deg {s['max_deg']}")
        elif cid == "flip_graph_444_455_f2":
            shards = camp["shards"]
            if len(shards) != n_shards:
                _fail(f"{cid}: shard count mismatch")
            seen_ranges: list[tuple[int, int]] = []
            for s in shards:
                lo, hi = int(s["seed_start"]), int(s["seed_end"])
                if lo > hi:
                    _fail(f"{cid}: inverted seed range")
                for plo, phi in seen_ranges:
                    if not (hi < plo or lo > phi):
                        _fail(f"{cid}: overlapping seed ranges")
                seen_ranges.append((lo, hi))
                fmt = s["format"]
                commands.append(
                    f"flip_graph_f2 --search --format {fmt[0]}x{fmt[1]}x{fmt[2]} "
                    f"--seed-range {lo}:{hi} --target-rank {s['target_rank']}"
                )
        elif cid == "farkas_bnb_subtree_shards":
            depth = int(camp["prefix_depth"])
            if (1 << depth) != n_shards:
                _fail(f"{cid}: num_shards must equal 2^prefix_depth")
            for mask in range(n_shards):
                bits = format(mask, f"0{depth}b")
                commands.append(f"farkas-bnb-shard --prefix {bits}")
        elif cid == "erdos_straus_1e8_to_1e10":
            shards = camp["shards"]
            if len(shards) != n_shards:
                _fail(f"{cid}: shard count mismatch")
            cur = int(camp["range_start"])
            end = int(camp["range_end"])
            for idx, s in enumerate(shards):
                lo, hi = int(s["lo"]), int(s["hi"])
                if lo != cur or lo > hi:
                    _fail(f"{cid}: non-contiguous shard {idx}: expected lo={cur}, got {lo}")
                cur = hi + 1
                commands.append(f"erdos_straus_scan --lo {lo} --hi {hi}")
            if cur - 1 != end:
                _fail(f"{cid}: final hi {cur - 1} != range_end {end}")
        else:
            _fail(f"Unknown campaign_id: {cid}")

    plan_digest = hashlib.sha256("\n".join(commands).encode("utf-8")).hexdigest()
    return {
        "schema": "frontier-wave2-dry-run-v1",
        "dry_run_only": True,
        "cloud_spend_usd": 0,
        "campaigns_validated": len(campaigns),
        "total_shards": total_shards,
        "commands_generated": len(commands),
        "plan_sha256": plan_digest,
        "verdict": "PASS",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Dry-run validator for Wave-2 sharded scale-out manifest.")
    parser.add_argument("--manifest", type=Path, default=DEFAULT_MANIFEST)
    parser.add_argument("--dry-run", action="store_true", help="Validate manifest and emit deterministic plan summary.")
    args = parser.parse_args()
    if not args.dry_run:
        _fail("Only --dry-run execution is permitted in Wave 1 ($0 cloud burn).")
    data = json.loads(args.manifest.read_text(encoding="utf-8"))
    report = validate_manifest(data)
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
