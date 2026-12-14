#!/usr/bin/env python3
"""Adversarial mutation kill suite for the Wave-2 frontier math verifier.

Mutates copies of the verified Pillar A (d=3..24 kissing), Pillar B (bilinear +
mod-4 dual obstruction certs), and Pillar C (Erdos-Straus 10^10) artifacts in
memory / temp files and verifies 100% rejection (0 escapes).

Zero floats. Zero bare asserts. Deterministic across -I -B, -I -O -B, -I -B -W error.
"""
from __future__ import annotations

import copy
from fractions import Fraction
import json
from pathlib import Path
import sys
import tempfile

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import verify_frontier_w2 as vf  # noqa: E402

CERT_DIR = THIS_DIR.parent / "certificates"


def _expect_rejected(name: str, fn) -> dict:
    try:
        fn()
    except Exception as exc:
        return {"mutation": name, "killed": True, "reason": str(exc)[:140]}
    raise RuntimeError(f"MUTATION_ESCAPED: {name} was accepted by verifier!")


def run_mutations() -> list[dict]:
    kissing = json.loads((CERT_DIR / "kissing_atlas_d3_24.json").read_text(encoding="utf-8"))
    bilin = json.loads((CERT_DIR / "bilinear_atlas_w2.json").read_text(encoding="utf-8"))
    es = json.loads((CERT_DIR / "erdos_straus_10e10_receipt.json").read_text(encoding="utf-8"))

    results: list[dict] = []

    with tempfile.TemporaryDirectory(prefix="frontier_w2_mut_") as td:
        tmp = Path(td)

        def _check_kissing(obj: list[dict]) -> None:
            p = tmp / "kiss.json"
            p.write_text(json.dumps(obj), encoding="utf-8")
            vf.verify_pillar_a(p)

        def _check_bilin(obj: dict) -> None:
            p = tmp / "bilin.json"
            p.write_text(json.dumps(obj), encoding="utf-8")
            vf.verify_pillar_b(p)

        def _check_es(obj: dict) -> None:
            p = tmp / "es.json"
            p.write_text(json.dumps(obj), encoding="utf-8")
            vf.verify_pillar_c(p)

        # ---- Pillar A: 8 kissing mutations covering d=3..24 & d=17..23 ----
        m01 = [copy.deepcopy(e) for e in kissing if e["d"] != 21]
        results.append(_expect_rejected("M01_kissing_drop_d21", lambda: _check_kissing(m01)))

        m02 = copy.deepcopy(kissing)
        for e in m02:
            if e["d"] == 18:
                e["d"] = 17
        results.append(_expect_rejected("M02_kissing_duplicate_d17", lambda: _check_kissing(m02)))

        m03 = copy.deepcopy(kissing)
        for e in m03:
            if e["d"] == 19:
                e["upper_bound"] = int(e["upper_bound"]) - 1
        results.append(_expect_rejected("M03_kissing_forged_ub_d19", lambda: _check_kissing(m03)))

        m04 = copy.deepcopy(kissing)
        for e in m04:
            if e["d"] == 20:
                e["coeffs"][2] = [-e["coeffs"][2][0], e["coeffs"][2][1]]
        results.append(_expect_rejected("M04_kissing_negative_coeff_d20", lambda: _check_kissing(m04)))

        m05 = copy.deepcopy(kissing)
        for e in m05:
            if e["d"] == 22:
                c1 = Fraction(e["coeffs"][1][0], e["coeffs"][1][1]) + Fraction(1, 1000000)
                e["coeffs"][1] = [c1.numerator, c1.denominator]
                f1 = Fraction(e["f1"][0], e["f1"][1]) + Fraction(1, 1000000)
                e["f1"] = [f1.numerator, f1.denominator]
        results.append(_expect_rejected("M05_kissing_perturbed_poly_d22", lambda: _check_kissing(m05)))

        m06 = copy.deepcopy(kissing)
        for e in m06:
            if e["d"] == 17:
                e["right_lin"][0] = [1, 4]
        results.append(_expect_rejected("M06_kissing_rlin_inside_interval_d17", lambda: _check_kissing(m06)))

        m07 = copy.deepcopy(kissing)
        for e in m07:
            if e["d"] == 23:
                e["C"] = [-e["C"][0], e["C"][1]]
        results.append(_expect_rejected("M07_kissing_negative_C_d23", lambda: _check_kissing(m07)))

        m08 = copy.deepcopy(kissing)
        for e in m08:
            if e["d"] == 3:
                e["R"][0] = [0, 1]
        results.append(_expect_rejected("M08_kissing_break_diag_dom_d3", lambda: _check_kissing(m08)))

        # ---- Pillar B: 6 bilinear + mod-4 dual obstruction mutations ----
        m09 = copy.deepcopy(bilin)
        m09["integer_schemes"][0]["U"][0][0] += 1
        results.append(_expect_rejected("M09_bilinear_z_entry_corrupt", lambda: _check_bilin(m09)))

        m10 = copy.deepcopy(bilin)
        m10["f2_schemes"][0]["terms_bitmask"][0][0] ^= 1
        results.append(_expect_rejected("M10_bilinear_f2_bitflip", lambda: _check_bilin(m10)))

        m11 = copy.deepcopy(bilin)
        fm, fn, _ = m11["f2_schemes"][0]["format"]
        m11["f2_schemes"][0]["terms_bitmask"][0][0] |= (1 << (fm * fn))
        results.append(_expect_rejected("M11_bilinear_f2_mask_oob", lambda: _check_bilin(m11)))

        m12 = copy.deepcopy(bilin)
        idx_unres = next(
            i for i, s in enumerate(m12["f2_schemes"])
            if s.get("mod4_unrestricted_dual_cert") is not None
        )
        m12["f2_schemes"][idx_unres]["mod4_unrestricted_dual_cert"].pop()
        results.append(_expect_rejected("M12_mod4_unrestricted_dual_truncated", lambda: _check_bilin(m12)))

        m13 = copy.deepcopy(bilin)
        idx_sign = next(
            i for i, s in enumerate(m13["f2_schemes"])
            if s.get("mod4_sign_dual_cert") is not None
        )
        m13["f2_schemes"][idx_sign]["mod4_sign_dual_cert"][0] ^= 1
        results.append(_expect_rejected("M13_mod4_sign_dual_corrupted", lambda: _check_bilin(m13)))

        m14 = copy.deepcopy(bilin)
        m14["f2_schemes"][0]["nnz"] = int(m14["f2_schemes"][0]["nnz"]) - 1
        results.append(_expect_rejected("M14_bilinear_nnz_mismatch", lambda: _check_bilin(m14)))

        # ---- Pillar C: 4 Erdos-Straus 10^10 mutations ----
        m15 = copy.deepcopy(es)
        m15["top5_hardest_primes"][0]["z"] = str(int(m15["top5_hardest_primes"][0]["z"]) + 1)
        results.append(_expect_rejected("M15_es10e10_witness_z_plus_1", lambda: _check_es(m15)))

        m16 = copy.deepcopy(es)
        # Pick a composite congruent to 1 mod 840 (e.g. 841 = 29^2)
        m16["top5_hardest_primes"][0]["p"] = 841
        m16["top5_hardest_primes"][0]["mod_840"] = 1
        results.append(_expect_rejected("M16_es10e10_composite_p_rejected", lambda: _check_es(m16)))

        m17 = copy.deepcopy(es)
        m17["total_primes_le_limit"] = 455052510
        results.append(_expect_rejected("M17_es10e10_prime_count_mismatch", lambda: _check_es(m17)))

        m18 = copy.deepcopy(es)
        m18["failures"] = 1
        results.append(_expect_rejected("M18_es10e10_nonzero_failures", lambda: _check_es(m18)))

    return results


def main() -> int:
    results = run_mutations()
    killed = sum(1 for r in results if r["killed"])
    if killed != len(results) or len(results) != 18:
        raise RuntimeError(f"Mutation suite incomplete: killed={killed}/{len(results)}")
    print(json.dumps({
        "schema": "frontier-math-certificates-w2-mutations",
        "total_mutations": len(results),
        "killed": killed,
        "escaped": len(results) - killed,
        "verdict": "PASS",
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
