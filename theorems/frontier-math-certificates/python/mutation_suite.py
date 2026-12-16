#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Adversarial 14-Mutation Kill Suite across all three certificate pillars.

Zero floats, zero bare asserts, deterministic canonical JSON output.
Every injected perturbation MUST be detected and rejected (100% kill ratio, 0 escapes).
"""
import copy
from fractions import Fraction
import json
from pathlib import Path
import sys

THIS_DIR = Path(__file__).resolve().parent
if str(THIS_DIR) not in sys.path:
    sys.path.insert(0, str(THIS_DIR))

import verify_frontier_certificates as vfc


CERT_DIR = THIS_DIR.parent / "certificates"


def _expect_rejected(name: str, fn) -> dict:
    try:
        res = fn()
        if res is False:
            return {"mutation": name, "killed": True, "reason": "returned_false"}
        return {"mutation": name, "killed": False, "reason": f"ESCAPED:{res!r}"}
    except Exception as exc:
        return {"mutation": name, "killed": True, "reason": f"raised:{type(exc).__name__}"}


def main() -> int:
    kissing = json.loads((CERT_DIR / "kissing_atlas_d3_16_24.json").read_text(encoding="utf-8"))
    bilin = json.loads((CERT_DIR / "bilinear_atlas.json").read_text(encoding="utf-8"))
    farkas = json.loads((CERT_DIR / "farkas_bnb_receipt.json").read_text(encoding="utf-8"))
    es = json.loads((CERT_DIR / "erdos_straus_scan_receipt.json").read_text(encoding="utf-8"))

    by_d = {int(c["d"]): c for c in kissing}
    s444 = [s for s in bilin["f2_schemes"] if s["name"] == "flipgraph_4x4x4_r47"][0]
    s333 = [s for s in bilin["integer_schemes"] if s["name"] == "laderman_3x3x3"][0]
    fcert0 = farkas["certificates"][0]
    es_hard0 = es["top5_hardest_primes"][0]

    results = []

    # M1: Perturb Gegenbauer c_1 in d=8
    def m1():
        c = copy.deepcopy(by_d[8])
        c["coeffs"][1][0] += 1
        vfc.verify_single_kissing_cert(c)
    results.append(_expect_rejected("M01_kissing_d8_perturb_c1", m1))

    # M2: Negate Gegenbauer c_2 in d=5
    def m2():
        c = copy.deepcopy(by_d[5])
        c["coeffs"][2][0] = -abs(c["coeffs"][2][0]) - 1
        vfc.verify_single_kissing_cert(c)
    results.append(_expect_rejected("M02_kissing_d5_negative_c2", m2))

    # M3: Tighten upper bound of d=8 from 240 to 239
    def m3():
        c = copy.deepcopy(by_d[8])
        c["upper_bound"] = 239
        vfc.verify_single_kissing_cert(c)
    results.append(_expect_rejected("M03_kissing_d8_impossible_ub239", m3))

    # M4: Perturb right-linear root below 1/2 in d=3
    def m4():
        c = copy.deepcopy(by_d[3])
        c["right_lin"][0] = [511, 1024]
        vfc.verify_single_kissing_cert(c)
    results.append(_expect_rejected("M04_kissing_d3_root_below_half", m4))

    # M5: Break residual diagonal dominance in d=3 (the non-zero residual dimension)
    def m5():
        c = copy.deepcopy(by_d[3])
        c["R"][0] = [0, 1]
        vfc.verify_single_kissing_cert(c)
    results.append(_expect_rejected("M05_kissing_d3_break_diag_dom", m5))

    # M5b: Negate scale constant C in sharp Leech d=24 certificate
    def m5b():
        c = copy.deepcopy(by_d[24])
        c["C"][0] = -abs(c["C"][0])
        vfc.verify_single_kissing_cert(c)
    results.append(_expect_rejected("M14_kissing_d24_negative_scale_C", m5b))

    # M6: Shift d=8 polynomial upward by +1/1000 so Sturm detects positivity on [-1, 1/2]
    def m6():
        entry = by_d[8]
        d, deg = int(entry["d"]), int(entry["degree"])
        coeffs = [vfc._frac(x) for x in entry["coeffs"]]
        gs = vfc.build_gegenbauer_polys(d, deg)
        fd = [Fraction(0)]
        for ck, gk in zip(coeffs, gs):
            if ck != 0:
                fd = vfc._poly_add(fd, vfc._poly_scale(gk, ck))
        fd_bad = vfc._poly_add(fd, [Fraction(1, 1000)])
        ok, _ = vfc._poly_sturm_nonpos_on_interval(fd_bad, Fraction(-1), Fraction(1, 2))
        return ok
    results.append(_expect_rejected("M06_kissing_d8_sturm_positive_bump", m6))

    # M7: Flip 1 bit in U[0] of <4,4,4>_47 (F_2)
    def m7():
        s = copy.deepcopy(s444)
        s["terms_bitmask"][0][0] ^= 1
        vfc.verify_f2_scheme(s)
    results.append(_expect_rejected("M07_bilinear_444_flip_U_bit", m7))

    # M8: Flip 1 bit in V[23] of <4,4,4>_47 (F_2)
    def m8():
        s = copy.deepcopy(s444)
        s["terms_bitmask"][23][1] ^= 4
        vfc.verify_f2_scheme(s)
    results.append(_expect_rejected("M08_bilinear_444_flip_V_bit", m8))

    # M9: Flip 1 bit in W[46] of <4,4,4>_47 (F_2)
    def m9():
        s = copy.deepcopy(s444)
        s["terms_bitmask"][46][2] ^= 16
        vfc.verify_f2_scheme(s)
    results.append(_expect_rejected("M09_bilinear_444_flip_W_bit", m9))

    # M10: Corrupt 1 entry of Laderman <3,3,3>_23 (Z)
    def m10():
        s = copy.deepcopy(s333)
        s["U"][0][0] += 1
        vfc.verify_z_scheme(s)
    results.append(_expect_rejected("M10_bilinear_333_corrupt_Z_entry", m10))

    # M11: Corrupt a Farkas dual coordinate (negative entry + broken dual cone)
    def m11():
        c = copy.deepcopy(fcert0)
        c["y"][0] = -1
        return vfc.verify_farkas_cert_int(c)
    results.append(_expect_rejected("M11_farkas_negative_dual_coord", m11))

    # M12: Corrupt Farkas dual coordinate positively to break y^T A >= 0 / y^T b < 0
    def m12():
        c = copy.deepcopy(fcert0)
        c["y"][2] += 1000000
        return vfc.verify_farkas_cert_int(c)
    results.append(_expect_rejected("M12_farkas_perturb_dual_balance", m12))

    # M13: Corrupt hardest Erdos-Straus prime witness (z -> z + 1)
    def m13():
        return vfc.verify_erdos_straus_witness(
            int(es_hard0["p"]), int(es_hard0["x"]), int(es_hard0["y"]), int(es_hard0["z"]) + 1
        )
    results.append(_expect_rejected("M13_erdos_straus_corrupt_witness", m13))

    killed = sum(1 for r in results if r["killed"])
    total = len(results)
    out = {
        "schema": "frontier-math-mutation-suite-v1",
        "total_mutations": total,
        "killed": killed,
        "escaped": total - killed,
        "verdict": "PASS" if killed == total else "FAIL",
        "results": results,
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    return 0 if killed == total else 1


if __name__ == "__main__":
    sys.exit(main())
