#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for thm:robust-cut-rank and modular-wrap thresholds."""

from fractions import Fraction
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import audit
import oracle
import sweep


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_synthetic_extremal():
    records = audit.synthetic()
    require(len(records) == 24, "expected 24 synthetic I_12 records")
    hits = 0
    q2_hits = 0
    for row in records:
        require(row["applicable"] is True, f"not applicable: {row}")
        require(row["R"] >= row["floor"], f"rank violation: {row}")
        if row["R"] == row["floor"]:
            hits += 1
            if row["q"] >= 2:
                q2_hits += 1
    require(hits == 20, f"expected 20/24 exact ceiling hits, got {hits}")
    require(q2_hits == 18, f"expected 18/18 exact hits for q >= 2, got {q2_hits}")
    return {"records": len(records), "exact_hits": hits, "q_ge_2_hits": q2_hits, "violations": 0}


def check_negative_controls():
    # Counterexample Y = G = 2I, Z = E = 0 fails the shared-index hypothesis.
    y = [[2, 0], [0, 2]]
    z = [[0, 0], [0, 0]]
    g = [[2, 0], [0, 2]]
    res = audit.audit(y, z, g, b=0, q=1)
    require(res["shared"] is False and res["applicable"] is False and res["floor"] is None,
            "shared-index guard failed")

    # Off-lattice Z and off-lattice G must be rejected.
    rejected = []
    for name, fn in (
        ("off_fine_lattice", lambda: audit.audit([[1, 0], [0, 1]], [[Fraction(1, 3), 0], [0, 1]], [[0, 0], [0, 0]], 2, 1)),
        ("off_coarse_lattice", lambda: audit.audit([[1, 0], [0, 1]], [[1, 0], [0, 1]], [[1, 0], [0, 0]], 2, 1)),
    ):
        try:
            fn()
        except ValueError:
            rejected.append(name)
            continue
        raise ValueError(f"negative control {name} was accepted")
    return {"shared_index_guarded": True, "rejected": sorted(rejected)}


def check_kappa_sweep_and_regrouping():
    rep = sweep.report()
    by_key = {(c["outliers"], c["bits"]): c for c in rep["comparisons"]}

    expected_first = {
        (1, 2): (Fraction(105, 64), Fraction(25316629439, 13707252075)),
        (1, 3): (Fraction(71, 32), Fraction(4273749976073, 1777262281725)),
        (1, 4): (Fraction(73, 32), Fraction(649401044255, 258650445387)),
        (3, 2): (Fraction(105, 64), Fraction(4316524513, 2227588789)),
        (3, 3): (Fraction(145, 64), Fraction(10584519073, 3415712629)),
        (3, 4): (Fraction(37, 16), Fraction(2919838228273, 905588715589)),
    }
    for key, (amp, kappa) in expected_first.items():
        fw = by_key[key]["first_win"]
        require(fw is not None, f"missing first win for {key}")
        require(fw["amplitude"] == amp, f"amplitude mismatch for {key}: {fw['amplitude']}")
        require(fw["kurtosis"] == kappa, f"kappa* mismatch for {key}: {fw['kurtosis']}")

    for bits in (2, 3, 4):
        require(by_key[(4, bits)]["wins"] == 0 and by_key[(4, bits)]["first_win"] is None,
                f"unexpected 4-spike win at {bits} bits")

    rev_3_4 = [r["amplitude"] for r in by_key[(3, 4)]["reversals"]]
    require(rev_3_4 == [Fraction(39, 16), Fraction(157, 64)],
            f"unexpected 3-spike 4-bit reversals: {rev_3_4}")

    perm = rep["permutation"]
    require(perm["kurtosis"] == Fraction(158629373203, 16423250959),
            f"iso-moment kurtosis mismatch: {perm['kurtosis']}")
    rows = {r["bits"]: r for r in perm["rows"]}
    for bits in (2, 3, 4):
        require(rows[bits]["spread"]["wrap"] < rows[bits]["spread"]["rtn"],
                f"2+2 spread failed wrap win at {bits} bits")
        require(rows[bits]["clustered"]["wrap"] > rows[bits]["clustered"]["rtn"],
                f"4+0 clustered failed RTN win at {bits} bits")
    require(rows[2]["spread"]["wrap"] == Fraction(5371, 1024)
            and rows[2]["spread"]["rtn"] == Fraction(179539, 9216)
            and rows[2]["clustered"]["wrap"] == Fraction(27963, 1024)
            and rows[2]["clustered"]["rtn"] == Fraction(26449, 2304),
            "2-bit iso-moment SSE values mismatch")
    return {
        "kappa_star_1spike": {str(b): str(expected_first[(1, b)][1]) for b in (2, 3, 4)},
        "kappa_star_3spike": {str(b): str(expected_first[(3, b)][1]) for b in (2, 3, 4)},
        "four_spike_wins": 0,
        "reversals_3spike_4bit": [str(x) for x in rev_3_4],
        "iso_moment_kurtosis": str(perm["kurtosis"]),
        "iso_moment_2bit_spread": [str(rows[2]["spread"]["wrap"]), str(rows[2]["spread"]["rtn"])],
        "iso_moment_2bit_clustered": [str(rows[2]["clustered"]["wrap"]), str(rows[2]["clustered"]["rtn"])],
    }


def check_oracle_codec_and_matvec():
    vec = sweep.sample(2, 160)
    query = tuple(Fraction((j % 7) - 3, 8) for j in range(64))
    checked = 0
    for mode in (0, 1, 2, 3):
        for bits in (2, 3, 4):
            wire = oracle.encode(mode, bits, vec)
            decoded, coarse = oracle.decode(mode, bits, wire)
            if mode in (1, 3):
                require(sum(g != 0 for g in coarse) <= mode, "exceeded exception slots")
            mv = oracle.matvec(mode, bits, wire, query)
            dot = sum(a * b for a, b in zip(decoded, query, strict=True))
            require(mv == [dot], f"matvec mismatch for mode={mode} bits={bits}")
            checked += 1
    return {"codec_modes_verified": checked}


def main():
    out = {
        "extremal_i12": check_synthetic_extremal(),
        "negative_controls": check_negative_controls(),
        "kappa_sweep": check_kappa_sweep_and_regrouping(),
        "oracle_codec": check_oracle_codec_and_matvec(),
        "verdict": "PASS",
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
