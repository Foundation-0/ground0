#!/usr/bin/env python3
"""Deterministic stdlib-only exact-Q verifier for classical Zolotarev, Gauss LNS, and Lambert Pade identities."""

from fractions import Fraction as F
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_zolotarev_d2():
    """Verify exact Zolotarev d=2, ell=1/4 equioscillation and shifted-pole rejection."""
    ell = F(1, 4)
    nodes = (ell, F(1, 2), F(1))
    values = tuple(F(10, 9) * x / (x * x + ell) for x in nodes)
    require(values == (F(8, 9), F(10, 9), F(8, 9)), f"unexpected Z2 extrema: {values}")
    # Negative control: replacing the pole 1/4 by 5/4 breaks endpoint equality.
    bad_left = ell / (ell * ell + F(5, 4))
    bad_right = F(1) / (F(1) + F(5, 4))
    require(bad_left != bad_right, "shifted pole negative control failed")
    return {
        "ell": str(ell),
        "nodes": [str(x) for x in nodes],
        "extrema": [str(v) for v in values],
        "shifted_pole_endpoint_gap": str(bad_right - bad_left),
    }


def log_interval(m, n):
    """Exact rational enclosure of ln(m/n) for m >= n > 0 via atanh series + geometric tail."""
    x = F(m - n, m + n)
    lo = sum(2 * (x ** k) / k for k in range(1, 32, 2))
    hi = lo + 2 * (x ** 33) / (33 * (1 - x * x))
    return lo, hi


def verify_gauss_row(a, b, c):
    """Check Gauss's 1812 integer A and five-place B, C (scaled by 10^5)."""
    lower, upper = log_interval(10 ** a + 1, 10 ** a)
    ln10_lo, ln10_hi = (3 * x + y for x, y in zip(log_interval(2, 1), log_interval(5, 4), strict=True))
    if (c != 100000 * a + b
            or (2 * b - 1) * ln10_hi >= 200000 * lower
            or (2 * b + 1) * ln10_lo <= 200000 * upper):
        raise ValueError(f"bad five-place table entry: {(a, b, c)}")


def check_gauss_1812_table():
    rows = (
        (0, 30103, 30103),
        (3, 43, 300043),
        (4, 4, 400004),
        (5, 0, 500000),
    )
    for a, b, c in rows:
        verify_gauss_row(a, b, c)
    # Negative control: 1-ULP perturbation on A=0 must fail enclosure.
    rejected = False
    try:
        verify_gauss_row(0, 30104, 30104)
    except ValueError:
        rejected = True
    require(rejected, "Gauss 1812 1-ULP perturbation was not rejected")
    return {"verified_entries": len(rows), "one_ulp_perturbation_rejected": rejected}


def collapse_cf(layers):
    """Exact bottom-up polynomial continuants P(z), Q(z) for b0 + b1*z + (a0 + a1*z)/(...)."""
    p, q = [F(1)], [F(0)]
    for b0, b1, a0, a1 in reversed(layers):
        r = [F(0)] * (max(len(p), len(q)) + 1)
        for poly, u, v in ((p, b0, b1), (q, a0, a1)):
            for i, coeff in enumerate(poly):
                r[i] += u * coeff
                r[i + 1] += v * coeff
        while len(r) > 1 and r[-1] == 0:
            r.pop()
        p, q = r, p
    return p, q


def eval_poly(poly, z):
    acc = F(0)
    for coeff in reversed(poly):
        acc = acc * z + coeff
    return acc


def eval_lambert_nested(n_denoms, x):
    """Exact nested evaluation of Lambert's tanh continued fraction with n_denoms denominators."""
    z = x * x
    denom = F(2 * n_denoms - 1)
    for i in range(n_denoms - 2, -1, -1):
        denom = F(2 * i + 1) + z / denom
    return x / denom


def check_lambert_pade():
    # Three-denominator identity: tanh(x) ~ x * (15 + z) / (15 + 6z) where z = x^2.
    # collapse_cf returns (P, Q) where P/Q represents 1 + z/(3 + z/5) = (15 + 6z)/(15 + z),
    # so x / (P/Q) = x * Q / P.
    p3, q3 = collapse_cf([(2 * i + 1, 0, 0, 1) for i in range(3)])
    require(p3 == [F(15), F(6)] and q3 == [F(15), F(1)], f"unexpected 3-denom collapse: {p3}, {q3}")

    probes = (F(1, 4), F(1, 2), F(1), F(3, 2), F(3), F(5))
    checked_pairs = 0
    for n_denoms in (3, 12, 17):
        p, q = collapse_cf([(2 * i + 1, 0, 0, 1) for i in range(n_denoms)])
        for x in probes:
            z = x * x
            nested = eval_lambert_nested(n_denoms, x)
            collapsed = x * eval_poly(q, z) / eval_poly(p, z)
            require(nested == collapsed, f"Lambert mismatch at n={n_denoms}, x={x}")
            checked_pairs += 1
    return {
        "lambert_3_denom_p": [str(c) for c in p3],
        "lambert_3_denom_q": [str(c) for c in q3],
        "exact_nested_vs_pade_checks": checked_pairs,
    }


def main():
    out = {
        "zolotarev_d2": check_zolotarev_d2(),
        "gauss_1812": check_gauss_1812_table(),
        "lambert_pade": check_lambert_pade(),
        "verdict": "PASS",
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
