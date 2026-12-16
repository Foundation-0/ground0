#!/usr/bin/env python3
"""Deterministic stdlib-only exact-Q verifier for exponential, MZV, cut-rank, and jet invariants."""

from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import ceil, gcd, isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def _exp_interval(x, terms=24):
    """Exact rational enclosure of exp(x) for x in [-4, 1] using shifted positive series."""
    if x < 0:
        lo, hi = _exp_interval(-x, terms=terms)
        return Q(1) / hi, Q(1) / lo
    # For x >= 0, all terms x^k/k! are positive; remainder <= term_next / (1 - x/(terms+1)).
    total = Q(1)
    term = Q(1)
    for k in range(1, terms + 1):
        term = term * x / k
        total += term
    nxt = term * x / (terms + 1)
    ratio = x / (terms + 2)
    require(ratio < 1, "exp_interval needs more terms")
    rem = nxt / (1 - ratio)
    return total, total + rem


def check_exponential_krawczyk():
    """Verify Krawczyk contraction for x*e^x - 1 = 0 on [1/2, 3/5] and sign exclusion for x*e^x + 1/2."""
    lo_x, hi_x = Q(1, 2), Q(3, 5)
    c = (lo_x + hi_x) / 2
    r = (hi_x - lo_x) / 2
    ec_lo, ec_hi = _exp_interval(c)
    fc_lo, fc_hi = c * ec_lo - 1, c * ec_hi - 1
    # Derivative f'(x) = (1 + x) * e^x is strictly increasing on [1/2, 3/5].
    el_lo, _ = _exp_interval(lo_x)
    _, eh_hi = _exp_interval(hi_x)
    j_lo, j_hi = (1 + lo_x) * el_lo, (1 + hi_x) * eh_hi
    c_inv = Q(2) / (j_lo + j_hi)
    # Contraction bound alpha = max(|1 - c_inv * j_lo|, |1 - c_inv * j_hi|) < 1.
    alpha = max(abs(1 - c_inv * j_lo), abs(1 - c_inv * j_hi))
    require(alpha < 1, f"Krawczyk did not contract: {alpha}")
    # Krawczyk interval K = c - c_inv * F(c) + [-alpha*r, alpha*r] must lie strictly inside [lo_x, hi_x].
    k_lo = c - c_inv * fc_hi - alpha * r
    k_hi = c - c_inv * fc_lo + alpha * r
    require(lo_x <= k_lo and k_hi <= hi_x, f"Krawczyk not contained: [{k_lo}, {k_hi}]")

    # Negative Lambert x*e^x + 1/4 = 0 changes sign twice on [-4, 0] (at -4, -1, 0).
    _, e_m1_hi = _exp_interval(Q(-1))
    f_m1_hi = -1 * e_m1_hi + Q(1, 4)
    # Wait: -e^(-1) + 1/4 < 0 since e < 4; use lower bound on e^(-1) for upper bound on -e^(-1)!
    e_m1_lo, _ = _exp_interval(Q(-1))
    require(-e_m1_lo + Q(1, 4) < 0, "expected negative value at x=-1 for x*e^x + 1/4")
    e_m4_lo, e_m4_hi = _exp_interval(Q(-4))
    require(-4 * e_m4_hi + Q(1, 4) > 0, "expected positive value at x=-4 for x*e^x + 1/4")
    # Global minimum of x*e^x is -e^(-1) > -1/2, so x*e^x + 1/2 > 0 everywhere.
    require(-e_m1_hi + Q(1, 2) > 0, "expected x*e^x + 1/2 > 0 at global minimum x=-1")
    return {
        "omega_box": [str(lo_x), str(hi_x)],
        "krawczyk_contraction_lt_1": True,
        "lambert_minus_quarter_sign_changes": 2,
        "lambert_minus_half_excluded": True,
    }


def _encode_mzv(idx):
    return "".join("1" + "0" * (k - 1) for k in idx)


def _decode_mzv(bits):
    return tuple(len(run) + 1 for run in bits.split("1")[1:])


def _dual_mzv(idx):
    return _decode_mzv(_encode_mzv(idx)[::-1].translate(str.maketrans("01", "10")))


def check_mzv_structure():
    dims = []
    a, b, c = 0, 0, 1
    for _ in range(13):
        dims.append(c)
        a, b, c = b, c, a + b
    require(dims == [1, 0, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12], f"Zagier dims mismatch: {dims}")

    total_words = 1  # empty word at weight 0
    duality_checked = 0
    for w in range(2, 13):
        words = tuple(_decode_mzv("1" + "".join(t) + "0") for t in product("01", repeat=w - 2))
        require(len(words) == (1 << (w - 2)), f"word count mismatch at weight {w}")
        total_words += len(words)
        for u in words:
            d = _dual_mzv(u)
            require(sum(d) == w and d[-1] >= 2 and _dual_mzv(d) == u, f"duality failed on {u}")
            duality_checked += 1
        hoffman = [u for u in words if all(part in (2, 3) for part in u)]
        require(len(hoffman) == dims[w], f"Hoffman count mismatch at weight {w}")
    require(total_words == 2048 and duality_checked == 2047, "total MZV word count mismatch")
    # Verify exact duality on the documented weight-8 index (1, 2, 5) <-> (1, 1, 1, 2, 3).
    require(_dual_mzv((1, 2, 5)) == (1, 1, 1, 2, 3), "dual((1,2,5)) mismatch")
    return {
        "zagier_d0_to_d12": dims,
        "admissible_words_through_w12": total_words,
        "duality_involutions_verified": duality_checked,
    }


def _log_bounds(t):
    whole = (1 + isqrt(t.numerator // t.denominator)).bit_length() - 1
    if t == ((1 << whole) - 1) ** 2:
        yield whole, whole
        return
    digits = 16
    while True:
        unit = 1 << (2 * digits)
        root = isqrt(unit * unit * t.numerator // t.denominator)
        lo = (unit + root) >> whole
        hi = lo + 1
        prefix, scale = whole, 1
        for _ in range(digits):
            lo = lo * lo // unit
            hi = (hi * hi + unit - 1) // unit
            if lo >= 2 * unit:
                bit = 1
                lo, hi = lo // 2, (hi + 1) // 2
            elif hi <= 2 * unit:
                bit = 0
            else:
                break
            prefix = 2 * prefix + bit
            scale *= 2
        yield Q(prefix, scale), Q(prefix + 1, scale)
        digits *= 2


def _cut_rank_floor(r, b, q, eps2):
    a = (1 - eps2) * r
    for lo, hi in _log_bounds(eps2 / (1 - eps2)):
        low_num = max(0, ceil(a * (q - hi)))
        high_num = max(0, ceil(a * (q - lo)))
        if low_num == high_num:
            return max(1, (low_num + q + b - 1) // (q + b))
    raise ArithmeticError("unresolved cut-rank ceiling")


def _diagonal_witness_err2(r, b, q):
    width = 1 + b // q
    full, rem = divmod(r, width)
    blocks = [width] * full + ([rem] if rem else [])
    err = sum(sum((h - d) * Q(1, 1 << (2 * q * d)) for d in range(1, h)) for h in blocks)
    return len(blocks), err / r


def check_shared_index_attainment():
    r, q, eps2 = 32, 4, Q(1, 256)
    expected = (
        (0, 32, Q(0)),
        (4, 16, Q(1, 512)),
        (8, 11, Q(2693, 1048576)),
        (12, 8, Q(197121, 67108864)),
        (16, 7, Q(210306563, 68719476736)),
    )
    for b, want_rank, want_err2 in expected:
        floor = _cut_rank_floor(r, b, q, eps2)
        w_rank, w_err2 = _diagonal_witness_err2(r, b, q)
        require(floor == want_rank and w_rank == want_rank, f"rank mismatch at b={b}: {floor} vs {w_rank}")
        require(w_err2 == want_err2 and w_err2 <= eps2, f"err2 mismatch at b={b}: {w_err2}")
    # Open gap check at b=6: floor 13 vs diagonal witness 16.
    floor6 = _cut_rank_floor(r, 6, q, eps2)
    w_rank6, _ = _diagonal_witness_err2(r, 6, q)
    require((floor6, w_rank6) == (13, 16), f"unexpected b=6 gap: {(floor6, w_rank6)}")
    return {"exact_attainment_points": len(expected), "b6_floor_vs_witness": [floor6, w_rank6]}


def _solve_linear(rows, n):
    a = [[Q(v) for v in row] for row in rows]
    pivots = []
    for col in range(n):
        i = len(pivots)
        pivot = next((j for j in range(i, len(a)) if a[j][col]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        lead = a[i][col]
        a[i][col:] = [v / lead for v in a[i][col:]]
        for row in a[i + 1:]:
            factor = row[col]
            if factor:
                row[col:] = [v - factor * rv for v, rv in zip(row[col:], a[i][col:], strict=True)]
        pivots.append(col)
    if any(row[n] for row in a[len(pivots):]):
        return None
    res = [Q(0)] * n
    for i in reversed(range(len(pivots))):
        j = pivots[i]
        res[j] = a[i][n] - sum(a[i][k] * res[k] for k in range(j + 1, n))
    return res


def _line_decode(nodes, samples, method):
    deg = 4
    if method == "lagrange":
        return _solve_linear(
            [[t ** j for j in range(deg + 1)] + [val] for t, (val, _) in zip(nodes, samples, strict=True)][: deg + 1],
            deg + 1,
        )
    order = 2 if method == "jets" else 1
    errors = (len(samples) - (deg // order + 1)) // 2
    k = errors * order
    rows = []
    for t, (val, deriv) in zip(nodes, samples, strict=True):
        powers = [t ** i for i in range(deg + k + 1)]
        rows.append(powers + [-val * x for x in powers[:k]] + [val * powers[k]])
        if order == 2:
            diffs = [0] + [i * powers[i - 1] for i in range(1, len(powers))]
            rhs = [deriv * powers[i] + val * diffs[i] for i in range(k + 1)]
            rows.append(diffs + [-x for x in rhs[:k]] + [rhs[k]])
    sol = _solve_linear(rows, deg + 2 * k + 1)
    if sol is None:
        return None
    num = sol[:-k]
    loc = sol[-k:] + [Q(1)]
    quot = [Q(0)] * (deg + 1)
    for j in reversed(range(deg + 1)):
        quot[j] = num[j + k]
        for i, e in enumerate(loc):
            num[j + i] -= quot[j] * e
    if any(num):
        return None
    bad = 0
    for t, (val, deriv) in zip(nodes, samples, strict=True):
        p_val = sum(c * (t ** i) for i, c in enumerate(quot))
        p_der = sum(i * c * (t ** (i - 1)) for i, c in enumerate(quot) if i)
        if p_val != val or (order == 2 and p_der != deriv):
            bad += 1
    return quot if bad <= errors else None


def check_abc_and_jets():
    # Exact top sweep triple (1, 4374, 4375) and Reyssat (2, 6436341, 6436343).
    require(1 + 4374 == 4375 and gcd(1, 4374) == 1, "4375 sum error")
    require(4374 == 2 * (3 ** 7) and 4375 == (5 ** 4) * 7, "4375 factorization error")
    rad1 = 2 * 3 * 5 * 7
    require(rad1 == 210 and Q(4375 ** 2, rad1 ** 3) == Q(3125, 1512), "4375 multiplier mismatch")

    require(2 + 6436341 == 6436343 and gcd(2, 6436341) == 1, "Reyssat sum error")
    require(6436341 == (3 ** 10) * 109 and 6436343 == 23 ** 5, "Reyssat factorization error")
    rad_r = 2 * 3 * 109 * 23
    require(rad_r == 15042, "Reyssat radical mismatch")

    # Dual-packet Hermite selector h(t) = 1 - 3 t^2 + 2 t^3: h(0)=1, h'(0)=0, h(1)=0, h'(1)=0.
    h = lambda t: 1 - 3 * t * t + 2 * t * t * t
    hp = lambda t: -6 * t + 6 * t * t
    require((h(0), hp(0), h(1), hp(1)) == (1, 0, 0, 0), "Hermite selector flatness failed")

    # Exact univariate line recovery on the 7 canonical nodes (-3,-2,-1,1,2,3,4) with 2 corrupted positions.
    nodes = (-3, -2, -1, 1, 2, 3, 4)
    poly = [Q(3), Q(-2), Q(5), Q(-1), Q(4)]
    clean = [
        (sum(c * (t ** i) for i, c in enumerate(poly)),
         sum(i * c * (t ** (i - 1)) for i, c in enumerate(poly) if i))
        for t in nodes
    ]
    counts = {m: 0 for m in ("jets", "rs", "lagrange")}
    for bad_pair in combinations(range(len(nodes)), 2):
        corrupted = list(clean)
        for idx in bad_pair:
            corrupted[idx] = (corrupted[idx][0] + Q(17), corrupted[idx][1] - Q(11))
        for m in counts:
            if _line_decode(nodes, corrupted, m) == poly:
                counts[m] += 1
    require(counts == {"jets": 21, "rs": 0, "lagrange": 1}, f"unexpected 2-fault counts: {counts}")
    return {
        "top_sweep_sq_multiplier": "3125/1512",
        "reyssat_radical": rad_r,
        "hermite_flat_selector": True,
        "two_fault_recovery_of_21": counts,
    }


def main():
    out = {
        "exponential_krawczyk": check_exponential_krawczyk(),
        "mzv_structure": check_mzv_structure(),
        "shared_index_attainment": check_shared_index_attainment(),
        "abc_and_jets": check_abc_and_jets(),
        "verdict": "PASS",
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
