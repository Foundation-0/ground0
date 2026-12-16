#!/usr/bin/env python3
"""Independent zero-float replay verifier for the Delsarte d=17..23 kissing atlas
and the Popper Machine -> Pure-Init Lean 4.36.0 theorem & escalation study.

Stdlib-only, zero bare asserts, deterministic JSON output across
`-I -B`, `-I -O -B`, and `-I -B -W error`.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

STUDY_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_KISSING_BOUNDS = {
    17: 12218,
    18: 17877,
    19: 25900,
    20: 37974,
    21: 56851,
    22: 86537,
    23: 128095,
}
FORBIDDEN_LEAN_TOKENS = (
    "sorry",
    "admit",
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
    "lemma",
    "example",
    "Classical.choice",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)
ALLOWED_AXIOMS = frozenset({"propext"})


class VerificationError(RuntimeError):
    """Raised on any strict verification failure (never uses bare assert)."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q (low-degree first)
# ---------------------------------------------------------------------------

def poly_trim(p):
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_scale(c, a):
    return poly_trim([c * x for x in a])


def poly_mul(a, b):
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    return poly_trim(res)


def poly_eval(p, x):
    acc = Fraction(0)
    for coeff in reversed(p):
        acc = acc * x + coeff
    return acc


def gegenbauer_basis_q(d, degree):
    """Normalized Gegenbauer polynomials G_k^(d)(t) with G_k^(d)(1) = 1."""
    basis = [[Fraction(1)]]
    if degree >= 1:
        basis.append([Fraction(0), Fraction(1)])
    for k in range(1, degree):
        # (k + d - 2) G_{k+1}(t) = (2k + d - 2) t G_k(t) - k G_{k-1}(t)
        denom = Fraction(k + d - 2)
        c_t = Fraction(2 * k + d - 2) / denom
        c_prev = -Fraction(k) / denom
        t_gk = [Fraction(0)] + [c_t * x for x in basis[k]]
        term_prev = poly_scale(c_prev, basis[k - 1])
        basis.append(poly_add(t_gk, term_prev))
    return basis


def parse_frac(pair):
    require(isinstance(pair, list) and len(pair) == 2, f"invalid fraction pair: {pair!r}")
    num, den = pair
    require(
        isinstance(num, int) and not isinstance(num, bool)
        and isinstance(den, int) and not isinstance(den, bool) and den > 0,
        f"invalid fraction integers: {pair!r}",
    )
    return Fraction(num, den)


def verify_kissing_atlas(study_root):
    certs_path = study_root / "certificates" / "kissing_d17_23_certs.json"
    lean_path = study_root / "lean" / "KissingD17To23.lean"
    require(certs_path.is_file(), f"missing {certs_path}")
    require(lean_path.is_file(), f"missing {lean_path}")

    certs = json.loads(certs_path.read_text(encoding="utf-8"))
    require(isinstance(certs, list) and len(certs) == 7, "expected exactly 7 certificates (d=17..23)")
    lean_text = lean_path.read_text(encoding="utf-8")

    seen_dims = {}
    for cert in certs:
        d = cert.get("d")
        deg = cert.get("degree")
        ub = cert.get("upper_bound")
        require(d in EXPECTED_KISSING_BOUNDS, f"unexpected dimension d={d!r}")
        require(d not in seen_dims, f"duplicate dimension d={d}")
        require(ub == EXPECTED_KISSING_BOUNDS[d], f"d={d}: ub={ub} != {EXPECTED_KISSING_BOUNDS[d]}")
        require(isinstance(deg, int) and deg >= 1, f"d={d}: invalid degree {deg!r}")

        coeffs = [parse_frac(c) for c in cert["coeffs"]]
        require(len(coeffs) == deg + 1, f"d={d}: len(coeffs)={len(coeffs)} != deg+1")
        require(coeffs[0] == 1, f"d={d}: c_0={coeffs[0]} != 1")
        for k, ck in enumerate(coeffs):
            require(ck >= 0, f"d={d}: negative c_{k}={ck}")

        basis = gegenbauer_basis_q(d, deg)
        for k, gk in enumerate(basis):
            require(poly_eval(gk, Fraction(1)) == 1, f"d={d}: G_{k}(1) != 1")

        f_poly = [Fraction(0)]
        for ck, gk in zip(coeffs, basis):
            f_poly = poly_add(f_poly, poly_scale(ck, gk))

        f1_json = parse_frac(cert["f1"])
        f1_sum = sum(coeffs, Fraction(0))
        f1_eval = poly_eval(f_poly, Fraction(1))
        require(f1_json == f1_sum == f1_eval, f"d={d}: f(1) mismatch")
        require(Fraction(ub) <= f1_sum < Fraction(ub + 1), f"d={d}: floor(f(1)) != {ub}")

        c_const = parse_frac(cert["C"])
        require(c_const > 0, f"d={d}: C <= 0")

        rlin = [parse_frac(a) for a in cert["right_lin"]]
        llin = [parse_frac(b) for b in cert["left_lin"]]
        quads = [(parse_frac(q[0]), parse_frac(q[1])) for q in cert["quads"]]
        r_poly = poly_trim([parse_frac(rc) for rc in cert["R"]])
        require(r_poly == [Fraction(0)], f"d={d}: nonzero remainder R={r_poly}")
        require(len(rlin) + len(llin) + 2 * len(quads) == deg, f"d={d}: factor degree mismatch")

        rhs = [c_const]
        for a in rlin:
            require(a >= Fraction(1, 2), f"d={d}: right linear root {a} < 1/2")
            rhs = poly_mul(rhs, [a, Fraction(-1)])
        for b in llin:
            require(b <= Fraction(-1), f"d={d}: left linear root {b} > -1")
            rhs = poly_mul(rhs, [-b, Fraction(1)])
        for r, s in quads:
            rhs = poly_mul(rhs, [r * r + s * s, -2 * r, Fraction(1)])

        neg_f = poly_scale(Fraction(-1), f_poly)
        require(neg_f == rhs, f"d={d}: polynomial identity -f(t) == factored RHS failed")

        # Cross-check exact parameters embedded in KissingD17To23.lean
        block_re = re.compile(
            rf"def cert_d{d}\s*:\s*DelsarteCert\s*where\s+"
            rf"d\s*:=\s*{d}\s+"
            rf"deg\s*:=\s*{deg}\s+"
            rf"ub\s*:=\s*{ub}\s+"
            rf"dLhs\s*:=\s*(\d+)\s+"
            rf"dLhsRed\s*:=\s*(\d+)\s+"
            rf"dRhsRed\s*:=\s*(\d+)\s+"
            rf"cScaled\s*:=\s*\[([^\]]+)\]\s+"
            rf"cNum\s*:=\s*(\d+)\s+"
            rf"rlin\s*:=\s*\[([^\]]*)\]\s+"
            rf"llin\s*:=\s*\[([^\]]*)\]\s+"
            rf"quads\s*:=\s*\[([^\]]*)\]",
            re.MULTILINE,
        )
        m = block_re.search(lean_text)
        require(m is not None, f"d={d}: matching def cert_d{d} not found in KissingD17To23.lean")
        d_lhs = int(m.group(1))
        d_lhs_red = int(m.group(2))
        d_rhs_red = int(m.group(3))
        c_scaled = [int(tok.strip()) for tok in m.group(4).split(",") if tok.strip()]
        c_num = int(m.group(5))
        rlin_raw = m.group(6).strip()
        llin_raw = m.group(7).strip()
        quads_raw = m.group(8).strip()

        def parse_lean_pairs(raw, label):
            if not raw:
                return []
            pat = re.compile(r"\(\s*(-?\d+)\s*,\s*(\d+)\s*\)")
            pairs = [(int(a), int(b)) for a, b in pat.findall(raw)]
            rebuilt = ", ".join(f"({a}, {b})" for a, b in pairs)
            norm_raw = re.sub(r"\s+", " ", raw).replace("( ", "(").replace(" )", ")").replace(" ,", ",")
            require(rebuilt == norm_raw, f"d={d}: malformed Lean {label} literal")
            for _, den in pairs:
                require(den > 0, f"d={d}: non-positive denominator in Lean {label}")
            return pairs

        def parse_lean_triples(raw, label):
            if not raw:
                return []
            pat = re.compile(r"\(\s*(-?\d+)\s*,\s*(-?\d+)\s*,\s*(\d+)\s*\)")
            triples = [(int(a), int(b), int(q)) for a, b, q in pat.findall(raw)]
            rebuilt = ", ".join(f"({a}, {b}, {q})" for a, b, q in triples)
            norm_raw = re.sub(r"\s+", " ", raw).replace("( ", "(").replace(" )", ")").replace(" ,", ",")
            require(rebuilt == norm_raw, f"d={d}: malformed Lean {label} literal")
            for _, _, den in triples:
                require(den > 0, f"d={d}: non-positive denominator in Lean {label}")
            return triples

        lean_rlin = parse_lean_pairs(rlin_raw, "rlin")
        lean_llin = parse_lean_pairs(llin_raw, "llin")
        lean_quads = parse_lean_triples(quads_raw, "quads")

        require(c_num == cert["C"][0], f"d={d}: Lean cNum != JSON C[0]")
        require(len(c_scaled) == len(coeffs), f"d={d}: Lean cScaled length mismatch")
        for k, (cs, ck) in enumerate(zip(c_scaled, coeffs)):
            require(Fraction(cs, d_lhs) == ck, f"d={d}: Lean cScaled[{k}]/dLhs != c_{k}")
        require(
            [Fraction(a, b) for a, b in lean_rlin] == rlin,
            f"d={d}: Lean rlin != JSON right_lin",
        )
        require(
            [Fraction(a, b) for a, b in lean_llin] == llin,
            f"d={d}: Lean llin != JSON left_lin",
        )
        require(
            [(Fraction(rn, qd), Fraction(sn, qd)) for rn, sn, qd in lean_quads] == quads,
            f"d={d}: Lean quads != JSON quads",
        )
        d_rhs = cert["C"][1]
        for _, ad in lean_rlin:
            d_rhs *= ad
        for _, bd in lean_llin:
            d_rhs *= bd
        for _, _, qd in lean_quads:
            d_rhs *= qd * qd
        g_red = math.gcd(d_lhs, d_rhs)
        require(d_lhs_red == d_lhs // g_red, f"d={d}: Lean dLhsRed != reduced dLhs")
        require(d_rhs_red == d_rhs // g_red, f"d={d}: Lean dRhsRed != reduced dRhs")

        seen_dims[d] = {"degree": deg, "upper_bound": ub, "f1_exact": f"{f1_sum.numerator}/{f1_sum.denominator}"}

    require(sorted(seen_dims) == sorted(EXPECTED_KISSING_BOUNDS), "missing dimensions in d=17..23")
    return {
        "dimensions_verified": len(seen_dims),
        "bounds": {str(k): seen_dims[k]["upper_bound"] for k in sorted(seen_dims)},
    }


# ---------------------------------------------------------------------------
# Exact arithmetic & coding-theory replay for Popper escalation witnesses
# ---------------------------------------------------------------------------

def is_prime_exact(n):
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def factorize_exact(n):
    require(isinstance(n, int) and n >= 1, f"invalid integer for factorization: {n!r}")
    out = []
    rem = n
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            e = 0
            while rem % d == 0:
                rem //= d
                e += 1
            out.append((d, e))
        d = 3 if d == 2 else d + 2
    if rem > 1:
        out.append((rem, 1))
    return out


def arith_from_factors(factors):
    n = 1
    phi = 1
    sigma = 1
    tau = 1
    rad = 1
    seen = set()
    for p, e in factors:
        require(is_prime_exact(p) and e >= 1 and p not in seen, f"invalid prime factor {(p, e)!r}")
        seen.add(p)
        pe = p ** e
        n *= pe
        phi *= (p - 1) * (p ** (e - 1))
        sigma *= (p ** (e + 1) - 1) // (p - 1)
        tau *= e + 1
        rad *= p
    return {"n": n, "phi": phi, "sigma": sigma, "tau": tau, "rad": rad}


def fwht_unnormalized(xs):
    a = list(xs)
    n = len(a)
    require(n > 0 and (n & (n - 1)) == 0, f"FWHT length must be power of two, got {n}")
    h = 1
    while h < n:
        for i in range(0, n, 2 * h):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h <<= 1
    return a


def q4_rel_mse_exact(xs):
    """Exact rational Q4 relative MSE matching Popper Machine's half-up tie rule."""
    linf = max(abs(v) for v in xs)
    l2sq = sum(v * v for v in xs)
    require(linf > 0 and l2sq > 0, "zero vector in Q4 replay")
    err_num = 0
    for v in xs:
        mag = (14 * abs(v) + linf) // (2 * linf)
        if mag > 7:
            mag = 7
        q_signed = mag if v >= 0 else -mag
        diff = 7 * v - linf * q_signed
        err_num += diff * diff
    return Fraction(err_num, 49 * l2sq)


def erdos_straus_has_solution_for_x(n, x):
    """Exact necessary & sufficient divisor check for 4/n - 1/x = 1/y + 1/z (y,z >= 1).

    Writing D = 4*x - n > 0 and M = n * x, positive integers y <= z satisfy
    D / M = 1/y + 1/z iff (D*y - M)*(D*z - M) = M^2, i.e., iff M^2 has a divisor
    u <= M with (M + u) % D == 0.
    """
    denom = 4 * x - n
    if denom <= 0:
        return False
    m = n * x
    # Combine factorizations of n and x to factor m^2 cleanly
    fac_map = {}
    for p, e in factorize_exact(n) + factorize_exact(x):
        fac_map[p] = fac_map.get(p, 0) + 2 * e
    divs = [1]
    for p, e in fac_map.items():
        cur = []
        pe = 1
        for _ in range(e + 1):
            for d in divs:
                val = d * pe
                if val <= m:
                    cur.append(val)
            pe *= p
        divs = cur
    for u in divs:
        if (m + u) % denom == 0:
            return True
    return False


def f2_rref_basis(rows):
    """Return a reduced row echelon basis over F_2 (each row is a bitmask int)."""
    basis = []
    for r in rows:
        v = r
        for piv, b in basis:
            if (v >> piv) & 1:
                v ^= b
        if v:
            piv = v.bit_length() - 1
            basis = [(p, b ^ v if ((b >> piv) & 1) else b) for p, b in basis]
            basis.append((piv, v))
            basis.sort(key=lambda t: t[0], reverse=True)
    return [b for _, b in basis]


def f2_nullspace_basis(rows, n):
    """Exact basis of ker(H) over F_2 where H has rows as n-bit integers."""
    rref = f2_rref_basis(rows)
    piv_cols = {b.bit_length() - 1: b for b in rref}
    free_cols = [c for c in range(n) if c not in piv_cols]
    null_basis = []
    for fc in free_cols:
        vec = 1 << fc
        for pc, row in piv_cols.items():
            if (row >> fc) & 1:
                vec |= 1 << pc
        null_basis.append(vec)
    return rref, null_basis


def f2_in_span(vec, rref_basis):
    v = vec
    for b in rref_basis:
        piv = b.bit_length() - 1
        if (v >> piv) & 1:
            v ^= b
    return v == 0


def f2_min_nonzero_weight(basis):
    k = len(basis)
    require(k <= 20, f"basis size {k} too large for exhaustive weight enumeration")
    best = None
    cur = 0
    for step in range(1, 1 << k):
        bit = (step & -step).bit_length() - 1
        cur ^= basis[bit]
        w = cur.bit_count()
        if best is None or w < best:
            best = w
    return best


def css_exact_distance_small_ker(h_check, h_stab, n):
    """Exact CSS distance min { wt(v) : v in ker(h_check) \\ rowspace(h_stab) }."""
    _, ker_basis = f2_nullspace_basis(h_check, n)
    stab_rref = f2_rref_basis(h_stab)
    require(len(ker_basis) <= 16, f"ker dim {len(ker_basis)} too large for exact enumeration")
    best = None
    cur = 0
    for step in range(1, 1 << len(ker_basis)):
        bit = (step & -step).bit_length() - 1
        cur ^= ker_basis[bit]
        if not f2_in_span(cur, stab_rref):
            w = cur.bit_count()
            if best is None or w < best:
                best = w
    return best


def css_exact_distance_3_check(h_check, h_stab, n):
    """Exact verification that CSS distance == 3 (no logical of wt 1 or 2, witness of wt 3)."""
    stab_rref = f2_rref_basis(h_stab)
    for i in range(n):
        v = 1 << i
        if all(((r & v).bit_count() & 1) == 0 for r in h_check):
            require(f2_in_span(v, stab_rref), f"found weight-1 logical at bit {i}")
    for i in range(n):
        for j in range(i + 1, n):
            v = (1 << i) | (1 << j)
            if all(((r & v).bit_count() & 1) == 0 for r in h_check):
                require(f2_in_span(v, stab_rref), f"found weight-2 logical at ({i},{j})")
    found_wt3 = False
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                v = (1 << i) | (1 << j) | (1 << k)
                if all(((r & v).bit_count() & 1) == 0 for r in h_check) and not f2_in_span(v, stab_rref):
                    found_wt3 = True
                    break
            if found_wt3:
                break
        if found_wt3:
            break
    require(found_wt3, "no weight-3 logical operator found")
    return 3


def verify_popper_witnesses(study_root, kissing_thms, popper_thms):
    wpath = study_root / "certificates" / "popper_escalation_witnesses.json"
    require(wpath.is_file(), f"missing {wpath}")
    data = json.loads(wpath.read_text(encoding="utf-8"))
    require(data.get("schema_version") == "popper_escalation_v1", "bad witness schema_version")

    counts = data.get("lean_public_theorem_counts", {})
    require(counts.get("KissingD17To23") == len(kissing_thms), "KissingD17To23 theorem count mismatch")
    require(counts.get("PopperSurvivors") == len(popper_thms), "PopperSurvivors theorem count mismatch")
    require(counts.get("total") == len(kissing_thms) + len(popper_thms), "total theorem count mismatch")

    popper_full = {f"PopperLeanKissing.PopperSurvivors.{t}" for t in popper_thms}
    proved = data.get("proved_universal_survivors", [])
    require(len(proved) >= 35, "too few proved survivor groups")
    for entry in proved:
        require(entry["lean_theorem"] in popper_full, f"missing Lean theorem {entry['lean_theorem']}")

    refuted = data.get("refuted_empirical_survivors", [])
    require(len(refuted) == 13, f"expected 13 refutation clusters, got {len(refuted)}")
    refuted_ids = []
    for rec in refuted:
        if rec["lean_refutation"] is not None:
            require(rec["lean_refutation"] in popper_full, f"missing Lean refutation {rec['lean_refutation']}")
        refuted_ids.extend(rec["refuted_popper_ids"])
        rid = rec["id"]

        if rid == "ref_fwht_spike_q4":
            x = rec["x"]
            require(len(x) == 16 and sum(x) == 0, f"{rid}: x must be length-16 mean-centered")
            y = fwht_unnormalized(x)
            require(y == rec["expected_y"], f"{rid}: FWHT(x) mismatch")
            q4_y = q4_rel_mse_exact(y)
            l2sq_y = sum(v * v for v in y)
            linf_y = max(abs(v) for v in y)
            crest_y_sq = Fraction(16 * linf_y * linf_y, l2sq_y)
            require(q4_y == Fraction(1, 15), f"{rid}: q4_rel_mse_y={q4_y} != 1/15")
            require(crest_y_sq == Fraction(224, 15), f"{rid}: crest_y_sq={crest_y_sq} != 224/15")
            require(q4_y > Fraction(1, 16) and q4_y > Fraction(1, 25), f"{rid}: Q4 refutation failed")
            require(196 * q4_y > Fraction(3, 4) * crest_y_sq, f"{rid}: sym_2150 refutation failed")
            require((196 * q4_y) / crest_y_sq == Fraction(7, 8), f"{rid}: sharp ratio != 7/8")

        elif rid == "ref_fwht_selfdual_crest":
            x = rec["x"]
            require(len(x) == 16 and sum(x) == 0, f"{rid}: x must be length-16 mean-centered")
            y = fwht_unnormalized(x)
            cx = Fraction(16 * max(abs(v) for v in x) ** 2, sum(v * v for v in x))
            cy = Fraction(16 * max(abs(v) for v in y) ** 2, sum(v * v for v in y))
            kx = Fraction(16 * sum(v ** 4 for v in x), sum(v * v for v in x) ** 2)
            ky = Fraction(16 * sum(v ** 4 for v in y), sum(v * v for v in y) ** 2)
            require(cx == Fraction(4, 3) and cy == Fraction(4, 3), f"{rid}: crest mismatch")
            require(kx == Fraction(4, 3) and ky == Fraction(4, 3), f"{rid}: kurt mismatch")
            require(cx * cy < 2 and cx + cy < 3 and kx * ky < 2, f"{rid}: refutation inequalities failed")

        elif rid == "ref_nat_primorial_phi":
            info = arith_from_factors(rec["factors"])
            require(info["n"] == rec["n"], f"{rid}: n product mismatch")
            require(info["phi"] == rec["exact_values"]["phi"], f"{rid}: phi mismatch")
            require(6 * info["phi"] == rec["exact_values"]["six_phi"] < info["n"], f"{rid}: 6*phi >= n")

        elif rid == "ref_nat_abundant_sigma_4_2":
            info = arith_from_factors(rec["factors"])
            require(info["n"] == rec["n"], f"{rid}: n product mismatch")
            require(info["sigma"] == rec["exact_values"]["sigma"], f"{rid}: sigma mismatch")
            require(5 * info["sigma"] == rec["exact_values"]["five_sigma"] > 21 * info["n"], f"{rid}: 5*sigma <= 21*n")

        elif rid == "ref_nat_superabundant_sigma_5":
            info = arith_from_factors(rec["factors"])
            require(info["n"] == rec["n"], f"{rid}: n product mismatch")
            require(info["sigma"] == rec["exact_values"]["sigma"], f"{rid}: sigma mismatch")
            require(info["sigma"] > 5 * info["n"], f"{rid}: sigma <= 5*n")
            require(info["phi"] + info["sigma"] > 5 * info["n"], f"{rid}: phi+sigma <= 5*n")

        elif rid == "ref_nat_erdos_straus_526681":
            n = rec["n"]
            x_min = rec["es_min_x"]
            y = rec["es_y"]
            z = rec["es_z"]
            require(is_prime_exact(n) and n % 840 == 1, f"{rid}: n must be prime == 1 mod 840")
            x_start = (n + 3) // 4
            for x_try in range(x_start, x_min):
                require(not erdos_straus_has_solution_for_x(n, x_try), f"{rid}: unexpected ES solution at x={x_try}")
            require(x_min >= 1 and y >= 1 and z >= 1, f"{rid}: nonpositive ES denominators")
            require(4 * x_min * y * z == n * (y * z + x_min * z + x_min * y), f"{rid}: ES identity failed")
            require(4 * x_min - n == rec["four_x_minus_n"] and 4 * x_min - n > 40, f"{rid}: 4x-n <= 40")

        elif rid == "ref_coprime_tau_1260":
            a, b, c = rec["a"], rec["b"], rec["c"]
            require(a >= 1 and b >= 1 and a + b == c and math.gcd(a, b) == 1, f"{rid}: invalid coprime triple")
            ta = arith_from_factors(factorize_exact(a))["tau"]
            tb = arith_from_factors(factorize_exact(b))["tau"]
            tc = arith_from_factors(factorize_exact(c))["tau"]
            require(ta == rec["exact_values"]["tau_a"] and tb == rec["exact_values"]["tau_b"] and tc == rec["exact_values"]["tau_c"], f"{rid}: tau mismatch")
            require(tc > 16 * ta * tb, f"{rid}: tau(c) <= 16*tau(a)*tau(b)")

        elif rid == "ref_coprime_sigma_55440":
            a, b, c = rec["a"], rec["b"], rec["c"]
            require(a >= 1 and b >= 1 and a + b == c and math.gcd(a, b) == 1, f"{rid}: invalid coprime triple")
            sa = arith_from_factors(factorize_exact(a))["sigma"]
            sb = arith_from_factors(factorize_exact(b))["sigma"]
            sc = arith_from_factors(factorize_exact(c))["sigma"]
            require(sa == rec["exact_values"]["sigma_a"] and sb == rec["exact_values"]["sigma_b"] and sc == rec["exact_values"]["sigma_c"], f"{rid}: sigma mismatch")
            require(sc > 4 * (sa + sb), f"{rid}: sigma(c) <= 4*(sigma(a)+sigma(b))")

        elif rid == "ref_coprime_abc_reyssat":
            a, b, c = rec["a"], rec["b"], rec["c"]
            require(a >= 1 and b >= 1 and a + b == c and math.gcd(a, b) == 1, f"{rid}: invalid coprime triple")
            rad = arith_from_factors(factorize_exact(a * b * c))["rad"]
            require(rad == rec["exact_values"]["rad_abc"], f"{rid}: rad(abc) mismatch")
            require(c > 50 * rad, f"{rid}: c <= 50*rad(abc)")

        elif rid == "ref_sidon_shifted_3_4":
            elems = rec["elems"]
            require(len(elems) >= 2 and all(elems[i] < elems[i + 1] for i in range(len(elems) - 1)), f"{rid}: not strictly increasing")
            sums = [elems[i] + elems[j] for i in range(len(elems)) for j in range(i, len(elems))]
            require(len(sums) == len(set(sums)), f"{rid}: not a Sidon set")
            k = len(elems)
            span = elems[-1] - elems[0]
            require(k == rec["exact_values"]["k"] and span == rec["exact_values"]["span"], f"{rid}: k/span mismatch")
            require(sum(elems) == rec["exact_values"]["sum_elems"] > 2 * k * span, f"{rid}: sum_elems <= 2*k*span")

        elif rid == "ref_f2_linear_n1":
            n = rec["n"]
            rows = rec["rows"]
            rref = f2_rref_basis(rows)
            k = len(rref)
            d = f2_min_nonzero_weight(rref)
            require(n == 1 and k == 1 and d == 1, f"{rid}: expected [1,1,1] code")
            require(2 * k * d > n * n and 10 * (k + d) > 15 * n, f"{rid}: linear code refutation failed")

        elif rid == "ref_css_hamming_31_21_3":
            n, hx, hz = rec["n"], rec["hx"], rec["hz"]
            require(n == 31, f"{rid}: expected n=31")
            for rx_row in hx:
                for rz_row in hz:
                    require(((rx_row & rz_row).bit_count() & 1) == 0, f"{rid}: HX*HZ^T != 0")
            rx = len(f2_rref_basis(hx))
            rz = len(f2_rref_basis(hz))
            k = n - rx - rz
            dx = css_exact_distance_3_check(hz, hx, n)
            dz = css_exact_distance_3_check(hx, hz, n)
            d = min(dx, dz)
            require((rx, rz, k, dx, dz, d) == (5, 5, 21, 3, 3, 3), f"{rid}: CSS params mismatch")
            require(k * d * d > 6 * n and 2 * k * d > 3 * n, f"{rid}: CSS Hamming refutation failed")

        elif rid == "ref_css_surface_25_1_5":
            n, hx, hz = rec["n"], rec["hx"], rec["hz"]
            require(n == 25, f"{rid}: expected n=25")
            for rx_row in hx:
                for rz_row in hz:
                    require(((rx_row & rz_row).bit_count() & 1) == 0, f"{rid}: HX*HZ^T != 0")
            hx_rref = f2_rref_basis(hx)
            hz_rref = f2_rref_basis(hz)
            rx, rz = len(hx_rref), len(hz_rref)
            k = n - rx - rz
            w_max = max(r.bit_count() for r in hx + hz)
            dx_stab_min = f2_min_nonzero_weight(hx_rref)
            dx = css_exact_distance_small_ker(hz, hx, n)
            dz = css_exact_distance_small_ker(hx, hz, n)
            d = min(dx, dz)
            require((rx, rz, k, dx, dz, d, w_max, dx_stab_min) == (12, 12, 1, 5, 5, 5, 4, 2), f"{rid}: surface params mismatch")
            require(d > w_max and d > 2 * dx_stab_min, f"{rid}: CSS surface refutation failed")

        else:
            raise VerificationError(f"unknown refutation cluster id: {rid}")

    require(len(refuted_ids) == len(set(refuted_ids)) == 23, f"expected 23 distinct refuted Popper IDs, got {len(set(refuted_ids))}")
    return {
        "proved_survivor_groups": len(proved),
        "refutation_clusters_verified": len(refuted),
        "distinct_refuted_popper_ids": len(refuted_ids),
    }


# ---------------------------------------------------------------------------
# Lean static purity, VerifyAxioms parity, axioms_manifest, & optional build
# ---------------------------------------------------------------------------

def strip_lean_comments(src):
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and not in_str and src[i:i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if not in_str and src[i:i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth > 0:
            if src[i] == "\n":
                out.append("\n")
            i += 1
            continue
        ch = src[i]
        if ch == '"' and (i == 0 or src[i - 1] != "\\"):
            in_str = not in_str
        out.append(ch)
        i += 1
    require(depth == 0, "unterminated Lean block comment")
    return "".join(out)


def extract_public_theorems(lean_path):
    stripped = strip_lean_comments(lean_path.read_text(encoding="utf-8"))
    for tok in FORBIDDEN_LEAN_TOKENS:
        if "." in tok:
            found = tok in stripped
        else:
            found = re.search(rf"\b{re.escape(tok)}\b", stripped) is not None
        require(not found, f"{lean_path.name}: forbidden token {tok!r} found outside comments")
    thms = re.findall(r"(?m)^theorem\s+([A-Za-z0-9_']+)\b", stripped)
    require(len(thms) == len(set(thms)), f"{lean_path.name}: duplicate public theorem name")
    return thms


def parse_axioms_output(text, expected_full_names):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    seen = {}
    for ln in lines:
        m_none = re.match(r"^(?:info: [^:]+:\d+:\d+:\s*)?'([^']+)' does not depend on any axioms$", ln)
        m_some = re.match(r"^(?:info: [^:]+:\d+:\d+:\s*)?'([^']+)' depends on axioms: \[([^\]]*)\]$", ln)
        require(m_none is not None or m_some is not None, f"unrecognized axiom output line: {ln!r}")
        if m_none is not None:
            name = m_none.group(1)
            axs = set()
        else:
            name = m_some.group(1)
            axs = {tok.strip() for tok in m_some.group(2).split(",") if tok.strip()}
        bad = axs - ALLOWED_AXIOMS
        require(not bad, f"{name}: forbidden axioms {sorted(bad)}")
        require(name not in seen, f"duplicate axiom report for {name}")
        seen[name] = sorted(axs)
    require(set(seen) == set(expected_full_names), (
        f"axioms manifest mismatch: missing={sorted(set(expected_full_names) - set(seen))} "
        f"extra={sorted(set(seen) - set(expected_full_names))}"
    ))
    return seen


def verify_lean_static(study_root, skip_manifest=False):
    lean_dir = study_root / "lean"
    kissing_path = lean_dir / "KissingD17To23.lean"
    popper_path = lean_dir / "PopperSurvivors.lean"
    verify_path = lean_dir / "VerifyAxioms.lean"
    manifest_path = lean_dir / "axioms_manifest.txt"

    kissing_thms = extract_public_theorems(kissing_path)
    popper_thms = extract_public_theorems(popper_path)
    _ = extract_public_theorems(verify_path)

    expected_full = (
        [f"PopperLeanKissing.KissingD17To23.{t}" for t in kissing_thms]
        + [f"PopperLeanKissing.PopperSurvivors.{t}" for t in popper_thms]
    )
    verify_stripped = strip_lean_comments(verify_path.read_text(encoding="utf-8"))
    printed = re.findall(r"(?m)^#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", verify_stripped)
    require(printed == expected_full, (
        f"VerifyAxioms.lean #print axioms mismatch: "
        f"missing={sorted(set(expected_full) - set(printed))} "
        f"extra={sorted(set(printed) - set(expected_full))}"
    ))

    manifest_summary = {"skipped": True}
    if not skip_manifest:
        require(manifest_path.is_file(), f"missing {manifest_path}")
        seen = parse_axioms_output(manifest_path.read_text(encoding="utf-8"), expected_full)
        empty_count = sum(1 for v in seen.values() if not v)
        propext_count = sum(1 for v in seen.values() if v == ["propext"])
        manifest_summary = {
            "skipped": False,
            "theorems_audited": len(seen),
            "zero_axiom_theorems": empty_count,
            "propext_only_theorems": propext_count,
        }

    return kissing_thms, popper_thms, expected_full, manifest_summary


def verify_local_checksums(study_root):
    sums_path = study_root / "SHA256SUMS"
    require(sums_path.is_file(), f"missing {sums_path}")
    listed = {}
    order = []
    for ln in sums_path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        parts = ln.split("  ", 1)
        require(len(parts) == 2 and re.match(r"^[0-9a-f]{64}$", parts[0]) is not None, f"bad SHA256SUMS line: {ln!r}")
        digest, rel = parts
        order.append(rel)
        listed[rel] = digest
    require(order == sorted(order), "local SHA256SUMS is not sorted")

    actual_files = []
    for p in sorted(study_root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(study_root).as_posix()
        if rel == "SHA256SUMS" or ".lake/" in rel or "__pycache__" in rel or rel.endswith(".pyc"):
            continue
        actual_files.append(rel)
    require(sorted(listed) == sorted(actual_files), (
        f"local SHA256SUMS file set mismatch: "
        f"missing={sorted(set(actual_files) - set(listed))} "
        f"extra={sorted(set(listed) - set(actual_files))}"
    ))
    for rel in actual_files:
        got = hashlib.sha256((study_root / rel).read_bytes()).hexdigest()
        require(got == listed[rel], f"SHA-256 mismatch for {rel}")
    return len(actual_files)


def run_isolated_lean_build(study_root, expected_full):
    lean_dir = study_root / "lean"
    lake_bin = shutil.which("lake")
    require(lake_bin is not None, "lake not found in PATH")
    leanchecker_bin = shutil.which("leanchecker")
    if leanchecker_bin is None:
        for candidate in (
            Path.home() / ".local" / "bin" / "leanchecker",
            Path.home() / ".elan" / "bin" / "leanchecker",
        ):
            if candidate.is_file():
                leanchecker_bin = str(candidate)
                break
    require(leanchecker_bin is not None, "leanchecker not found")

    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    with tempfile.TemporaryDirectory(prefix="popper_kissing_lean_") as tmp:
        work = Path(tmp) / "lean"
        shutil.copytree(lean_dir, work)
        for mod in ("KissingD17To23", "PopperSurvivors", "VerifyAxioms"):
            proc = subprocess.run(
                [lake_bin, "build", mod],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            require(proc.returncode == 0, f"lake build {mod} failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
            require("warning:" not in proc.stdout and "warning:" not in proc.stderr, f"warnings in lake build {mod}")
            chk = subprocess.run(
                [lake_bin, "env", leanchecker_bin, "--fresh", mod],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            require(chk.returncode == 0, f"leanchecker --fresh {mod} failed (rc={chk.returncode}): {chk.stderr}")
            require(chk.stdout.strip() == "" and chk.stderr.strip() == "", f"unexpected leanchecker output on {mod}")

        ax_proc = subprocess.run(
            [lake_bin, "env", "lean", "VerifyAxioms.lean"],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        require(ax_proc.returncode == 0, f"lean VerifyAxioms.lean failed: {ax_proc.stderr}")
        parse_axioms_output(ax_proc.stdout, expected_full)
        manifest_path = lean_dir / "axioms_manifest.txt"
        if manifest_path.is_file():
            require(
                ax_proc.stdout == manifest_path.read_text(encoding="utf-8"),
                "live VerifyAxioms.lean output differs from axioms_manifest.txt",
            )
    return {"lake_build_rc": 0, "leanchecker_fresh_rc": 0, "modules_checked": 3}


def verify_all(study_root, skip_manifest=False, skip_checksums=False, do_build=False):
    kissing_thms, popper_thms, expected_full, manifest_summary = verify_lean_static(
        study_root, skip_manifest=skip_manifest
    )
    kissing_summary = verify_kissing_atlas(study_root)
    popper_summary = verify_popper_witnesses(study_root, kissing_thms, popper_thms)
    checksum_count = None if skip_checksums else verify_local_checksums(study_root)
    build_summary = run_isolated_lean_build(study_root, expected_full) if do_build else None
    return {
        "verdict": "PASS",
        "lean_theorems": {
            "KissingD17To23": len(kissing_thms),
            "PopperSurvivors": len(popper_thms),
            "total": len(kissing_thms) + len(popper_thms),
        },
        "axioms_manifest": manifest_summary,
        "kissing_atlas": kissing_summary,
        "popper_escalation": popper_summary,
        "local_sha256_files": checksum_count,
        "isolated_lean_build": build_summary,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description="Verify d=17..23 kissing atlas and Popper Lean study.")
    parser.add_argument("--study-root", type=Path, default=STUDY_ROOT, help="Path to study root directory.")
    parser.add_argument("--skip-manifest", action="store_true", help="Skip axioms_manifest.txt check.")
    parser.add_argument("--skip-checksums", action="store_true", help="Skip local SHA256SUMS check.")
    parser.add_argument("--build", action="store_true", help="Run isolated lake build and leanchecker --fresh.")
    args = parser.parse_args(argv)
    try:
        report = verify_all(
            args.study_root.resolve(),
            skip_manifest=args.skip_manifest,
            skip_checksums=args.skip_checksums,
            do_build=args.build,
        )
    except VerificationError as exc:
        err = {"verdict": "FAIL", "error": str(exc)}
        print(json.dumps(err, indent=2, sort_keys=True))
        return 1
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
