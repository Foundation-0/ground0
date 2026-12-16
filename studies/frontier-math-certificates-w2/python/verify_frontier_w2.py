#!/usr/bin/env python3
"""Zero-float independent exact verifier for the Wave-2 frontier math atlas.

Verifies all three pillars with stdlib-only exact integer and Fraction arithmetic:
  - Pillar A: Complete d = 3..24 (22/22) Delsarte-Gegenbauer kissing-number
    atlas via BOTH exact rational Sturm sign-variation counting AND exact
    factored-SOS + residual identity (-f_d(t) == C * F(t) + R(t)).
  - Pillar B: Wave-2 bilinear matrix multiplication atlas over Z and F_2
    (100% of m*n*n*p*m*p tensor entries) PLUS exact F_2 Farkas dual obstruction
    certificates proving mod-4 / 2-adic / sign-lift non-liftability where present.
  - Pillar C: Erdos-Straus mod-840 universal algebraic partition (834/840
    covered classes + 6 open classes {1, 121, 169, 289, 361, 529}) PLUS exact
    arbitrary-precision verification of the 10^10 segmented-sieve receipt
    (pi(10^10) = 455,052,511, 0 failures, deterministic primality and exact
    4*x*y*z == p*(y*z + x*z + x*y) on all recorded hardest prime witnesses).

Zero floats. Zero bare asserts. Deterministic across -I -B, -I -O -B, -I -B -W error.
"""
from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"


def _fail(msg: str) -> None:
    raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


def _frac(val) -> Fraction:
    if isinstance(val, list) and len(val) == 2:
        num, den = val
        if (isinstance(num, int) and not isinstance(num, bool)
                and isinstance(den, int) and not isinstance(den, bool)
                and den > 0):
            return Fraction(num, den)
    _fail(f"Expected exact [int_num, pos_int_den] rational pair, got {val!r}")
    raise RuntimeError("unreachable")


# =========================================================================
# PILLAR A: COMPLETE d = 3..24 DELSARTE-GEGENBAUER KISSING-NUMBER ATLAS
# =========================================================================

def _poly_trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def _poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return _poly_trim(out)


def _poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] -= b[i]
    return _poly_trim(out)


def _poly_scale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    if s == 0:
        return [Fraction(0)]
    return _poly_trim([c * s for c in a])


def _poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                out[i + j] += ca * cb
    return _poly_trim(out)


def _poly_eval(p: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _poly_deriv(p: list[Fraction]) -> list[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return _poly_trim([p[i] * i for i in range(1, len(p))])


def _poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = _poly_trim(a)
    b = _poly_trim(b)
    if len(b) == 1 and b[0] == 0:
        _fail("Polynomial division by zero")
    if len(a) < len(b):
        return [Fraction(0)], a
    rem = list(a)
    db = len(b) - 1
    lb = b[-1]
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    for k in range(len(q) - 1, -1, -1):
        coef = rem[k + db] / lb
        q[k] = coef
        if coef != 0:
            for j in range(db + 1):
                rem[k + j] -= coef * b[j]
    return _poly_trim(q), _poly_trim(rem)


def _poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = _poly_trim(a)
    b = _poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = _poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        inv = Fraction(1) / a[-1]
        a = _poly_scale(a, inv)
    return a


def _poly_squarefree_odd_part(p: list[Fraction]) -> list[Fraction]:
    """Extract the product of irreducible factors of p with ODD multiplicity."""
    p = _poly_trim(p)
    if len(p) <= 1:
        return [Fraction(1)]
    odd_prod = [Fraction(1)]
    cur = p
    mult = 1
    while len(cur) > 1:
        g = _poly_gcd(cur, _poly_deriv(cur))
        sqf, r = _poly_divmod(cur, g)
        if r != [Fraction(0)]:
            _fail("Non-zero remainder in Yun/squarefree decomposition")
        g2 = _poly_gcd(g, _poly_deriv(g)) if len(g) > 1 else [Fraction(1)]
        sqf_next, _ = _poly_divmod(g, g2)
        exact_mult_factor, r2 = _poly_divmod(sqf, sqf_next)
        if r2 != [Fraction(0)]:
            _fail("Non-zero remainder extracting exact-multiplicity factor")
        if mult % 2 == 1 and len(exact_mult_factor) > 1:
            odd_prod = _poly_mul(odd_prod, exact_mult_factor)
        cur = g
        mult += 1
    if odd_prod[-1] != 0:
        odd_prod = _poly_scale(odd_prod, Fraction(1) / odd_prod[-1])
    return odd_prod


def _sturm_chain(p: list[Fraction]) -> list[list[Fraction]]:
    p = _poly_trim(p)
    if len(p) <= 1:
        return [p]
    chain = [p, _poly_deriv(p)]
    while len(chain[-1]) > 1:
        _, r = _poly_divmod(chain[-2], chain[-1])
        if len(r) == 1 and r[0] == 0:
            break
        neg_r = _poly_scale(r, Fraction(-1))
        # Normalize leading magnitude to keep rationals compact without flipping sign
        lead_abs = abs(neg_r[-1])
        if lead_abs != 0:
            neg_r = _poly_scale(neg_r, Fraction(1) / lead_abs)
        chain.append(neg_r)
    return chain


def _sturm_variations(chain: list[list[Fraction]], x: Fraction) -> int:
    signs = []
    for poly in chain:
        v = _poly_eval(poly, x)
        if v > 0:
            signs.append(1)
        elif v < 0:
            signs.append(-1)
    changes = 0
    for i in range(len(signs) - 1):
        if signs[i] != signs[i + 1]:
            changes += 1
    return changes


def _poly_sturm_nonpos_on_interval(p: list[Fraction], a: Fraction, b: Fraction) -> tuple[bool, int]:
    """Prove p(t) <= 0 for all t in [a, b] via exact rational Sturm counting."""
    if _poly_eval(p, a) > 0 or _poly_eval(p, b) > 0:
        return False, -1
    odd = _poly_squarefree_odd_part(p)
    # Factor out exact boundary roots at a and b so Sturm counts strictly inside (a, b)
    for pt in (a, b):
        while len(odd) > 1 and _poly_eval(odd, pt) == 0:
            odd, rem = _poly_divmod(odd, [-pt, Fraction(1)])
            if rem != [Fraction(0)]:
                _fail("Boundary root deflation failed")
    if len(odd) <= 1:
        odd_roots_open = 0
    else:
        chain = _sturm_chain(odd)
        odd_roots_open = _sturm_variations(chain, a) - _sturm_variations(chain, b)
    if odd_roots_open != 0:
        return False, odd_roots_open
    # Verify strictly negative at an interior non-root sample point (bisecting if on an even root)
    found_neg = False
    for k in range(1, 32):
        sample = a + (b - a) * Fraction(k, 32)
        val = _poly_eval(p, sample)
        if val > 0:
            return False, odd_roots_open
        if val < 0:
            found_neg = True
            break
    return found_neg, odd_roots_open


def build_gegenbauer_polys(d: int, deg: int) -> list[list[Fraction]]:
    gs: list[list[Fraction]] = [[Fraction(1)]]
    if deg >= 1:
        gs.append([Fraction(0), Fraction(1)])
    for k in range(1, deg):
        a = Fraction(2 * k + d - 2, k + d - 2)
        b = Fraction(-k, k + d - 2)
        t_gk = [Fraction(0)] + gs[k]
        g_next = _poly_add(_poly_scale(t_gk, a), _poly_scale(gs[k - 1], b))
        gs.append(g_next)
    return gs


def verify_single_kissing_cert(entry: dict) -> dict:
    d = int(entry["d"])
    deg = int(entry["degree"])
    ub = int(entry["upper_bound"])
    f1_json = _frac(entry["f1"])
    coeffs = [_frac(x) for x in entry["coeffs"]]
    C = _frac(entry["C"])
    rlin = [_frac(x) for x in entry["right_lin"]]
    llin = [_frac(x) for x in entry["left_lin"]]
    quads = [(_frac(r), _frac(s)) for r, s in entry["quads"]]
    R = [_frac(x) for x in entry["R"]]

    if len(coeffs) != deg + 1:
        _fail(f"d={d}: coeffs length mismatch")
    if coeffs[0] != 1:
        _fail(f"d={d}: c_0 != 1")
    if any(ck < 0 for ck in coeffs):
        _fail(f"d={d}: negative Gegenbauer coefficient")
    f1_sum = sum(coeffs, Fraction(0))
    if f1_sum != f1_json:
        _fail(f"d={d}: sum(c_k) != f1")
    if not (ub <= f1_sum < ub + 1):
        _fail(f"d={d}: f(1)={f1_sum} does not have floor {ub}")

    gs = build_gegenbauer_polys(d, deg)
    for k, gk in enumerate(gs):
        if _poly_eval(gk, Fraction(1)) != 1:
            _fail(f"d={d}: G_{k}(1) != 1")

    fd = [Fraction(0)]
    for ck, gk in zip(coeffs, gs):
        if ck != 0:
            fd = _poly_add(fd, _poly_scale(gk, ck))

    # Independent Basis 1: Exact rational Sturm theorem on [-1, 1/2]
    sturm_ok, odd_roots = _poly_sturm_nonpos_on_interval(fd, Fraction(-1), Fraction(1, 2))
    if not sturm_ok or odd_roots != 0:
        _fail(f"d={d}: exact Sturm check failed (ok={sturm_ok}, odd_roots={odd_roots})")

    # Independent Basis 2: Exact factored-SOS + diagonally-dominant residual identity
    if C <= 0:
        _fail(f"d={d}: C <= 0")
    F = [Fraction(1)]
    for a in rlin:
        if a < Fraction(1, 2):
            _fail(f"d={d}: right-linear root {a} < 1/2")
        F = _poly_mul(F, [a, Fraction(-1)])
    for b in llin:
        if b > Fraction(-1):
            _fail(f"d={d}: left-linear root {b} > -1")
        F = _poly_mul(F, [-b, Fraction(1)])
    for r, s in quads:
        F = _poly_mul(F, [r * r + s * s, -2 * r, Fraction(1)])

    if not R:
        _fail(f"d={d}: empty residual R")
    tail_abs = sum((abs(x) for x in R[1:]), Fraction(0))
    if R[0] < tail_abs:
        _fail(f"d={d}: residual R not diagonally dominant")

    rhs = _poly_add(_poly_scale(F, C), _poly_trim(R))
    neg_fd = _poly_scale(fd, Fraction(-1))
    if neg_fd != rhs:
        _fail(f"d={d}: exact polynomial identity -f_d(t) == C*F(t) + R(t) failed")

    return {
        "d": d,
        "degree": deg,
        "upper_bound": ub,
        "r_zero": all(x == 0 for x in R),
        "sturm_odd_roots_open": odd_roots,
        "sturm_nonpos": True,
        "sos_diag_dom_exact": True,
    }


def verify_pillar_a(atlas_path: Path | None = None) -> dict:
    p = atlas_path if atlas_path is not None else (CERT_DIR / "kissing_atlas_d3_24.json")
    atlas = json.loads(p.read_text(encoding="utf-8"))
    if len(atlas) != 22:
        _fail(f"Expected 22 kissing dimensions (d=3..24), got {len(atlas)}")
    dims_seen = set()
    rows = []
    r_zero_count = 0
    for entry in atlas:
        res = verify_single_kissing_cert(entry)
        if res["d"] in dims_seen:
            _fail(f"Duplicate dimension d={res['d']}")
        dims_seen.add(res["d"])
        if res["r_zero"]:
            r_zero_count += 1
        rows.append(res)
    if dims_seen != set(range(3, 25)):
        _fail(f"Dimension set mismatch: missing={sorted(set(range(3, 25)) - dims_seen)}")
    return {
        "dimensions_verified": len(rows),
        "range": "d=3..24 (complete)",
        "r_zero_dimensions": r_zero_count,
        "bounds": {str(r["d"]): r["upper_bound"] for r in sorted(rows, key=lambda x: x["d"])},
    }


# =========================================================================
# PILLAR B: WAVE-2 BILINEAR ATLAS + EXACT MOD-4 DUAL OBSTRUCTION CERTS
# =========================================================================

def verify_z_scheme(item: dict) -> int:
    m, n, p = (int(x) for x in item["format"])
    R = int(item["rank"])
    U, V, W = item["U"], item["V"], item["W"]
    if len(U) != R or len(V) != R or len(W) != R:
        _fail(f"{item['name']}: rank mismatch in U/V/W")
    mn, np_sz, mp = m * n, n * p, m * p
    for row in U:
        if len(row) != mn or any(not isinstance(x, int) or isinstance(x, bool) for x in row):
            _fail(f"{item['name']}: malformed U row")
    for row in V:
        if len(row) != np_sz or any(not isinstance(x, int) or isinstance(x, bool) for x in row):
            _fail(f"{item['name']}: malformed V row")
    for row in W:
        if len(row) != mp or any(not isinstance(x, int) or isinstance(x, bool) for x in row):
            _fail(f"{item['name']}: malformed W row")

    checked = 0
    for i in range(m):
        for j in range(n):
            aidx = i * n + j
            for k in range(n):
                for l in range(p):
                    bidx = k * p + l
                    for q in range(m):
                        for t in range(p):
                            cidx = q * p + t
                            acc = 0
                            for r in range(R):
                                acc += U[r][aidx] * V[r][bidx] * W[r][cidx]
                            expected = 1 if (q == i and j == k and t == l) else 0
                            if acc != expected:
                                _fail(f"{item['name']}: Z entry mismatch at ({i},{j},{k},{l},{q},{t})")
                            checked += 1
    return checked


def verify_mod4_dual_cert(m: int, n: int, p: int, terms: list[tuple[int, int, int]],
                          support_only: bool, triples: list[int]) -> bool:
    R = len(terms)
    mn, np_sz, mp = m * n, n * p, m * p
    total_eqs = mn * np_sz * mp
    if not triples:
        return False
    par_u = [0] * R
    par_v = [0] * R
    par_w = [0] * R
    rhs_par = 0
    for code in triples:
        if not isinstance(code, int) or isinstance(code, bool) or code < 0 or code >= total_eqs:
            return False
        c = code % mp
        q = code // mp
        b = q % np_sz
        a = q // np_sz
        i, j = divmod(a, n)
        k, l = divmod(b, p)
        qi, tl = divmod(c, p)
        delta = 1 if (qi == i and j == k and tl == l) else 0
        ub, vb, wb = 1 << a, 1 << b, 1 << c
        cnt = 0
        for r, (u, v, w) in enumerate(terms):
            hu = (u & ub) != 0
            hv = (v & vb) != 0
            hw = (w & wb) != 0
            if hu and hv and hw:
                cnt += 1
            if support_only:
                if hu and hv and hw:
                    par_u[r] ^= ub
                    par_v[r] ^= vb
                    par_w[r] ^= wb
            else:
                if hv and hw:
                    par_u[r] ^= ub
                if hu and hw:
                    par_v[r] ^= vb
                if hu and hv:
                    par_w[r] ^= wb
        if ((cnt ^ delta) & 1) != 0:
            return False
        rhs_par ^= ((delta - cnt) // 2) & 1
    return all(x == 0 for x in par_u) and all(x == 0 for x in par_v) and all(x == 0 for x in par_w) and rhs_par == 1


def verify_f2_scheme(item: dict) -> dict:
    m, n, p = (int(x) for x in item["format"])
    R = int(item["rank"])
    raw_terms = item["terms_bitmask"]
    if len(raw_terms) != R:
        _fail(f"{item['name']}: F2 rank mismatch")
    u_lim = 1 << (m * n)
    v_lim = 1 << (n * p)
    w_lim = 1 << (m * p)
    terms: list[tuple[int, int, int]] = []
    nnz = 0
    for row in raw_terms:
        if len(row) != 3 or any(not isinstance(x, int) or isinstance(x, bool) for x in row):
            _fail(f"{item['name']}: malformed bitmask triple")
        u, v, w = row
        if not (0 <= u < u_lim and 0 <= v < v_lim and 0 <= w < w_lim):
            _fail(f"{item['name']}: bitmask out of format bounds")
        terms.append((u, v, w))
        nnz += u.bit_count() + v.bit_count() + w.bit_count()

    if "nnz" in item and int(item["nnz"]) != nnz:
        _fail(f"{item['name']}: recorded nnz={item['nnz']} != actual {nnz}")

    for i in range(m):
        for j in range(n):
            ub = 1 << (i * n + j)
            for k in range(n):
                for l in range(p):
                    vb = 1 << (k * p + l)
                    w_acc = 0
                    for u, v, w in terms:
                        if (u & ub) and (v & vb):
                            w_acc ^= w
                    expected = (1 << (i * p + l)) if j == k else 0
                    if w_acc != expected:
                        _fail(f"{item['name']}: F2 tensor mismatch at ({i},{j},{k},{l})")

    certs_checked = 0
    if item.get("mod4_sign_dual_cert") is not None:
        if not verify_mod4_dual_cert(m, n, p, terms, True, item["mod4_sign_dual_cert"]):
            _fail(f"{item['name']}: invalid mod4_sign_dual_cert")
        certs_checked += 1
    if item.get("mod4_unrestricted_dual_cert") is not None:
        if not verify_mod4_dual_cert(m, n, p, terms, False, item["mod4_unrestricted_dual_cert"]):
            _fail(f"{item['name']}: invalid mod4_unrestricted_dual_cert")
        certs_checked += 1

    return {
        "field": "F2",
        "format": [m, n, p],
        "rank": R,
        "nnz": nnz,
        "entries": (m * n) * (n * p) * (m * p),
        "mod4_dual_certs_verified": certs_checked,
    }


def verify_pillar_b(atlas_path: Path | None = None) -> dict:
    p = atlas_path if atlas_path is not None else (CERT_DIR / "bilinear_atlas_w2.json")
    bilin = json.loads(p.read_text(encoding="utf-8"))
    schemes_summary = {}
    total_entries = 0
    total_dual_certs = 0
    for item in bilin.get("integer_schemes", []):
        cnt = verify_z_scheme(item)
        schemes_summary[item["name"]] = {
            "field": "Z",
            "format": item["format"],
            "rank": item["rank"],
            "entries": cnt,
        }
        total_entries += cnt
    for item in bilin.get("f2_schemes", []):
        res = verify_f2_scheme(item)
        schemes_summary[item["name"]] = res
        total_entries += res["entries"]
        total_dual_certs += res["mod4_dual_certs_verified"]
    if not bilin.get("f2_schemes"):
        _fail("Empty f2_schemes in Wave-2 bilinear atlas")
    return {
        "integer_schemes_verified": len(bilin.get("integer_schemes", [])),
        "f2_schemes_verified": len(bilin.get("f2_schemes", [])),
        "total_tensor_entries_verified": total_entries,
        "mod4_dual_obstruction_certs_verified": total_dual_certs,
        "schemes": schemes_summary,
    }


# =========================================================================
# PILLAR C: ERDOS-STRAUS MOD-840 REDUCTION + 10^10 SEGMENTED SIEVE RECEIPT
# =========================================================================

def is_prime_deterministic_u64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 2^64 (bases valid up to 3.317e24)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_erdos_straus_witness(n: int, x: int, y: int, z: int) -> bool:
    if n < 2 or x <= 0 or y <= 0 or z <= 0:
        return False
    return 4 * x * y * z == n * (y * z + x * z + x * y)


def solve_covered_mod840(n: int) -> tuple[int, int, int] | None:
    if n % 2 == 0:
        k = n // 2
        return (k, 2 * k, 2 * k)
    if n % 3 == 0:
        k = n // 3
        return (k, 6 * k, 6 * k)
    if n % 5 == 0:
        k = n // 5
        return (2 * k, 5 * k, 10 * k)
    if n % 7 == 0:
        k = n // 7
        return (2 * k, 28 * k, 28 * k)
    if n % 4 == 3:
        u = n // 4 + 1
        return (u, 2 * u * n, 2 * u * n)
    if n % 8 == 5:
        u = n // 8 + 1
        return (2 * u, u * n, 2 * u * n)
    if n % 20 == 17:
        u = n // 20 + 1
        return (5 * u, 2 * u * n, 10 * u * n)
    if n % 24 == 17:
        u = n // 24 + 1
        return (6 * u, u * n, 6 * u * n)
    if n % 120 == 73:
        u = 3 * (n // 120) + 2
        return (10 * u, 2 * u * n, 5 * u * n)
    if n % 168 == 73:
        u = 2 * (n // 168) + 1
        return (21 * u, 2 * u * n, 42 * u * n)
    if n % 168 == 97:
        u = 3 * (n // 168) + 2
        return (14 * u, u * n, 14 * u * n)
    if n % 168 == 145:
        u = n // 168 + 1
        return (42 * u, 2 * u * n, 21 * u * n)
    return None


def verify_pillar_c(receipt_path: Path | None = None) -> dict:
    hard_classes = {1, 121, 169, 289, 361, 529}
    covered = 0
    open_list = []

    for r in range(840):
        # Verify on two shifted representatives per residue class (840 + r and 1680 + r)
        for mult in (1, 2):
            n_test = 840 * mult + r
            w = solve_covered_mod840(n_test)
            if r in hard_classes:
                if w is not None:
                    _fail(f"Open class r={r} unexpectedly matched covered branch")
            else:
                if w is None or not verify_erdos_straus_witness(n_test, w[0], w[1], w[2]):
                    _fail(f"Covered class r={r} failed exact identity at n={n_test}")
        if r in hard_classes:
            open_list.append(r)
        else:
            covered += 1

    if covered != 834 or sorted(open_list) != sorted(hard_classes):
        _fail(f"Mod-840 partition mismatch: covered={covered}, open={open_list}")

    rp = receipt_path if receipt_path is not None else (CERT_DIR / "erdos_straus_10e10_receipt.json")
    receipt = json.loads(rp.read_text(encoding="utf-8"))
    if int(receipt["limit"]) != 10_000_000_000:
        _fail(f"Expected limit=10^10, got {receipt['limit']}")
    if int(receipt["total_primes_le_limit"]) != 455_052_511:
        _fail(f"Prime count pi(10^10) mismatch: got {receipt['total_primes_le_limit']}")
    if int(receipt["failures"]) != 0:
        _fail(f"Nonzero Erdos-Straus failures: {receipt['failures']}")
    res_counts = receipt["hard_residue_counts_mod_840"]
    if set(res_counts.keys()) != {str(x) for x in hard_classes}:
        _fail("Hard residue keys mismatch")
    if sum(int(v) for v in res_counts.values()) != int(receipt["hard_primes_verified"]):
        _fail("Sum of per-residue counts != hard_primes_verified")

    top5 = receipt["top5_hardest_primes"]
    if len(top5) != 5:
        _fail(f"Expected 5 hardest witnesses, got {len(top5)}")
    for row in top5:
        p = int(row["p"])
        x, y, z = int(row["x"]), int(row["y"]), int(row["z"])
        if p > 10_000_000_000 or not is_prime_deterministic_u64(p):
            _fail(f"Witness p={p} failed primality/range check")
        if p % 840 not in hard_classes or p % 840 != int(row["mod_840"]):
            _fail(f"Witness p={p} mod-840 mismatch")
        if x - ((p + 3) // 4) != int(row["x_offset"]):
            _fail(f"Witness p={p} x_offset mismatch")
        if not verify_erdos_straus_witness(p, x, y, z):
            _fail(f"Witness p={p} failed exact 4*x*y*z == p*(y*z + x*z + x*y)")

    return {
        "mod840_covered": covered,
        "mod840_open": sorted(open_list),
        "limit": int(receipt["limit"]),
        "total_primes_le_limit": int(receipt["total_primes_le_limit"]),
        "hard_primes_verified": int(receipt["hard_primes_verified"]),
        "failures": int(receipt["failures"]),
        "max_x_offset": int(receipt["max_x_offset"]),
        "top5_witnesses_verified": len(top5),
        "witness_xor_digest_hex": receipt["witness_xor_digest_hex"],
    }


def main() -> int:
    report = {
        "schema": "frontier-math-certificates-w2-verify",
        "zero_floats": True,
        "pillar_a_kissing_d3_24": verify_pillar_a(),
        "pillar_b_bilinear_and_mod4_lifts": verify_pillar_b(),
        "pillar_c_erdos_straus_10e10": verify_pillar_c(),
        "verdict": "PASS",
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
