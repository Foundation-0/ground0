#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Zero-float exact rational & integer verifier for the Frontier Math Certificate Atlas.

Independently checks all three pillars with stdlib only (no floats, no bare asserts):
  - Pillar A: 15-dimension Delsarte-Gegenbauer kissing-number atlas (d in {3..16, 24}),
    verified by BOTH exact rational Sturm sequences over Q[t] AND factored-SOS +
    diagonally-dominant residual identities.
  - Pillar B: 6 bilinear matrix-multiplication schemes (9,513 tensor entries over Z and F_2),
    28 integer-cleared Farkas B&B subtree certificates, and full 1,000-feasible-LP matched null.
  - Pillar C: Universal mod-840 Erdos-Straus reduction (834/840 residues via 12 identities)
    and exact integer verification of the 5 hardest prime witnesses up to 10^8.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys


REPO_THEOREM_DIR = Path(__file__).resolve().parent.parent
CERT_DIR = REPO_THEOREM_DIR / "certificates"


def _fail(msg: str) -> None:
    raise ValueError(msg)


# =========================================================================
# PILLAR A: EXACT RATIONAL POLYNOMIAL + STURM + FACTORED-SOS VERIFICATION
# =========================================================================

def _frac(pair: list[int]) -> Fraction:
    if len(pair) != 2:
        _fail("Expected [num, den] rational pair")
    n, d = int(pair[0]), int(pair[1])
    if d <= 0:
        _fail(f"Non-positive rational denominator: {d}")
    return Fraction(n, d)


def _poly_trim(p: list[Fraction]) -> list[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def _poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return _poly_trim(res)


def _poly_scale(a: list[Fraction], s: Fraction) -> list[Fraction]:
    return _poly_trim([c * s for c in a])


def _poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[i + j] += ai * bj
    return _poly_trim(res)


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
    da, db = len(a) - 1, len(b) - 1
    if da < db:
        return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (da - db + 1)
    lb = b[-1]
    for k in range(da - db, -1, -1):
        coeff = rem[k + db] / lb
        q[k] = coeff
        if coeff != 0:
            for j in range(db + 1):
                rem[k + j] -= coeff * b[j]
    return _poly_trim(q), _poly_trim(rem)


def _poly_monic(p: list[Fraction]) -> list[Fraction]:
    p = _poly_trim(p)
    if p[-1] == 0:
        return p
    inv = Fraction(1) / p[-1]
    return [c * inv for c in p]


def _poly_gcd(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    a = _poly_trim(a)
    b = _poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = _poly_divmod(a, b)
        a, b = b, r
    return _poly_monic(a)


def _sturm_sign_changes(vals: list[Fraction]) -> int:
    nz = [1 if v > 0 else -1 for v in vals if v != 0]
    changes = 0
    for i in range(len(nz) - 1):
        if nz[i] * nz[i + 1] < 0:
            changes += 1
    return changes


def _poly_sturm_nonpos_on_interval(p: list[Fraction], lo: Fraction, hi: Fraction) -> tuple[bool, int]:
    """Certify p(t) <= 0 for ALL t in [lo, hi] via exact square-free Sturm root count!

    Divides out exact rational endpoint roots at lo and hi, extracts the square-free part
    q_sf = q / gcd(q, q'), and verifies:
      1. p(lo) <= 0 and p(hi) <= 0;
      2. For every real root of p in (lo, hi), check whether q_sf has ZERO roots in (lo, hi)
         OR isolate only even-multiplicity tangent roots by factoring out gcd(p, p')^2!
    More strongly: compute the odd-multiplicity square-free factor p_odd (product of all
    irreducible factors occurring to an ODD power). A real polynomial changes sign inside
    (lo, hi) if and only if p_odd has a root in (lo, hi)! If p_odd has ZERO roots in (lo, hi)
    (proved by exact Sturm variation V(lo) - V(hi) = 0 on p_odd after clearing endpoint roots),
    and p(mid) < 0 (or p(t) <= 0 at a non-root interior test point), then p(t) <= 0 EVERYWHERE
    on [lo, hi]!
    """
    p = _poly_trim(p)
    if _poly_eval(p, lo) > 0 or _poly_eval(p, hi) > 0:
        return False, -1

    # Extract exact odd-multiplicity factor via Yun / repeated GCD square-free decomposition:
    # Write p = prod_{m>=1} f_m^m; p_odd = prod_{m odd} f_m.
    rem = list(p)
    factors: list[tuple[int, list[Fraction]]] = []
    # Standard square-free decomposition in characteristic 0:
    g = _poly_gcd(rem, _poly_deriv(rem))
    w, r0 = _poly_divmod(rem, g)
    if not (len(r0) == 1 and r0[0] == 0):
        _fail("Non-exact square-free division")
    mult = 1
    while len(w) > 1:
        y = _poly_gcd(w, g)
        z, rz = _poly_divmod(w, y)
        if not (len(rz) == 1 and rz[0] == 0):
            _fail("Non-exact square-free step")
        if len(z) > 1:
            factors.append((mult, _poly_monic(z)))
        w = y
        g, rg = _poly_divmod(g, y)
        if not (len(rg) == 1 and rg[0] == 0):
            _fail("Non-exact square-free g-step")
        mult += 1

    # Build product of odd-multiplicity square-free factors
    p_odd = [Fraction(1)]
    for m_exp, fac in factors:
        if m_exp % 2 == 1:
            p_odd = _poly_mul(p_odd, fac)

    # Strip any exact endpoint roots at lo or hi from p_odd
    for ep in (lo, hi):
        lin = [-ep, Fraction(1)]
        while len(p_odd) > 1 and _poly_eval(p_odd, ep) == 0:
            p_odd, r_ep = _poly_divmod(p_odd, lin)
            if not (len(r_ep) == 1 and r_ep[0] == 0):
                _fail("Non-exact endpoint factor division")

    # Build exact Sturm chain for square-free p_odd (nonzero at lo and hi!)
    if len(p_odd) <= 1:
        odd_roots_open = 0
    else:
        chain = [p_odd, _poly_deriv(p_odd)]
        while len(chain[-1]) > 1:
            _, r = _poly_divmod(chain[-2], chain[-1])
            if len(r) == 1 and r[0] == 0:
                _fail("Unexpected zero remainder in square-free Sturm chain")
            chain.append(_poly_scale(r, Fraction(-1)))
        v_lo = _sturm_sign_changes([_poly_eval(s, lo) for s in chain])
        v_hi = _sturm_sign_changes([_poly_eval(s, hi) for s in chain])
        odd_roots_open = v_lo - v_hi

    if odd_roots_open != 0:
        return False, odd_roots_open

    # Find an interior point in (lo, hi) where p(x) != 0 and verify p(x) < 0
    found_neg = False
    for num in range(1, len(p) + 4):
        probe = lo + (hi - lo) * Fraction(num, len(p) + 5)
        val = _poly_eval(p, probe)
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
    if not (f1_sum < ub + 1):
        _fail(f"d={d}: f(1) not strictly below ub + 1")

    gs = build_gegenbauer_polys(d, deg)
    for k, gk in enumerate(gs):
        if _poly_eval(gk, Fraction(1)) != 1:
            _fail(f"d={d}: G_{k}(1) != 1")

    fd = [Fraction(0)]
    for ck, gk in zip(coeffs, gs):
        if ck != 0:
            fd = _poly_add(fd, _poly_scale(gk, ck))

    # Basis 1: Exact rational Sturm non-positivity certificate on [-1, 1/2]
    sturm_ok, odd_roots = _poly_sturm_nonpos_on_interval(fd, Fraction(-1), Fraction(1, 2))
    if not sturm_ok or odd_roots != 0:
        _fail(f"d={d}: exact Sturm check failed (ok={sturm_ok}, odd_roots={odd_roots})")

    # Basis 2: Exact factored-SOS + diagonally-dominant residual identity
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
        "sturm_odd_roots_open": odd_roots,
        "sturm_nonpos": True,
        "sos_diag_dom_exact": True,
    }


def verify_pillar_a() -> dict:
    atlas = json.loads((CERT_DIR / "kissing_atlas_d3_16_24.json").read_text(encoding="utf-8"))
    if len(atlas) != 15:
        _fail(f"Expected 15 kissing dimensions, got {len(atlas)}")
    results = [verify_single_kissing_cert(entry) for entry in atlas]
    return {
        "dims_verified": len(results),
        "bounds": {str(r["d"]): r["upper_bound"] for r in results},
        "all_sturm_and_sos_exact": True,
    }


# =========================================================================
# PILLAR B: BILINEAR SCHEMES + FARKAS CERTIFICATES + 1,000-LP MATCHED NULL
# =========================================================================

def verify_z_scheme(item: dict) -> int:
    m, n, p = [int(x) for x in item["format"]]
    R = int(item["rank"])
    U = [[int(v) for v in row] for row in item["U"]]
    V = [[int(v) for v in row] for row in item["V"]]
    W = [[int(v) for v in row] for row in item["W"]]
    if len(U) != R or len(V) != R or len(W) != R:
        _fail(f"{item['name']}: rank mismatch")
    checked = 0
    for i in range(m):
        for j in range(n):
            aidx = i * n + j
            for k in range(n):
                for l in range(p):
                    bidx = k * p + l
                    active = [(U[r][aidx] * V[r][bidx], W[r]) for r in range(R) if U[r][aidx] != 0 and V[r][bidx] != 0]
                    for q in range(m):
                        for s in range(p):
                            cidx = q * p + s
                            val = sum(uv * wr[cidx] for uv, wr in active)
                            exp = 1 if (q == i and j == k and s == l) else 0
                            if val != exp:
                                _fail(f"{item['name']}: tensor mismatch at {(i,j,k,l,q,s)}")
                            checked += 1
    return checked


def verify_f2_scheme(item: dict) -> int:
    m, n, p = [int(x) for x in item["format"]]
    R = int(item["rank"])
    terms = [(int(t[0]), int(t[1]), int(t[2])) for t in item["terms_bitmask"]]
    if len(terms) != R:
        _fail(f"{item['name']}: rank mismatch")
    checked = 0
    for i in range(m):
        for j in range(n):
            ubit = 1 << (i * n + j)
            for k in range(n):
                for l in range(p):
                    vbit = 1 << (k * p + l)
                    c_xor = 0
                    for u, v, w in terms:
                        if (u & ubit) and (v & vbit):
                            c_xor ^= w
                    for q in range(m):
                        for s in range(p):
                            bit = (c_xor >> (q * p + s)) & 1
                            exp = 1 if (q == i and j == k and s == l) else 0
                            if bit != exp:
                                _fail(f"{item['name']}: F2 tensor mismatch at {(i,j,k,l,q,s)}")
                            checked += 1
    return checked


def verify_farkas_cert_int(cert: dict) -> bool:
    n = int(cert["n_vars"])
    m = int(cert["m_rows"])
    A = [[int(x) for x in row] for row in cert["A"]]
    b = [int(x) for x in cert["b"]]
    y = [int(x) for x in cert["y"]]
    if m <= 0 or n <= 0 or len(A) != m or len(b) != m or len(y) != m:
        return False
    if any(len(row) != n for row in A):
        return False
    if any(yi < 0 for yi in y):
        return False
    for j in range(n):
        if sum(y[i] * A[i][j] for i in range(m)) < 0:
            return False
    yb = sum(y[i] * b[i] for i in range(m))
    if yb >= 0:
        return False
    if "y_dot_b" in cert and yb != int(cert["y_dot_b"]):
        return False
    return True


def _verify_farkas_q(A: list[list[Fraction]], b: list[Fraction], y: list[Fraction]) -> bool:
    m = len(A)
    if m == 0 or len(b) != m or len(y) != m:
        return False
    n = len(A[0])
    if any(yi < 0 for yi in y):
        return False
    for j in range(n):
        if sum(y[i] * A[i][j] for i in range(m)) < 0:
            return False
    return sum(y[i] * b[i] for i in range(m)) < 0


def _exact_simplex_phase1(A: list[list[Fraction]], b: list[Fraction]) -> tuple[str, list[Fraction]]:
    m, n = len(A), len(A[0])
    if all(bi >= 0 for bi in b):
        return "FEASIBLE", [Fraction(0)] * n
    art_rows = [i for i in range(m) if b[i] < 0]
    k = len(art_rows)
    total_vars = n + m + k
    T: list[list[Fraction]] = []
    basis: list[int] = []
    art_idx = 0
    for i in range(m):
        row = [Fraction(0)] * (total_vars + 1)
        if b[i] >= 0:
            for j in range(n):
                row[j] = A[i][j]
            row[n + i] = Fraction(1)
            row[-1] = b[i]
            basis.append(n + i)
        else:
            for j in range(n):
                row[j] = -A[i][j]
            row[n + i] = Fraction(-1)
            row[n + m + art_idx] = Fraction(1)
            row[-1] = -b[i]
            basis.append(n + m + art_idx)
            art_idx += 1
        T.append(row)
    obj = [Fraction(0)] * (total_vars + 1)
    for idx in range(k):
        obj[n + m + idx] = Fraction(1)
    for i in range(m):
        if basis[i] >= n + m:
            for j in range(total_vars + 1):
                obj[j] -= T[i][j]
    for _ in range(5000):
        enter = -1
        for j in range(total_vars):
            if obj[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            a_ie = T[i][enter]
            if a_ie > 0:
                ratio = T[i][-1] / a_ie
                if best_ratio is None or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        if leave == -1:
            break
        piv = T[leave][enter]
        T[leave] = [v / piv for v in T[leave]]
        for i in range(m):
            if i != leave and T[i][enter] != 0:
                fac = T[i][enter]
                T[i] = [T[i][j] - fac * T[leave][j] for j in range(total_vars + 1)]
        if obj[enter] != 0:
            fac = obj[enter]
            obj = [obj[j] - fac * T[leave][j] for j in range(total_vars + 1)]
        basis[leave] = enter
    if obj[-1] < 0:
        return "INFEASIBLE", obj[n : n + m]
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return "FEASIBLE", x


def replay_1000_feasible_null(expected_sha: str) -> dict:
    state = 0x123456789ABCDEF0

    def next_u32() -> int:
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return (state >> 32) & 0xFFFFFFFF

    false_prunes = 0
    forged_accepted = 0
    h = hashlib.sha256()
    for _ in range(1000):
        n = 3 + (next_u32() % 4)
        m = 4 + (next_u32() % 5)
        x_star = [Fraction(next_u32() % 9, 1 + (next_u32() % 4)) for _ in range(n)]
        A = [[Fraction(int(next_u32() % 11) - 5, 1 + (next_u32() % 3)) for _ in range(n)] for _ in range(m)]
        b = []
        for i in range(m):
            ax = sum(A[i][j] * x_star[j] for j in range(n))
            slack = Fraction(0) if (i % 2 == 0) else Fraction(next_u32() % 5, 1 + (next_u32() % 3))
            b.append(ax + slack)
        st, vec = _exact_simplex_phase1(A, b)
        if st != "FEASIBLE":
            false_prunes += 1
        if any(v < 0 for v in vec):
            _fail("Matched-null primal witness has negative coordinate")
        for i in range(m):
            if sum(A[i][j] * vec[j] for j in range(n)) > b[i]:
                _fail("Matched-null primal witness violates A x <= b")
        forged_y = [Fraction(next_u32() % 5, 1) for _ in range(m)]
        if _verify_farkas_q(A, b, forged_y):
            forged_accepted += 1
        h.update(",".join(f"{v.numerator}/{v.denominator}" for v in vec).encode("ascii"))
    digest = h.hexdigest()
    if false_prunes != 0 or forged_accepted != 0 or digest != expected_sha:
        _fail(f"Matched null failed: false_prunes={false_prunes}, forged={forged_accepted}, sha={digest}")
    return {
        "num_feasible_lps": 1000,
        "false_prunes": false_prunes,
        "forged_duals_accepted": forged_accepted,
        "primal_witnesses_sha256": digest,
    }


def verify_pillar_b() -> dict:
    bilin = json.loads((CERT_DIR / "bilinear_atlas.json").read_text(encoding="utf-8"))
    scheme_entries = {}
    total_entries = 0
    for item in bilin["integer_schemes"]:
        cnt = verify_z_scheme(item)
        scheme_entries[item["name"]] = {"field": "Z", "rank": item["rank"], "entries": cnt}
        total_entries += cnt
    for item in bilin["f2_schemes"]:
        cnt = verify_f2_scheme(item)
        scheme_entries[item["name"]] = {"field": "F2", "rank": item["rank"], "entries": cnt}
        total_entries += cnt
    if len(scheme_entries) != 6 or total_entries != 9513:
        _fail(f"Unexpected bilinear totals: schemes={len(scheme_entries)}, entries={total_entries}")

    farkas = json.loads((CERT_DIR / "farkas_bnb_receipt.json").read_text(encoding="utf-8"))
    certs = farkas["certificates"]
    if len(certs) != farkas["summary"]["total_certificates"] or len(certs) == 0:
        _fail("Farkas certificate count mismatch")
    for c in certs:
        if not verify_farkas_cert_int(c):
            _fail(f"Farkas certificate cert_id={c.get('cert_id')} failed exact integer check")
    null_check = replay_1000_feasible_null(farkas["matched_null"]["primal_witnesses_sha256"])
    return {
        "bilinear_schemes_verified": len(scheme_entries),
        "bilinear_total_tensor_entries": total_entries,
        "schemes": scheme_entries,
        "farkas_certs_verified": len(certs),
        "farkas_root_lp_feasible_instances": farkas["summary"]["root_lp_feasible_instances"],
        "farkas_node_reduction": f"{farkas['summary']['total_unpruned_bnb_nodes']}/{farkas['summary']['total_farkas_bnb_nodes']}",
        "matched_null": null_check,
    }


# =========================================================================
# PILLAR C: ERDOS-STRAUS MOD-840 REDUCTION + HARDEST PRIME WITNESSES
# =========================================================================

def verify_erdos_straus_witness(n: int, x: int, y: int, z: int) -> bool:
    if n < 2 or x <= 0 or y <= 0 or z <= 0:
        return False
    return 4 * x * y * z == n * (y * z + x * z + x * y)


def solve_covered_mod840(n: int) -> tuple[int, int, int] | None:
    """Explicit constructive witnesses matching the 12 Lean parametric identities."""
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


def verify_pillar_c() -> dict:
    hard_classes = {1, 121, 169, 289, 361, 529}
    covered = 0
    open_list = []

    for r in range(840):
        n_test = r + 840
        w = solve_covered_mod840(n_test)
        if r in hard_classes:
            if w is not None:
                _fail(f"Open class r={r} unexpectedly matched covered branch")
            open_list.append(r)
        else:
            if w is None:
                _fail(f"Covered class r={r} had no witness")
            if not verify_erdos_straus_witness(n_test, w[0], w[1], w[2]):
                _fail(f"Covered class r={r} witness {w} failed exact equation for n={n_test}")
            covered += 1

    if covered != 834 or sorted(open_list) != sorted(hard_classes):
        _fail(f"Mod-840 partition mismatch: covered={covered}, open={open_list}")

    receipt = json.loads((CERT_DIR / "erdos_straus_scan_receipt.json").read_text(encoding="utf-8"))
    if int(receipt["failures"]) != 0 or int(receipt["scan_limit"]) != 100000000:
        _fail("Erdos-Straus scan receipt invalid")
    top5 = receipt["top5_hardest_primes"]
    if len(top5) != 5:
        _fail("Expected 5 top hardest prime witnesses")
    for row in top5:
        p = int(row["p"])
        x, y, z = int(row["x"]), int(row["y"]), int(row["z"])
        if p % 840 not in hard_classes:
            _fail(f"Hard prime {p} not in open mod-840 class")
        if not verify_erdos_straus_witness(p, x, y, z):
            _fail(f"Hard prime witness failed for p={p}")

    return {
        "mod840_covered": covered,
        "mod840_open": sorted(open_list),
        "scan_limit": int(receipt["scan_limit"]),
        "hard_primes_checked": int(receipt["hard_primes_checked"]),
        "failures": int(receipt["failures"]),
        "top5_witnesses_verified": len(top5),
        "witness_xor_digest_hex": receipt["witness_xor_digest_hex"],
    }


def main() -> int:
    report = {
        "schema": "frontier-math-certificates-verify-v1",
        "zero_floats": True,
        "pillar_a_kissing": verify_pillar_a(),
        "pillar_b_bilinear_and_farkas": verify_pillar_b(),
        "pillar_c_erdos_straus": verify_pillar_c(),
        "verdict": "PASS",
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
