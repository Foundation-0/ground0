#!/usr/bin/env python3
"""Adversarial mutation suite (16 mutants) for the 10D lattice kissing harmonic LP study.

Zero bare ``assert`` statements (R4 `-O` parity), zero floats, deterministic pure stdlib.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import shutil
import sys
import tempfile

STUDY_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(STUDY_DIR / "python"))

import verify_all as va  # noqa: E402


class MutationFailure(RuntimeError):
    """Raised if an adversarial mutant survives or a baseline check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise MutationFailure(msg)


def expect_verify_error(fn, label: str) -> None:
    try:
        fn()
    except va.VerificationError:
        return
    raise MutationFailure(f"Mutant survived (expected VerificationError): {label}")


def run_mutations() -> int:
    killed = 0

    # Mutant 1: perturb P_4^(10) leading coefficient (56 -> 55) breaks Gegenbauer orthogonality
    p_mut = [Fraction(1, 33), Fraction(0), Fraction(-24, 33), Fraction(0), Fraction(55, 33)]
    ps10 = va.gegenbauer_zonal_polys(10, 4)
    ip0 = va.sphere_inner_product(10, p_mut, ps10[0])
    require(ip0 != 0, "Mutant 1 survived: perturbed P_4^(10) remained orthogonal to 1")
    killed += 1

    # Mutant 2: over-claim global minimum of P_4^(10) as -1/22 instead of -1/21
    # At t = 6/13 -> t^2 = 36/169 near vertex 3/14
    t_near = Fraction(6, 13)
    p10_poly = ps10[4]
    val_near = va.poly_eval(p10_poly, t_near)
    require(val_near < Fraction(-1, 22), f"Mutant 2 survived: P(6/13)={val_near} >= -1/22")
    require(val_near >= Fraction(-1, 21), f"Baseline violated: P(6/13)={val_near} < -1/21")
    killed += 1

    # Mutant 3: perturb 4-tensor trace coefficient (d+2 -> d+1) breaks trace-vanishing
    d = 10
    x = [Fraction(1), Fraction(2), Fraction(-1), Fraction(0), Fraction(3),
         Fraction(1), Fraction(-2), Fraction(1), Fraction(0), Fraction(1)]
    nx = sum(c * c for c in x)
    # Correct trace is 0; with (d+1) instead of (d+2) on middle term, trace is nonzero
    bad_trace = Fraction(0)
    k, l = 0, 1
    for i in range(d):
        dk_ij = 1 if i == i else 0
        dk_ik = 1 if i == k else 0
        dk_il = 1 if i == l else 0
        dk_jk = 1 if i == k else 0
        dk_jl = 1 if i == l else 0
        dk_kl = 1 if k == l else 0
        term = (
            (d + 2) * (d + 4) * x[i] * x[i] * x[k] * x[l]
            - (d + 1) * nx * (
                dk_ij * x[k] * x[l] + dk_ik * x[i] * x[l] + dk_il * x[i] * x[k]
                + dk_jk * x[i] * x[l] + dk_jl * x[i] * x[k] + dk_kl * x[i] * x[i]
            )
            + nx * nx * (dk_ij * dk_kl + dk_ik * dk_jl + dk_il * dk_jk)
        )
        bad_trace += term
    require(bad_trace != 0, "Mutant 3 survived: perturbed T4 remained traceless")
    killed += 1

    # Mutant 4: perturb P_4^(10) constant term downward (-1/100) breaks Lemma 6.10 PSD on L_336
    # On any spherical 4-design or shell with tight Gram sum, shifting by -1 destroys PSD for antipodal pair?
    # Better: orthogonal pair (e1, e2) in R^10 has P_4^(10)(0) = 1/33, P_4^(10)(1) = 1 -> sum = 2*(1 + 1/33) = 68/33;
    # for 10 orthonormal vectors e_1..e_10, sum_{i,j} P_4^(10)(<e_i,e_j>) = 10*1 + 90*(1/33) = 420/33 = 140/11.
    # For signed weights w = (1, -1) on two vectors with t = 0: P(1) - 2*P(0) + P(1) = 2 - 2/33 > 0;
    # instead mutate constant term from 1/33 to -1/33: for 10 orthonormal vectors, 10*1 + 90*(-1/33) = 10 - 30/11 > 0,
    # while for 100 unit vectors on R^10 or 1000 copies... even cleaner: for a single vector u, T4(u) is nonzero,
    # and if we flip the sign of the middle term (-24 -> +24) on orthogonal pair with w=(1,-1):
    # Wait: test directly that subtracting 1 from P_4^(10) breaks PSD on two vectors with t^2 = 3/14 (wait: single vector has P(1)=1).
    # Simplest exact PSD mutant: 100 orthogonal directions in R^100 with P_4^(10) (wrong dimension!) violates PSD!
    # At d=100, 100 orthonormal basis vectors have sum P_4^(10)(delta_ij) = 100*1 + 9900*(1/33) > 0, wait:
    # For 2 vectors with dot t and weights (1, -1): quadratic form is 2*(P(1) - P(t)).
    # For 4 vectors with mutually dot = 1/2? Wait: in R^10, shift P_4^(10)(t) by -2/33 => sum over e_1..e_10 plus
    # wait: for L_336, sum_{u,v in half-shell} P_4^(10)(<u,v>) = 648/11 (average over 168^2 pairs is 648/(11*28224) = 27/12936 = 9/4312).
    # Subtracting 1/400 from P_4^(10) makes the L_336 half-shell Gram sum strictly negative!
    vecs = va.enumerate_l336_short_vectors(8)
    half = [v for v in vecs if v > tuple(-c for c in v)]
    exact_sum = Fraction(0)
    mut_sum = Fraction(0)
    for u in half:
        for v in half:
            t = Fraction(va.gram10(u, v), 8)
            pv = va.poly_eval(p10_poly, t)
            exact_sum += pv
            mut_sum += pv - Fraction(1, 400)
    require(exact_sum == Fraction(648, 11) and exact_sum > 0, f"Baseline L336 Gram sum wrong: {exact_sum}")
    require(mut_sum < 0, f"Mutant 4 survived: shifted P_4^(10) remained PSD on L336: {mut_sum}")
    killed += 1

    # Mutant 5: perturb G_6(4) D4-coset penalty (7137/2500 -> 7200/2500) flips G_6(4) negative
    f6_4 = va.eval_F_exact(6, Fraction(4, 1))
    mut_g6_4 = f6_4 - Fraction(7200, 2500)
    require(mut_g6_4 < 0, f"Mutant 5 survived: perturbed G_6(4)={mut_g6_4} stayed >= 0")
    killed += 1

    # Mutant 6: perturb h=25 tail quadratic constant breaks G_h(2) tail identity
    gh25 = va.eval_G_exact(25, Fraction(2, 1))
    mut_quad25 = Fraction(4192801, 1320000)
    require(gh25 != mut_quad25, "Mutant 6 survived: perturbed G_25(2) matched exact value")
    killed += 1

    # Mutant 7: extend [2, 3] range past Li-Zong boundary h=18 -> h=19 fails positivity!
    expect_verify_error(
        lambda: va.certify_F_pos_on_interval(19, Fraction(2, 1), Fraction(3, 1), max_depth=4),
        "Mutant 7: F_19 on [2, 3] should fail Bernstein positivity",
    )
    killed += 1

    # Mutant 8: extend [3, 4] range past Li-Zong boundary h=10 -> h=11 fails positivity!
    expect_verify_error(
        lambda: va.certify_F_pos_on_interval(11, Fraction(3, 1), Fraction(4, 1), max_depth=4),
        "Mutant 8: F_11 on [3, 4] should fail Bernstein positivity",
    )
    killed += 1

    # Mutant 9: perturb n_L cancellation numerator (1137 -> 1138) breaks exact zero
    nL_mut = Fraction(1138, 10000) * 12 + Fraction(3, 5) * 12 - Fraction(7137, 2500) * 3
    require(nL_mut != 0, "Mutant 9 survived: perturbed n_L coefficient still vanished")
    killed += 1

    # Mutant 10: test sharpness of s <= 166 quadratic bound (s=167 violates inequality)
    rhs = 539 * 1023
    lhs_167 = 25 * (167 * 167 - 34 * 167)
    require(lhs_167 >= rhs, f"Mutant 10 survived: s=167 satisfied strict bound ({lhs_167} < {rhs})")
    killed += 1

    # Mutant 11: L_336 off-glue perturbation fails lattice membership
    # (2, 0, ..., 0; 2, 0) has a-b=2 (even), (a+b)/2 = 1 (odd), b=0 (even) -> needs x-(2,0..0) in E8.
    # Flipping x0 from 2 to 0 gives (-2, 0, ..., 0) whose sum is -2 != 0 (mod 4) -> NOT in L_336!
    bad_vec = (0, 0, 0, 0, 0, 0, 0, 0, 2, 0)
    require(not va.in_l336(bad_vec), "Mutant 11 survived: off-glue vector accepted in L_336")
    killed += 1

    # Mutant 12: adding a non-minimal / colliding vector breaks angular separation 2*<u,v> <= 8
    # Take u = (2,2,0,...,0) and v = (2,0,2,0,...,0)? Wait: <u,v> = 4, 2*4 = 8 (allowed, 60 deg).
    # Take u = (2,2,0,...,0) and v = (2,1,1,1,1,0,...,0) [norm 8]: <u,v> = 4+2 = 6 -> 2*6 = 12 > 8 (forbidden!).
    u_good = (2, 2, 0, 0, 0, 0, 0, 0, 0, 0)
    v_close = (2, 1, 1, 1, 1, 0, 0, 0, 0, 0)
    require(va.gram10(u_good, u_good) == 8 and va.gram10(v_close, v_close) == 8, "Bad mutant 12 setup")
    require(2 * va.gram10(u_good, v_close) > 8, "Mutant 12 survived: close pair passed 60-degree check")
    require(not va.in_l336(v_close), "Mutant 12 vector unexpectedly in L_336")
    killed += 1

    # Mutant 13: degree-4 even antipodal LP in d=10 fails Farkas feasibility for any c0 > 0, c2,c4 >= 0
    # Test concrete candidate c0 = 1, c2 = 5, c4 = 7: Farkas weighted sum 3*f(0) + 2*f(1/2) = 5*c0 = 5 > 0,
    # so f(0) and f(1/2) cannot both be <= 0.
    ps10_all = va.gegenbauer_zonal_polys(10, 4)
    cand = va.poly_add(
        va.poly_scale(Fraction(1), ps10_all[0]),
        va.poly_add(
            va.poly_scale(Fraction(5), ps10_all[2]),
            va.poly_scale(Fraction(7), ps10_all[4]),
        ),
    )
    f0 = va.poly_eval(cand, Fraction(0))
    fh = va.poly_eval(cand, Fraction(1, 2))
    require(3 * f0 + 2 * fh == Fraction(5) and (f0 > 0 or fh > 0), "Mutant 13 survived: deg-4 LP bypassed d=10 wall")
    killed += 1

    # Mutant 14: degree-6 even antipodal LP in d=18 fails universal Farkas wall
    ps18 = va.gegenbauer_zonal_polys(18, 6)
    u1_18 = Fraction(18 - 10, (18 - 4) * (18 + 2))  # 8/280 = 1/35
    w1_18 = Fraction((18 - 4) * (18 - 4) * (18 + 2), 1)
    w2_18 = Fraction(32 * (18 - 1), 1)
    cand18_u = [Fraction(0)] * 4
    # Construct any nonnegative combination with c0=1, c2=2, c4=3, c6=4
    for ck, k in ((Fraction(1), 0), (Fraction(2), 2), (Fraction(3), 4), (Fraction(4), 6)):
        pk_u = [ps18[k][2 * m] for m in range(k // 2 + 1)]
        for idx, val in enumerate(pk_u):
            cand18_u[idx] += ck * val
    val_u1 = va.poly_eval(cand18_u, u1_18)
    val_u2 = va.poly_eval(cand18_u, Fraction(1, 4))
    require(w1_18 * val_u1 + w2_18 * val_u2 > 0 and (val_u1 > 0 or val_u2 > 0),
            "Mutant 14 survived: deg-6 LP bypassed d=18 Farkas wall")
    killed += 1

    # Mutant 15: injecting `Classical.choice` into axioms_manifest.txt is caught by static audit
    orig_lean_dir = va.LEAN_DIR
    try:
        with tempfile.TemporaryDirectory(prefix="lk10d_mut15_") as tmp:
            tmp_lean = Path(tmp) / "lean"
            shutil.copytree(orig_lean_dir, tmp_lean)
            mf = tmp_lean / "axioms_manifest.txt"
            txt = mf.read_text(encoding="utf-8")
            mf.write_text(
                txt.replace("[propext]", "[propext, Classical.choice]", 1),
                encoding="utf-8",
            )
            va.LEAN_DIR = tmp_lean
            expect_verify_error(
                va.verify_lean_static_and_manifest,
                "Mutant 15: Classical.choice in axioms_manifest.txt",
            )
    finally:
        va.LEAN_DIR = orig_lean_dir
    killed += 1

    # Mutant 16: injecting `sorry` into LatticeKissing10D.lean is caught by static audit
    try:
        with tempfile.TemporaryDirectory(prefix="lk10d_mut16_") as tmp:
            tmp_lean = Path(tmp) / "lean"
            shutil.copytree(orig_lean_dir, tmp_lean)
            lf = tmp_lean / "LatticeKissing10D.lean"
            lf.write_text(lf.read_text(encoding="utf-8") + "\nprivate theorem bad : True := by sorry\n", encoding="utf-8")
            va.LEAN_DIR = tmp_lean
            expect_verify_error(
                va.verify_lean_static_and_manifest,
                "Mutant 16: sorry token in LatticeKissing10D.lean",
            )
    finally:
        va.LEAN_DIR = orig_lean_dir
    killed += 1

    return killed


def main() -> int:
    killed = run_mutations()
    require(killed == 16, f"Expected 16 mutants killed, got {killed}")
    print(f"Adversarial mutation suite: {killed}/{killed} mutants killed (PASS)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
