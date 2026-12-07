<!-- SPDX-License-Identifier: Apache-2.0 -->
# `Caelis` Continuum Inversion (`CaelisContinuumInversion`, Pure-`Init` Lean `4.36.0`)

Enumerating discrete 3-body Cayley–Menger simplices across $N$ points appears to require $O(N^3)$ operations — and $O(N^p)$ for $p$-simplices — only when written in the vertex-index basis $\{1, \dots, N\}^p$. Pushing the empirical spherical measure $\mu = \sum_{j=1}^N w_j \delta_{u_j}$ forward to its $d \times d$ continuum covariance operator $S = \sum_{j=1}^N w_j u_j u_j^\top$ collapses every global $p$-simplex volume and every per-node $(m+1)$-simplex marginal into elementary symmetric polynomials $e_p(S)$ and Faddeev–LeVerrier adjugate quadratic forms $u^\top B_m(S)\,u$ in $O(N d^2 + d^3)$ time, while clearing denominators in the bordered precision matrix shows that the Thomson–Schur Dirichlet-to-Neumann leverage score is the normalized generating function of the entire Cayley–Menger hierarchy.

This package certifies `206/206` public theorems in `CaelisContinuumInversion.lean` (`0` private theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Axiom-Free Integer Ring & Recursive Horner Polynomial Engine (`ZDiff`, `PExpr`, `HPoly`):** Structural recursive Horner polynomial normalization over `Int` (`@[reducible] def HPoly : Nat → Type`) proved sound with literal `[]` axioms, eliminating `propext`, `Quot.sound`, and `Classical.choice` across multivariate matrix identities.
- **Continuum Faddeev–LeVerrier Cayley–Menger Factorization ($\forall d, N$):** Exact identity of `covOp N w U` moments (`matTrace_covOp`, `dot_covOp_eq_weighted_gram`, `dot_covOpSq_eq_double_sum`, `matTrace_covOpSq_eq_frob_gram`, `matTrace_covOpCube_eq_triple_prod`), universal per-pair, per-node, and global 3-body simplex reductions (`pair_cayleyMenger_continuum_eq`, `node_cayleyMenger_faddeev_eq`, `global_cayleyMenger_newton_girard_eq`), PSD non-negativity, $O(d)$ / scaled-$O(d)$ zero-drift invariance, and $2 \times 2$ / $3 \times 3$ Cayley–Hamilton, Newton–Girard (`newtonE3_3x3_eq_six_det3`), and dimensional-collapse theorems (`gramDet3_dim2_zero`, `newtonE3_2x2_eq_zero`).
- **2-Plane Schur Conditioning & Thomson–Schur Resolvent Generating Polynomial:** Arbitrary-dimension perpendicular residual projection `planeResidPerp d u v w` proving $\|r_\perp\|^2 = \det G_2(u, v)\cdot\det G_3(u, v, w)$ (`gramDet3_plane_schur_conditioning`), and exact $3 \times 3$ resolvent adjugate identities `(I_3 + λ S) G_λ(S) = det_3(I_3 + λ S) I_3` (`thomson_schur_resolvent_generating_fn_3x3`, `resolvent_quad_eq_simplex_generating_fn`).
- **$O(d)$ Chirality Obstruction, Linear-$N$ Cross-Covariance Jacobian & Vacuum Gate:** Proof that all pairwise dots and unsigned Gram determinants are blind to improper reflections (`gramDet3_reflection_blind`), whereas the $O(N d^2)$ Cross-Covariance Jacobian `chiralJac N U F` is $S_N$-swap-invariant (`chiralJac_swap_invariant`), $SO(3)$-invariant via exact `det_3(A B) = det_3(A) det_3(B)` (`det3_mul_exact`, `chiralDet3_so3_invariant`), sign-reversing under improper reflections (`chiralDet3_improper_reflection_neg`, constructive witness `+36` vs. `-36`), degenerates under pure Krylov features when $S = I_3$ (`isotropic_pure_krylov_chiral_vanishes`), and zeroes zero-hit retrieval triads under radial pre-norm gating (`vacuum_triad_gated_zero_left`).
- **Quotient-Collapse Null-Variance Distortion (`E4a`) & 4-Node Critical-Pair Diamonds (`E1`):** Exact cleared-denominator expectations and $N$-independent variances over all $4^4 = 256$ cluster-argmax maps (`mean = 1/4`, `Var = 3/64`, `81/256` zero-accuracy maps, `67/256` false alarms $\ge 1/2$) and over $S_4$ (`24` permutations, `Var = 1/16`, `9/24` derangements, `7/24` false alarms $\ge 1/2$), plus constructive proof that unchorded 2-hop contractions fire `192` false violations on $\mathbb{Z}_4$ while chorded 4-node diamonds satisfy `chordedDiamondViolationCount m = 0 ↔ isAssoc4Bool m = true` across all order-4 magmas (`chorded_diamond_zero_iff_assoc`).

## Scope Boundaries

- Lean certifies all exact algebraic identities, universal arbitrary-$d$/$N$ moment and Schur reductions, $3 \times 3$ resolvent/chirality theorems, finite $K = 4$ quotient-null moments, and order-4 magma critical-pair soundness (`206/206 []`).
- Floating-point CPU scaling benchmarks ($N = 16 \dots 2048$, `2,505,262x` speedup at $N = 2048, d = 8$, `6.66e-16` max `float64` diff), SymPy + exact-$\mathbb{Q}$ higher-$p$ checks (`664/664`), and multi-seed $SO(4)$ chiral neural OOD ablations (`0.4625 -> 1.0000`) live outside the kernel in [`Foundation-0/continuum#43`](https://github.com/Foundation-0/continuum/pull/43) (building on [`Foundation-0/continuum#42`](https://github.com/Foundation-0/continuum/pull/42)).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package caelis-continuum-inversion-v1-lean --build
```
