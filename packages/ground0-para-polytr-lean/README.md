<!-- SPDX-License-Identifier: Apache-2.0 -->
# Parameterized Optics, Finite-Horizon Polynomial Trees, and Sequential Compiler Functors (Pure-`Init` Lean `4.36.0`)

Parameterized learning optics, finite-horizon polynomial trees, and sequential weight-space compilation share the same underlying algebra: a forward map that leaves a protected subspace invariant, a backward pullback whose updates stay orthogonal to that subspace, and an exact rational inequality tracking how per-layer quantization error compounds across depth. Formalizing those three layers side by side in Pure-`Init` Lean `4.36.0` makes the categorical structure and its obstruction duals machine-checkable without relying on Mathlib or classical choice.

This package certifies `335/335` public theorems across three modules (`Ground0ParaOptic.lean` `146`, `Ground0PolyTr.lean` `104`, `Ground0PCWSCFunctor.lean` `85`), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **`Ground0ParaOptic.lean` (`146/146 []`):** Constructive difference-pair integers (`ZDiff`), exact rationals (`QPair`, `den > 0`), division-free orthogonal projection (`intNullProj`, `matNullProj` with `vDot (intNullProj g v) g = 0`), concrete coend `Optic`, bicategorical `ParaLens` with 2-cell reparametrization and monoidal interchange, exact-step gradient-descent contraction (`gd_quadratic_strict_descent`), multi-agent selection relations with Nash laxator (`S_M ⊠`, Prisoner's Dilemma unique pure Nash, Coordination Game dual Nash, and Matching Pennies pure-Nash non-existence), and the `pcwscLayerLens` benign-invariance bridge with a non-degenerate `2x3` witness (mathematical definitions formalized clean-room from Capucci, Gavranović, Hedges, and Rischel, `arXiv:2105.06332`).
- **`Ground0PolyTr.lean` (`104/104 []`):** Finite polynomial functors (`FinPoly`) and dependent lenses (`PolyHom`), finite-horizon polynomial trees (`FinPolyTree k`) with transport (`FinPolyTrHom.cast`) and axiom-free pointwise equivalence (`FinPolyTrHom.ExtEquiv`), full depth-`k+1` coproduct universal property (`coprodElim_inl`, `coprodElim_inr`, `coprodElim_uniq` — Spivak, `arXiv:2602.17917v1`, Proposition 6.12), constructive non-existence of trace-preserving finite products (`rem720_traceProd_not_universal`, `rem720_cone_conflict_y2Branch`, `rem720_no_trace_preserving_product_exists` — Remark 7.20 / 3.15), all-depth finite-truncation monoidal closure `UTreeHom (r ⊗ p) q ≃ UTreeHom r [p, q]` (Theorem 8.21 tower for all `k : Nat`), and traced dynamical coalitions (`OrgTr`) closed under sequential, parallel, and delayed feedback composition with 1-state `PolyHom` recovery (Proposition 10.6).
- **`Ground0PCWSCFunctor.lean` (`85/85 []`):** Exact non-negative rationals (`QNonNeg`), $L$-layer sequential compiler chains (`CompiledLayer`, `chain_benign_invariant_all_layers`, `chainOrgStep_preserves_inv`), functorial telescopic drift propagation (`telescopic_eq_closedDrift`, `functorial_drift_append`, `functorial_chain_drift_sound`, geometric and contractive additive bounds, and a concrete 4-layer witness `217/240 <= 1`), and the constructive **Obstruction Duality Theorem** via fraction-free integer Gaussian elimination (`exists_nonzero_nullvec_of_rows_lt_cols`): whenever `N_cal < K`, every calibration matrix admits a nonzero nullspace perturbation invisible on calibration yet exceeding any target evaluation squared-norm threshold (`overfit_obstruction_duality_underdetermined`), whereas an exact integer left-inverse certificate forces zero hidden drift (`overfit_obstruction_duality_fullrank`).

## Scope Boundaries

- `UTree k` establishes the Theorem 8.21 monoidal-closure adjunction and left naturality at every finite depth `k : Nat`, without formalizing truncation projections `UTree (k + 1) -> UTree k`, their inverse limit, or right-variable naturality.
- `DriftMetric` and `LayerContract` in `Ground0PCWSCFunctor.lean` are hypothesis structures over a Lawvere hemimetric (`dist_zero`, `dist_tri`) with uniform-in-`x` per-layer error bounds, rather than concrete instantiations on an unbounded linear operator `(W0, delta)`.
- `pcwsc_fwd_benign_invariant` and its multi-layer companion quantify over all `g`, so `g = 0` is included as a trivial degenerate case alongside the concrete `2x3` non-degenerate witness (`g = [1, 1, 0]`); `org_feedback_preserves_inv` tracks `Inv ∘ fst` on state `S`, leaving the pre-step latched coordinate unconstrained; and `rem720_no_trace_preserving_product_exists` quantifies over depth-2 trees satisfying its explicit `π₁`-retention hypothesis `hpreserve` (inhabited by `traceProd`).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package ground0-para-polytr-lean --build
```
