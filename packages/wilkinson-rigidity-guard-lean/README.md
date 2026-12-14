# Adaptive Wilkinson-Tube Rigidity and Connelly Stress-Matrix Certificates

Floating-point rigidity predicates lose their sign right where bar-joint frameworks cross an algebraic singularity: $K_{3,3}$ frameworks resting on a planar conic, Stewart–Gough platforms entering a Merlet linear complex or Hunt $3$-$3$ octahedral singularity, and Connelly stress matrices whose reduced positive semi-definiteness separates prestress stability from a negative-energy flex. This six-module package proves the exact integer algebra behind an adaptive Wilkinson-tube guard: a Pure-`Init` multivariate polynomial reflection normaliser (`IntRing.lean`), integer/rational Wilkinson-tube sign certification and Bareiss/Sylvester $2\times 2$ and $3\times 3$ quadratic-form completions (`WilkinsonTubeGuard.lean`), recursive exact determinant multilinearity and nullvector vanishing (`ExactDet.lean`), the Bolker–Roth $K_{3,3}$ conic pure condition with off-conic adjugate rigidity (`K33ConicPureCondition.lean`), Stewart–Gough Plücker-line singularity vanishing and off-singularity rigidity (`StewartGoughPlucker.lean`), and Connelly equilibrium affine-kernel and congruence-reduction stability certificates (`ConnellyStressMatrix.lean`).

## Pure-`Init` Lean `4.36.0` Verification (`6` proof modules)

All `107/107` public theorems (`14` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `noncomputable`, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`17 []`, `90 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`7/7` modules, including `VerifyAxioms`):

- **`IntRing.lean` (`37` public theorems):** computable sparse multivariate integer polynomial reflection (`cmpNat_eq_iff`, `cmpMon_eq_iff`, `evalMon_insertVar`, `evalMon_mulMon`, `evalPoly_insertTerm`, `evalPoly_addPoly`, `evalPoly_negPoly`, `evalPoly_mulTerm`, `evalPoly_mulPoly`, `evalPoly_normExpr`, `evalExpr_eq_of_normExpr_eq`) plus `26` Pure-`Init` `Int`/`Nat` order helpers.
- **`WilkinsonTubeGuard.lean` (`31` public theorems):** `intSign_*`, `wilkinson_tube_sign_int`, `wilkinson_tube_sign_rat`, `positive_homotopy_det_sign`, `congruence_scaling_preserves_sign`, `rump_shifted_psd_sound`, `rayleigh_negative_witness_sound`, `bareiss_3x3_exact_identity`, $2\times 2$ and $3\times 3$ Bareiss/Sylvester PSD/SPD/indefiniteness certificates (`quad2_complete_square`, `sym2_*`, `hyperbolic_2x2_indefinite`, `quad3_complete_square`, `sym3_*`), finite-sum linear algebra, and `kernel_trivial_of_adjugate`.
- **`ExactDet.lean` (`11` public theorems):** alternating sign and column multilinearity/swap/duplication/elimination identities culminating in `det_eq_zero_of_col_nullvec`.
- **`K33ConicPureCondition.lean` (`11` public theorems):** `bolker_roth_conic_flex_identity`, `k33_on_any_conic_infinitesimal_flex`, `conic_det6_vanishes_on_any_{conic,parabola,circle,hyperbola}`, `bolker_roth_parabola_flex_nontrivial`, and off-conic rigidity via White–Whiteley factor and adjugate witness (`k33_off_conic_*`).
- **`StewartGoughPlucker.lean` (`7` public theorems):** Plücker cross-product and translation laws (`plucker_cross_diff_identity`, `plucker_moment_translate`), singularity vanishing (`merlet_linear_complex_det6_zero`, `hunt_33_octahedral_det6_zero`), and off-singularity rigidity (`sg_off_singularity_*`).
- **`ConnellyStressMatrix.lean` (`10` public theorems):** symmetry, constant and coordinate equilibrium kernels (`connelly_equilibrium_implies_affine_kernel_{2d,3d}`), `quadForm_congruence_reduction`, `connelly_omega_psd_of_reduced_psd`, and `connelly_negative_witness_inheritance`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/rigid-realizations#28`](https://github.com/Foundation-0/rigid-realizations/pull/28) at commit [`c13ea095983452688d0badd77f647a891fb21bac`](https://github.com/Foundation-0/rigid-realizations/commit/c13ea095983452688d0badd77f647a891fb21bac) (`Apache-2.0`).
- **Hosting adaptation:** To meet `ground0`'s strict computable Pure-`Init` policy (zero `noncomputable` declarations), `IntRing.lean` replaces the upstream `noncomputable section` (`List.rec`/`PExpr.rec`) with computable structural recursion using kernel-native `Nat.ble` and `intIsZero`, and downstream reflection calls discharge `normExpr lhs = normExpr rhs` via kernel-checked `by decide`. Every public theorem signature and namespace is preserved verbatim.
- **Scope boundary:** These theorems prove exact integer and cleared-denominator rational rigidity, singularity, and stress-matrix stability identities. Floating-point condition-number benchmarks and C/Python adaptive guard implementations reside in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
for m in IntRing WilkinsonTubeGuard ExactDet K33ConicPureCondition StewartGoughPlucker ConnellyStressMatrix VerifyAxioms; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$m"
done
```
