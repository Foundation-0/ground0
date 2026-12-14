# `FERN` Cayley $SO(d)$ Recurrence, Woodbury–Tikhonov Ridge, RMSNorm Tangent Pre-Inversion, and Cayley–Menger Gram

Four exact geometric operators recur across stabilised latent recurrences, unpaired cross-model alignment, post-norm tangent editing, and deconfounded curvature measurement: zero-homogeneous anchored `FERN` recurrences with Cayley $SO(d)$ transitions, rank-1 intercept folding coupled to a bounded Woodbury–Tikhonov ridge filter (contrasted with an unbounded pseudoinverse cliff at $\lambda = 0$), the denominator-free RMSNorm tangent projector $P_u(v) = \|u\|^2 v - \langle u, v \rangle u$, and the arbitrary-dimension Cayley–Menger Gram determinant $G(u, v) = \|u\|^2 \|v\|^2 - \langle u, v \rangle^2$. Built over an explicit constructive ordered-field interface (`FieldQ`), every theorem in this five-module package carries zero kernel axioms (`[]`).

## Pure-`Init` Lean `4.36.0` Verification (`5` Proof Modules)

All `107/107` public theorems (`35` upstream `VerifyAxioms` headline theorems, `2` domain helpers, and `70` constructive ordered-field theorems in `FieldQ`; `2` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with **zero axioms across every theorem** (`107 []`, `0 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`6/6` modules including `VerifyAxioms`):

- **`FieldQ.lean` (`70` public theorems, `70 []`):** Constructive characteristic-0 ordered-field laws, finite-sum linearity, dot-product bilinearity, norm-squared scaling, and matrix-vector algebra (`add_zero`, `mul_inv_cancel`, `sq_nonneg`, `finSum_add`, `dot_symm`, `matVec_add`, and companions).
- **`FernCayley.lean` (`12` public theorems, `2` private, `12 []`):** `rmsNormalize_scale_invariant`, `fern_zero_homogeneous_anchor_invariant`, `dual_bank_half_measure_conservation`, `dual_bank_unscaled_strictly_inflates`, `finSum_kronDelta_right`, `orth_preserves_dot`, `orth_preserves_normSq`, `orth_iterated_normSq`, `skew_quadratic_form_zero`, `cayley_normSq_preservation`, `cayley_dot_preservation`, and `cayley_one_plus_skew_injective`.
- **`RidgeWoodbury.lean` (`10` public theorems, `10 []`):** `rank1_intercept_fold_identity`, `woodbury_tikhonov_denom_pos`, `woodbury_tikhonov_eigenvalue_lower_bound`, `sq_add_sub_four_mul`, `woodbury_tikhonov_sq_ceiling`, `woodbury_tikhonov_filter_sq_bound`, `woodbury_tikhonov_exact_peak`, `woodbury_tikhonov_strictly_damps_pinv`, `pinv_unbounded_above_any_bound`, and `woodbury_scalar_resolvent_identity`.
- **`RmsNormTangent.lean` (`8` public theorems, `8 []`):** `rmsnorm_tangent_annihilates_radial`, `rmsnorm_tangent_annihilates_radial_smul`, `rmsnorm_tangent_preserves_orthogonal`, `rmsnorm_tangent_output_orthogonal`, `rmsnorm_tangent_idempotent`, `rmsnorm_tangent_symmetric`, `rmsnorm_tangent_preinversion_exact`, and `rmsnorm_tangent_normSq_eq_gram`.
- **`CayleyMengerGram.lean` (`7` public theorems, `7 []`):** `lagrange_identity`, `cayley_menger_gram_nonneg`, `cayley_menger_gram_zero_of_collinear`, `cayley_menger_gram_zero_imp_collinear`, `cayley_menger_collinear_iff`, `cayley_menger_pos_of_noncollinear`, and `heron_algebraic_eq_four_gram`.

## Scope and Provenance

- **Upstream provenance:** [`Moissanite-Labs/transverse-interp#17`](https://github.com/Moissanite-Labs/transverse-interp/pull/17) at commit [`46ddeff5d0a608883f4572749499cda492356387`](https://github.com/Moissanite-Labs/transverse-interp/commit/46ddeff5d0a608883f4572749499cda492356387) (`MIT` license).
- **Hosting adaptation:** Upstream submodules under `PortalBraid/` are flattened to top-level modules (`FieldQ`, `FernCayley`, `RidgeWoodbury`, `RmsNormTangent`, `CayleyMengerGram`) with `import PortalBraid.<Mod>` rewritten to `import <Mod>` and `VerifyAxioms.lean` auditing all `107/107` public declarations 1-to-1; every namespace (`PortalBraid`), definition, theorem signature, and proof body is preserved verbatim.
- **Scope boundary:** These theorems prove exact ordered-field identities over arbitrary finite dimension $d$. Empirical LLM evaluations, training runs, and activation benchmarks live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
for m in FieldQ FernCayley RidgeWoodbury RmsNormTangent CayleyMengerGram VerifyAxioms; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$m"
done
```
