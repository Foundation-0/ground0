# Anisotropic $H$-Orthogonal Consolidation, `INT4` QRA Durability, Isospectral Lock, and Newton–Schulz Precision Guard

Continual consolidation, low-bit quantisation recovery, and iterative orthogonalisation share three sharp algebraic cliffs: Euclidean orthogonal gradient descent (`OGD`) coincides with $H$-orthogonal consolidation (`REM`) only on the isotropic boundary $\kappa = 1$ while leaking curvature-weighted retention loss whenever $\kappa > 1$; nullspace erasure bounds quantisation-recovery drift while right-orthogonal and Pion swap involutions lock the Gram spectrum isospectrally; and cubic/quintic Newton–Schulz polynomials separate monotone unit-interval contraction from repelling overshoot cliffs above $1$. Every theorem in this four-module package is proven over a constructive ordered field with **zero axioms (`[]`)**.

## Pure-`Init` Lean `4.36.0` Verification (`4` Proof Modules)

All `101/101` public theorems (`37` domain theorems across `HOrthogonal`, `QraNullspace`, and `NewtonSchulz` plus `64` constructive ordered-field and 2D/3D matrix-algebra theorems in `Algebra`; `0` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with **zero axioms across every theorem** (`101 []`, `0 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`5/5` modules including `VerifyAxioms`):

- **`Algebra.lean` (`64` public theorems, `64 []`):** Ordered-field arithmetic, `sq_nonneg`, `lagrange_identity_2d`, `cauchy_schwarz_2d`, `am_gm_identity_2`, `am_gm_2`, and 2D/3D vector and matrix associativity/transpose laws (`matMul3_vec`, `matMul3_assoc`, `matT3_mul`, `matMul3_one_right`, and companions).
- **`HOrthogonal.lean` (`12` public theorems, `12 []`):** `euc_orth_vanishes`, `euc_h_orth_leakage`, `rem_h_orth_vanishes`, `anisotropic_gain_matched`, `retLoss_euc_closed`, `retLoss_rem_closed`, `isotropic_kappa_one_coincidence`, `anisotropic_retention_ratio_exact`, `anisotropic_retention_strict_gap`, `outer2_idempotent`, `linear_comb_outer2_mul`, and `woodbury_rank1_2d_exact`.
- **`QraNullspace.lean` (`15` public theorems, `15 []`):** `nullspace_erasure_perturbation_exact`, `add_le_add`, `qra_nullspace_norm_bound_2d`, `orth2_preserves_norm`, `orth2_preserves_frob`, `right_orth_gram_isospectral_2d`, `right_orth_gram_isospectral_3d`, `pionEntry_symm`, `pionSwap3_vec`, `mat3_ext_vec`, `pion_swap_involution_symmetric_and_orth_3d`, `pion_swap_action_exact_3d`, `pion_erasure_preserves_retain_and_gram_3d`, `parallelogram_sq`, and `fwht4_isometry_and_spike_flattening`.
- **`NewtonSchulz.lean` (`10` public theorems, `10 []`):** `ofNat_add`, `ofNat_mul`, `cubic_ns_fixed_point`, `cubic_ns_deriv_zero`, `cubic_ns_factorizations`, `cubic_ns_unit_interval_bound`, `quintic_ns_fixed_point_and_derivs`, `quintic_ns_overshoot_at_two`, `muon_ns5_repelling_fixed_point_bracket`, and `polar_express_step1_cancellation_and_overshoot`.

## Scope and Provenance

- **Upstream provenance:** [`Moissanite-Labs/transverse-interp#18`](https://github.com/Moissanite-Labs/transverse-interp/pull/18) at commit [`801b34d43464669f2046308f8f6c70c7b5e596fa`](https://github.com/Moissanite-Labs/transverse-interp/commit/801b34d43464669f2046308f8f6c70c7b5e596fa) (`MIT` license).
- **Hosting adaptation:** Upstream submodules under `SleepAblations/` are flattened to top-level modules (`Algebra`, `HOrthogonal`, `QraNullspace`, `NewtonSchulz`) with `import SleepAblations.Algebra` rewritten to `import Algebra` and `VerifyAxioms.lean` auditing all `101/101` public declarations 1-to-1; every namespace (`SleepAblations`), definition, theorem signature, and proof body is preserved verbatim.
- **Scope boundary:** These theorems prove exact ordered-field identities for 2D/3D anisotropic consolidation, nullspace erasure, Gram isospectrality, 4-point FWHT spike flattening, and cubic/quintic Newton–Schulz polynomial dynamics. Numerical ablations and neural-network continual-learning benchmarks live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
for m in Algebra HOrthogonal QraNullspace NewtonSchulz VerifyAxioms; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$m"
done
```
