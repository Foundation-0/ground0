# 2D Coupled Yang–Mills Mass Gap ($E_1 - E_0 > 0$), Temple–Kato, Instanton Double-Well Parity, and Graded Congruence

Non-compact flat valleys in the 2D coupled Yang–Mills Hamiltonian $H_{\mathrm{YM}} = p_x^2 + p_y^2 + x^2 y^2$ and exponentially small tunnelling splittings in the 1D double well $H_{\mathrm{DW}}(a) = p^2 + (x^2 - a^2)^2$ stress floating-point eigensolvers from opposite ends. Pairing exact Temple–Kato and Kato interior lower-bound dichotomies, $D_4$ dihedral and double-well parity sector decoupling, Weyl-algebra dual PSD soundness, rank-1/rank-2 deflation, and graded diagonal congruence yields an unconditional exact-arithmetic foundation for strict mass-gap positivity ($E_1 - E_0 > 0$).

## Pure-`Init` Lean `4.36.0` Verification (`MassGapTunnelingCerts.lean`)

All `25/25` public theorems (`38` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`1 []`, `24 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `MassGapTunnelingCerts`, `VerifyAxioms`):

- **Temple–Kato lower bounds and Kato interior dichotomy:** `spectral_gap_product_nonneg`, `temple_kato_pointwise_identity`, `temple_kato_spectral_sum_identity`, `temple_kato_ground_lower_bound`, and `kato_interior_lower_bound_dichotomy`.
- **Parity decoupling, $D_4$ sector ordering, and strict mass-gap bracketing:** `parity_sector_orthogonality`, `double_well_even_odd_decoupling`, `min_max_mass_gap_bracket`, `certified_gap_strictly_positive`, `d4_unconditional_sector_ordering`, and `d4_a2_dual_coverage`.
- **Graded diagonal congruence, Cholesky/Sylvester positivity, and Gershgorin dominance:** `graded_diag_congruence_quadform`, `graded_diag_congruence_preserves_pd`, `graded_diag_congruence_reflects_pd`, `graded_diag_congruence_det2`, `graded_diag_congruence_det3`, `cholesky_congruence_psd`, `bareiss_2x2_sylvester_pd`, and `gershgorin_diagonal_dominance_psd`.
- **Variational upper bounds, Weyl-algebra dual soundness, and KMS contraction:** `courant_fischer_2x2_upper_bound`, `newton_schulz_inverse_lower_bound`, `weyl_rank1_deflation_bound`, `weyl_rank2_deflation_bound`, `weyl_algebra_dual_soundness`, and `symmetrized_kms_contraction_identity`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/continuum#65`](https://github.com/Foundation-0/continuum/pull/65) at commit [`3cb2ccc41c21b4201ad903e22a3ad9786e2e0a62`](https://github.com/Foundation-0/continuum/commit/3cb2ccc41c21b4201ad903e22a3ad9786e2e0a62) (`Apache-2.0` license).
- **Scope boundary:** This Lean package certifies the finite-dimensional and spectral-algebraic theorems underlying Temple–Kato bracketing, parity and $D_4$ sector ordering, graded congruence, Weyl-algebra dual soundness, and deflation bounds. The full exact-rational ($\mathbb{Q}$) Hermite–Galerkin matrix assemblies and concrete numerical brackets ($E_1 - E_0 \in [1.2685742696,\; 1.2705117785]$) live in the companion rational verification suite in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh MassGapTunnelingCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
