# LEO B-Plane and 3D Ellipsoid Orbital-Conjunction Wilkinson-Tube Guard

Propagated position-error covariances in low-Earth-orbit conjunction screening routinely stretch by orders of magnitude along the velocity vector relative to the radial axis. Under `binary64` inversion, that anisotropy triggers silent false-negative collision misses, false manoeuvre alerts, and coordinate-permutation breaks whenever B-plane or 3D axes are relabelled. Rewriting the Mahalanobis miss-distance gate in division-free adjugate form, pairing it with dyadic graded congruence and Dekker-guarded $2 \times 2$/$3 \times 3$ Bareiss/Sylvester operators, and coupling Rimon–Boyd primal–dual ellipsoid certificates eliminates all three failure modes.

## Pure-`Init` Lean `4.36.0` Verification (`OrbitalConjunctionCerts.lean`)

All `28/28` public theorems (`56` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`0 []`, `28 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `OrbitalConjunctionCerts`, `VerifyAxioms`):

- **Division-free 2D B-plane Mahalanobis screening:** `mahalanobis2_sigma_adj_identity`, `mahalanobis2_adjugate_lagrange_identity`, `mahalanobis2_quad_nonneg`, `mahalanobis2_division_free_iff`, `mahalanobis2_pos_scale_iff`, and `mahalanobis2_zero_miss_alert`.
- **Dyadic congruence, orthogonal symmetry, and Dekker determinant invariance:** `dyadic_congruence2_det`, `dyadic_congruence2_quad`, `dyadic_congruence2_margin`, `dyadic_congruence2_pd_and_sign_invariant`, `orthogonal2_det_invariant`, `orthogonal2_quad_invariant`, `swap2_margin_invariant`, `dekker_det2x2_row_antisymmetric`, `dekker_det2x2_col_antisymmetric`, and `dekker_det2x2_transpose_invariant`.
- **Three-tier adaptive Wilkinson-tube guard:** `wilkinson_tube_positive_cert_sound`, `wilkinson_tube_negative_cert_sound`, and `adaptive_guard_3tier_zero_false_decisions`.
- **3D Bareiss/Sylvester certificates, $S_3$ equivariance, and Rimon–Boyd ellipsoid duality:** `bareiss3_pivot_identity`, `sylvester3_quad_lagrange_identity`, `sylvester3_psd_sound`, `sym3_mul_adj_eq_det_id`, `sylvester3_adj_quad_nonneg`, `dyadic_congruence3_det_and_pencil_invariant`, `s3_permutations_det3_quad3_invariant`, `primal_ellipsoid_overlap_refutes_dual`, and `rimon_boyd_dual_separation_sound`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/gravity#38`](https://github.com/Foundation-0/gravity/pull/38) at commit [`e57d4576fd9e96500b50020dd9867539f598ba76`](https://github.com/Foundation-0/gravity/commit/e57d4576fd9e96500b50020dd9867539f598ba76) (`Apache-2.0` license).
- **Scope boundary:** The Lean package certifies exact integer identities for division-free Mahalanobis gating, dyadic congruence, $S_3$ permutation invariance, 3-tier Wilkinson-tube soundness, and Rimon–Boyd primal–dual ellipsoid separation. Orbital propagation models, CDM ingestion, and C11/Python conjunction benchmarks live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh OrbitalConjunctionCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
