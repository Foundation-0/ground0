# Power-Grid Voltage-Collapse and Kuramoto Swing-Equation Wilkinson-Tube Guard

Near the saddle-node bifurcation ("nose point") of an AC power-flow curve, or as a coupled oscillator network approaches loss of phase synchrony, multi-voltage transmission corridors mix stiffness scales across orders of magnitude. In `binary64`, that scale disparity lets naive pivots flip determinant signs across the stability boundary. Pairing dyadic graded diagonal congruence ($M \mapsto D M D$, $D = \operatorname{diag}(2^{e_i})$) with a Wilkinson-tube adaptive guard keeps well-conditioned grids on a fast floating-point path while escalating every boundary case to exact arithmetic with zero false decisions.

## Pure-`Init` Lean `4.36.0` Verification (`PowerGridKuramotoCerts.lean`)

All `35/35` public theorems (`53` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`0 []`, `35 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `PowerGridKuramotoCerts`, `VerifyAxioms`):

- **Symmetric quadratic completion, Sylvester criteria, and Kron–Schur reduction:** `det2_transpose`, `sym_quad2_completion`, `sylvester_2x2_psd`, `sylvester_2x2_pd`, `sylvester_2x2_indef_witness`, `kron_schur_3x3_det_identity`, `kron_schur_block2x2_det_identity`, and `kron_schur_sign_transfer`.
- **Kuramoto swing-equation Laplacian stability and Braess-type instability:** `kuramoto_edge_sos_nonneg`, `kuramoto_shift_invariant`, `kuramoto_laplacian_sos_3bus`, `kuramoto_reduced_3bus_pd_when_pos`, `kuramoto_single_corridor_instability`, `kuramoto_braess_parallel_pd`, and `kuramoto_braess_parallel_instability_witness`.
- **Dyadic graded congruence and diagonal-shift monotonicity:** `pow2Int_pos`, `congruence_det2_scale`, `congruence_det3_scale`, `pos_scale_sign_invariant`, `congruence_quadFormN_identity`, `congruence_quadFormN_psd_iff`, `congruence_quadFormN_pd_iff`, `normSqN_nonneg`, `normSqN_pos_of_nonzero`, `quadFormN_diag_shift_identity`, `diag_shift_monotone`, `diag_shift_ejection_pd`, and `diag_shift_undercompensation_monotone`.
- **Wilkinson-tube soundness, sharpness, and Rump/Rayleigh certificates:** `wilkinson_tube_pos_sound`, `wilkinson_tube_neg_sound`, `wilkinson_tube_sign_agree`, `adaptive_guard_exact_soundness`, `wilkinson_tube_sharpness_false_safe`, `rump_shifted_pd_soundness`, and `rayleigh_neg_witness_soundness`.

## Scope and Provenance

- **Upstream provenance:** [`aska-physical/works#43`](https://github.com/aska-physical/works/pull/43) at commit [`6a88a8ba5c77c65d0df669cd42a020a063b2a918`](https://github.com/aska-physical/works/commit/6a88a8ba5c77c65d0df669cd42a020a063b2a918) (`Apache-2.0` license).
- **Scope boundary:** These theorems prove exact integer algebra for Kron–Schur determinant sign transfer, Kuramoto Laplacian positivity and instability witnesses, dyadic congruence invariance, and adaptive Wilkinson-tube soundness. IEEE 14/30/57/118-bus C11/Python benchmarks and empirical binary64 cliff evaluations live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh PowerGridKuramotoCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
