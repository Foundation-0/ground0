# Equivariant Orientation, Dekker Splitting, Wilkinson-Tube Guard, and Truss Stability Certificates

Geometric kernels for CAD, CNC toolpaths, and structural meshes break silently in two places: hardware FMA contraction destroys exact permutation antisymmetry on `orient2d`/`orient3d` when vertices arrive in different orders, and near-singular determinants or tangent-stiffness matrices $K_T$ flip sign inside floating-point roundoff. [`EquivariantDekkerCerts.lean`](EquivariantDekkerCerts.lean) proves both structural remedies over exact integers: canonical lexicographic vertex ordering enforces exact $S_3$ antisymmetry on *any* deterministic evaluator (including FMA-contracted arithmetic), Dekker `TwoProd` splitting recovers exact $2 \times 2$ determinants, the Wilkinson-tube guard (`|eval| > eps` and factor-of-2 fast-path acceptance) certifies sign preservation with sharp equality counterexamples, and exact $2 \times 2$ / $3 \times 3$ Sylvester–Bareiss square completions separate strictly positive-definite tangent stiffness from negative-energy buckling modes and von Mises shallow snap-through ordering.

## Pure-`Init` Lean `4.36.0` Verification (`EquivariantDekkerCerts.lean`)

All `35/35` public theorems (`26` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`2 []`, `33 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `EquivariantDekkerCerts`, `VerifyAxioms`):

- **Exact determinants, Dekker `TwoProd`, and canonical $S_3$ equivariance (`19` theorems):** `det2_row_swap`, `det2_col_swap`, `det2_transpose`, `det2_row_add`, `dekker_two_prod_det2_exact`, `dekker_two_prod_row_swap`, `orient2d_swap_ab`, `orient2d_swap_bc`, `orient2d_swap_ac`, `orient2d_cyclic`, `orient2d_translation_invariant`, `canonEval2_swap_ab`, `canonEval2_swap_bc`, `canonEval2_cyclic`, `canonEval2_exact_agrees`, `orient3d_swap_ab`, `orient3d_swap_bc`, `orient3d_swap_cd`, `orient3d_translation_invariant`.
- **Wilkinson-tube soundness, sharpness, and three-tier adaptive guard (`5` theorems):** `wilkinson_tube_sign_sound`, `wilkinson_tube_sharpness_witness` (`[]`), `wilkinson_tube_factor2_acceptance`, `wilkinson_tube_factor2_sharpness` (`[]`), `adaptiveGuard3_sound`.
- **Truss tangent-stiffness $K_T$ stability and buckling witnesses (`11` theorems):** `sym2_completion_identity`, `sym2_spd_sufficient`, `sym2_buckling_witness`, `sym2_critical_nullmode`, `bareiss3_sylvester_identity`, `sym3_bareiss_completion_identity`, `sym3_spd_sufficient`, `sym3_buckling_witness`, `von_mises_shallow_snap_precedes_sway`, `bar_material_stiffness_psd`, `sym3_critical_nullmode`.

## Scope and Provenance

- **Upstream provenance:** [`aska-physical/works#42`](https://github.com/aska-physical/works/pull/42) at commit [`9869839f9ae4f0c3db06207db2ed5372917fd512`](https://github.com/aska-physical/works/commit/9869839f9ae4f0c3db06207db2ed5372917fd512) (hosted here under `Apache-2.0`).
- **Scope boundary:** The Lean theorems verify the exact algebraic and integer-inequality model of canonical sorting, Dekker splitting, Wilkinson-tube sign preservation, and $2 \times 2$ / $3 \times 3$ symmetric Bareiss completions. Specific IEEE-754 hardware error-bound derivations and C/Python geometry benchmarks live in the companion pull request and are outside this kernel proof.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh EquivariantDekkerCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
