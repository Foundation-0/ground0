# Silent Binary64 Cliff Atlas Certificates

IEEE-754 binary64 linear-algebra and scientific solvers can report confident, opposite-sign answers on inputs that are exact binary64 numbers — classifying an indefinite matrix as strictly SPD, issuing a false SPD failure on a strictly positive-definite matrix, flipping the sign of a linear solve $Mx = e_3$, or missing an interior orbital conjunction breach between safe integer ephemeris ticks. This three-module package proves both the universal integer algebra behind those failure mechanisms (`SylvesterSchur.lean`, `OrbitalAndACPF.lean`) and ten concrete cliff witnesses (`ConcreteWitnesses.lean`) spanning LAPACK/SciPy spectral/KKT/solve cliffs, AC power-grid voltage-collapse and Kuramoto cliffs, and LEO orbital conjunction interior breaches.

## Pure-`Init` Lean `4.36.0` Verification (`3` proof modules)

All `26/26` public theorems (`11` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`1 []`, `25 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`4/4` modules, including `VerifyAxioms`):

- **`SylvesterSchur.lean` (`13` public theorems):** `int_lt_or_ge`, `int_sq_nonneg`, `int_sq_pos_of_ne_zero`, the exact cleared-denominator $3\times 3$ sum-of-squares Schur identity and complete SPD-iff-Schur characterisation (`schur3_sos_identity`, `schur3_strict_spd_of_pos`, `schur3_eval_witness`, `schur3_neg_witness_of_neg`, `schur3_spd_iff`), `kkt4_nullspace_indef_of_schur_neg`, `hyperbolic_2x2_indefinite`, `solve3_exact_rows_and_sign_neg`, and DC graph-Laplacian M-matrix positivity (`dc_laplacian_psd`, `dc_laplacian_strict_pos_of_active_edge`).
- **`OrbitalAndACPF.lean` (`3` public theorems):** universal 2-bus rectangular AC power-flow past-nose impossibility over all rational voltages (`acpf_2bus_past_nose_no_rational_root`), affine interval enclosure (`affine_box_strict_pos`), and cleared-denominator orbital interior-window breach certification (`orbital_interior_breach_certified`).
- **`ConcreteWitnesses.lean` (`10` public theorems):** kernel-checked instantiations of ten concrete binary64 cliff witnesses across linear algebra (`witness_C01_triple_false_spd_indef`, `witness_C04_triple_false_alarm_strict_spd`, `witness_C08_kkt_nullspace_indef`, `witness_C09_b2_hyperbolic_block`, `witness_C10_linear_solve_sign_neg`), AC power grids and Kuramoto couplings (`witness_A11_past_nose_no_rational_solution`, `witness_A09_kuramoto_5bus_indef`, `witness_A04_ieee14_kuramoto_indef`), and LEO orbital conjunctions (`witness_B01_leo_interior_breach`, `witness_B03_leo_mahalanobis_breach`).

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/continuum#61`](https://github.com/Foundation-0/continuum/pull/61) at commit [`d7c8f067c6ea7a09a4cd1f0aa8bead892dbb64d0`](https://github.com/Foundation-0/continuum/commit/d7c8f067c6ea7a09a4cd1f0aa8bead892dbb64d0) (`Apache-2.0`).
- **Scope boundary:** The Lean theorems verify the exact integer/rational indefiniteness, SPD, linear-solve sign, past-nose impossibility, and interior-breach certificates. Differential runs against specific LAPACK/SciPy/NumPy builds and C11/Python parity harnesses live in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
for m in SylvesterSchur OrbitalAndACPF ConcreteWitnesses VerifyAxioms; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$m"
done
```
