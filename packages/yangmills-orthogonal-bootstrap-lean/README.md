# Orthogonal-Polynomial Congruence, 2D Yang–Mills Virial, Facial Reduction, and Hankel–Sylvester Certificates

Quantum bootstrap semidefinite programs built in the monomial basis suffer severe Hankel ill-conditioning, while flat valleys along the $x^2 y^2$ Yang–Mills potential force zero diagonals that violate strict Slater feasibility. Passing to an invertible orthogonal-polynomial basis or graded diagonal scaling acts by exact matrix congruence $T^\top M T$, which leaves positive semidefiniteness and strict positive definiteness invariant; removing a zero diagonal entry via Borwein–Wolkowicz facial reduction projects onto the active face without weakening valid dual SDP lower bounds.

[`YangMillsOrthoCerts.lean`](YangMillsOrthoCerts.lean) verifies all three algebraic foundations over exact integers: arbitrary-dimension congruence and graded-diagonal positivity equivalence, exact 2D $x^2 y^2$ Yang–Mills Virial and energy-positivity identities (including the $D = 4$ case), diagonal facial reduction and dual SDP lower-bound soundness, and $2 \times 2$ / $3 \times 3$ Hankel–Sylvester determinant non-negativity with explicit infeasibility witnesses.

## Pure-`Init` Lean `4.36.0` Verification (`YangMillsOrthoCerts.lean`)

All `18/18` public theorems (`31` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`0 []`, `18 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `YangMillsOrthoCerts`, `VerifyAxioms`):

- **Arbitrary-dimension matrix & graded-diagonal congruence invariance (`7` theorems):** `congruence_quadForm_eq`, `congruence_psd_preserve`, `invertible_congruence_psd_iff`, `invertible_congruence_pd_iff`, `diag_congruence_quadForm_eq`, `diag_congruence_psd_iff`, `diag_congruence_pd_iff`.
- **2D $x^2 y^2$ Yang–Mills Virial, facial reduction, and dual SDP soundness (`7` theorems):** `ym_2d_virial_from_dilation`, `ym_2d_energy_virial_elim`, `pure_ym_2d_virial_exact`, `pure_ym_2d_energy_positive`, `ym_2d_d4_virial_exact`, `exact_diagonal_facial_reduction_soundness`, `dual_sdp_lower_bound_soundness`.
- **Hankel–Sylvester positivity and negative witnesses (`4` theorems):** `hankel_2x2_sylvester_nonneg`, `hankel_2x2_negative_witness`, `hankel_3x3_sylvester_identity`, `hankel_3x3_sylvester_nonneg_and_witness`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/continuum#64`](https://github.com/Foundation-0/continuum/pull/64) at commit [`7a3ae8bebe9f7ba5754e13943fbe339d54696c52`](https://github.com/Foundation-0/continuum/commit/7a3ae8bebe9f7ba5754e13943fbe339d54696c52) (`Apache-2.0` license).
- **Scope boundary:** The Lean package certifies the exact integer algebraic identities for matrix congruence, Yang–Mills dilation/Virial relations, diagonal facial reduction, dual SDP lower bounds, and $2 \times 2$ / $3 \times 3$ Hankel minors. Numerical orthogonal-polynomial preconditioning experiments and zero-float bootstrap solver runs live in the companion pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh YangMillsOrthoCerts
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
