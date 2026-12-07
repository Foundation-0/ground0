<!-- SPDX-License-Identifier: Apache-2.0 -->
# Octonion Composition Algebra, Albert Jordanators, and $W(F_4)$ Invariants (Pure-`Init` Lean `4.36.0`)

`F4OctonionCert.lean` certifies `168/168` public theorems reporting literal `[]` empty axioms in Pure-`Init` Lean `4.36.0` (`VerifyAxioms.lean` and `leanchecker --fresh`).

## What the Lean Kernel Certifies

- **Reflective integer ring & octonion algebra:** `cert_sound` and `rcert_sound` eliminate `propext`, `Quot.sound`, and `Classical.choice` while certifying quaternion associativity (`quat_assoc`), left/right octonion alternativity (`oct_left_alt`, `oct_right_alt`), composition norm (`oct_norm_mul`), nonassociativity (`oct_nonassoc_witness`), Jacobi defect (`oct_jacobi_defect`: $-12 e_7$), right-nucleus scalarity, and left-multiplication commutant rigidity (`oct_left_endo_scalar`, $\mathrm{End}_{\mathbb{O}_L}(\mathbb{O}) = \mathbb{R} I_8$).
- **Jordanator separation ($J_3(\mathbb{O})$ vs. $J_4(\mathbb{O})$):** Proves universally that every $3 \times 3$ diagonal matrix commutes in the Jordanator with any $3 \times 3$ Hermitian octonion matrix (`j3_diag_offdiag_jordan_zero`), contrasted against an explicit $4 \times 4$ Hermitian witness whose scaled Jordanator is non-zero at $(2,4)$ and $(4,2)$ (`j4_jordanator_24`, `j4_jordanator_42`, `j4_not_jordan`).
- **Cartan & traceless Albert invariants:** Certifies orbit invariance and separation for `J6` under $W(F_4)$ (`J6_b4_invariant`, `J6_r4_2`, `J6_separates_orbits`), $B_4$ quartic separation (`b4_p4_invariant_and_separates`), isotropic degree-$2$/degree-$4$ suppression (`b4_quadratic_isotropic`, `b4_quartic_reduction`, `f4_general_quartic_isotropic`), and antipodal-odd vs. antipodal-even degree separation on $J_3(\mathbb{O})_0$ (`s3_j3o0_det3_invariant_odd_separates`, `s3_j3o0_even_deg2_deg4_isotropic`, `f4_linear_antipodal_vanishes`, `f4_cubic_antipodal_vanishes`, `f4_quintic_antipodal_vanishes`).

## Scope Boundaries

- `j3_diag_offdiag_jordan_zero` covers diagonal $\times$ arbitrary Hermitian pairs in Lean rather than a full proof of the Albert theorem; `F4OctonionCert.lean` uses scoped `set_option maxRecDepth` / `maxHeartbeats ... in` bounds for reflective reductions and zero external imports.
- Also submitted as part of [Foundation-0/math0#79](https://github.com/Foundation-0/math0/pull/79).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package f4-octonion-cert-lean --build
```
