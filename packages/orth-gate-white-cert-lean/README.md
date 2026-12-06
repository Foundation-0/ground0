<!-- SPDX-License-Identifier: Apache-2.0 -->
# Gate-Braid Commutation Obstruction, Orthogonal Projector Energy Split, and `W_white` Recovery (Pure-`Init` Lean `4.36.0`)

`OrthGateWhiteCert.lean` certifies `148/148` public theorems (`<= [propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **Exact commutation obstruction & repaired bracketing:** `commutator_pull_through`, `diagMask_comm_iff_block`, and `leakage_zero_iff_diagMask_commutes`, plus repaired left and right operator orders (`repaired_diagMask_left_zero_leak`, `repaired_diagMask_right_zero_leak`, `repaired_hadamard_left_zero_leak`, `repaired_hadamard_right_zero_leak`, `element_mask_left_row_repair`, `element_mask_right_col_repair`).
- **Pythagorean projector split & strict `< 0.05%` mask budget:** `projector_energy_split`, `projector_energy_split_hadamard`, concrete leakage separation (`4` naive vs. `0` repaired), and `elemMaskBudgetOk` (`budget_boundary_eq_005pct_rejected`).
- **Participation ratio & `W_white` metric transport:** `pr_cauchy_schwarz`, `collapsed_pr_lt_six`, `pd_whitened_pr_eight`, `white4_stale_raw_projector_leak_nonzero`, `white4_repaired_projector_leak_zero`, `white4_repaired_projector_energy_positive`, and `whitened_braid_null_annihilates`.

## Scope Boundaries

- `maskBudgetOk` is an unreferenced helper predicate; all budget theorems operate on `elemMaskBudgetOk`.
- Also submitted in [Moissanite-Labs/silitrain#3](https://github.com/Moissanite-Labs/silitrain/pull/3).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package orth-gate-white-cert-lean --build
```
