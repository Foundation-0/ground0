<!-- SPDX-License-Identifier: Apache-2.0 -->
# Participation-Ratio Collapse, ZCA Whitening Restoration, and Krein-Space Obstructions (Pure-`Init` Lean `4.36.0`)

`PRCollapseWhiteningCert.lean` certifies `264/264` public theorems (`<= [propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **Participation-ratio bounds & $k$-spike collapse:** Constructive quotient rationals (`RRaw`/`RRep` and `W8.Q`) certify `pr_ge_one`, `lagrange_identity`, `pr_le_dim`, `pr_eq_dim_iff_isotropic`, `pr_scale_invariant`, `pr_k_spike_exact`, `pr_k_spike_upper_bound`, `witness_transverse_interp_pr`, `witness_histoconcept_pr_lt_6`, and the sharpness counterexample `pr_kspike_counterexample_sharp` (`121/51 > 111/50`).
- **Negative margin flip & `W_white` restoration:** `negative_margin_from_spike` and `wwhite_restores_pr_and_margin` certify an explicit 8-dimensional witness `(x8, cpos8, cneg8)` flipping cosine margin from `709/725 - 20/841 = +581,769/609,725` (`PR = 8`) to `13/16 - 200/221 = -327/3,536` (`PR = 165649/160007 < 2`) and restoring `PR = 8` and `+581,769/609,725` under `W_white`.
- **Indefinite Krein-space SPD whitening impossibility:** `kreinPQ_isotropic_null_vector`, `krein2_det_obstruction` (`det = -(det W)^2 != 1`), `krein2_no_spd_whitening`, `kreinPQ_no_spd_whitening` (for arbitrary maps when `q > 0`), and `krein2_congruence_preserves_null`.

## Scope Boundaries

- `orth2_preserves_dot_and_normSq` proves preservation for two-coordinate `dot2`; `PRCollapseWhiteningCert.lean` uses two top-level `set_option` resource bounds (`maxRecDepth 10000`, `maxHeartbeats 4000000`) plus scoped `linter.unusedSimpArgs false in` lines, with zero external imports.
- Also submitted in [Moissanite-Labs/silitrain#3](https://github.com/Moissanite-Labs/silitrain/pull/3).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package pr-collapse-whitening-cert-lean --build
```
