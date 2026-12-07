<!-- SPDX-License-Identifier: Apache-2.0 -->
# MoE Prune-vs-Feistel Crossover (`ρ*`), Switch Erasure, and `Had.16.3` / `BitVec 32` Bijections (Pure-`Init` Lean `4.36.0`)

`ChantlessFeistelCert.lean` certifies `142/142` public theorems (`<= [propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) in Pure-`Init` Lean `4.36.0`, modelling mixture-of-experts weight quantization versus expert pruning under a clean-room switched `Had.16.3` and Feistel permutation framework (clean-room attribution to `DeusExperiments/chantless`, Apache-2.0).

## What the Lean Kernel Certifies

- **MoE error decomposition & crossover (`ρ*`):** `routed_true_sub_approx_pointwise`, `orthogonal_decomposition`, `dataset_error_energy_decomposition`, constructive Cauchy–Schwarz (`gramDet_nonneg`, `cauchy_schwarz`), one-sided and two-sided dataset cross-term envelopes, switch erasure (`zero_kept_gates_erasure`, `dataset_switch_erasure`), dead-tail converse (`dead_tail_prune_wins`), exact bit budgets (`totalStorage_pruned_exact = 36,896`, `totalStorage_full_exact = 40,960`, `totalStorage_totmatched_exact = 36,864`), and exact iff threshold `full_lt_prune_iff` ($\rho^* = (\alpha_{\mathrm{lo}} - \alpha_{\mathrm{hi}})/(1 - \alpha_{\mathrm{lo}})$).
- **Switched `Had.16.3` and universal `BitVec 32` Feistel bijection:** `hadamard_row_gram`, `hadamard_column_gram`, `HEntry_not_symmetric`, `orthogonal16_parseval`, `hadamard_parseval`, `had16_spike_peak_eq_input_energy`, and `unperm32_perm32` / `perm32_unperm32` for all `x : BitVec 32`.

## Scope Boundaries

- Also submitted in [Moissanite-Labs/siliquant#141](https://github.com/Moissanite-Labs/siliquant/pull/141).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package chantless-feistel-cert-lean --build
```
