<!-- SPDX-License-Identifier: Apache-2.0 -->
# QK-RMSNorm Logit Boundedness, Midrise Quantizer Blowup, and Asymmetric SWA/YaRN KV Bit Budgets (Pure-`Init` Lean `4.36.0`)

`SWAYaRNQKNormCert.lean` certifies `180/180` public theorems (`<= [propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **QK-RMSNorm bounds vs. midrise outlier blowup:** Universal `lagrange_identity`, `cauchy_schwarz`, `holder_l1_linf`, `l1_l2_cauchy`, `qknorm_logit_ceiling`, `outlier_scale_cancellation`, `unnormalized_outlier_blowup`, universal `midrise_unbounded_error` (showing a single outlier breaks any fixed-bit $b \ge 1$ midrise quantizer), and perturbation envelopes `quantized_logit_perturbation_bound`, `kv_only_logit_perturbation_bound`, and `coord_bounded_kv_perturbation`.
- **Hybrid SWA/YaRN KV budgets & symmetric vs. asymmetric crossovers:** Exact 28-layer parameter accounting including the final `2,048`-parameter RMSNorm (`409,659,392 + 28 * 67,113,216 + 2,048 = 2,288,831,488`), `hybridKV_short_zero_savings` ($L \le W$), `full_lt_four_hybrid` and `hybridKV_asymptotic_quarter` ($1/4$ asymptotic ratio), the exact $L = 3W$ crossover for symmetric `4b/2b` vs. uniform `3b` (`mix42sym_lt_unif3`, `mix42sym_eq_unif3`, `unif3_lt_mix42sym`), and unconditional asymmetric `4bK/2bV` YaRN + `2bK/2bV` SWA dominance (`mix42k2v_lt_unif3`, `mix32k2v_lt_unif32`, `mix32k2v_lt_unif3`), plus `visibleLayerCount_seven` and `simplex_attention_output_bound`.

## Scope Boundaries

- `coord_bounded_kv_perturbation` parameterises over coordinate-bounded vectors `normSq q <= Bq` rather than formalising floating-point RMS division directly in Lean.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package swa-yarn-qknorm-cert-lean --build
```
