<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sequential Multi-Layer Proof-Carrying Weight-Space Compilation (`PC-WSC-Seq`, Pure-`Init` Lean `4.36.0`)

Quantizing one neural-network layer in isolation misses the feedback loop that governs deep cascades, because upstream rounding residuals shift the activations entering every later layer. When each layer compiles against the perturbed activations it actually receives, those errors can be absorbed rather than compounded — provided the calibration sample size exceeds the input dimension so the error-feedback Gram matrix does not overfit the calibration span.

This package certifies `266/266` public theorems across two standalone Pure-`Init` Lean `4.36.0` modules (`PCWSCSeqDepthCert.lean` `237` + `SmolLM2SeqDepthCert.lean` `29`), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **`PCWSCSeqDepthCert.lean` (`237/237 []`):** Exact constructive integer and rational arithmetic (`D`, exact-`Q` ordering and rounding), multi-layer sequential telescopic error recurrence $B_\ell = \lceil \lambda_\ell B_{\ell-1} / s \rceil + \varepsilon_\ell$ with exact monotonicity, additivity, geometric/contractive envelopes, depth-composition closure, calibration-only certificate verification soundness, negative-control rejection theorems, and the exact algebraic distinction between static single-layer error accumulation and sequential perturbed-activation absorption.
- **`SmolLM2SeqDepthCert.lean` (`29/29 []`):** Deterministically emitted concrete depth-24 certificate for offline `HuggingFaceTB/SmolLM2-360M` measurements (`self_attn.o_proj` and `mlp.down_proj` across 24 contiguous layers, `6`-bit matched bit budget). Using strictly calibration-only a-priori bounds (zero evaluation back-fitting), the kernel certifies both the positive calibration bounds (`smollm2_s3_cal_all_layers_apriori_cert`, `smollm2_s2_cal_all_layers_apriori_cert`, `smollm2_s3_final_layer_telescopic_bound`, `smollm2_s3_strictly_beats_s2_id_drift`) and the negative empirical obstructions (`smollm2_s3_eval_id_breaks_apriori_cert`, `smollm2_s3_ood_breaks_apriori_cert`, `smollm2_s3_ood_overfit_obstruction_witness`, plus negative-control rejections of naive RTN `S1` and the under-regularized `S3_overfit` probe).

## Scope Boundaries

- The Lean kernel verifies the general depth-$L$ telescopic inequalities and the exact integer-ceiling inequalities encoded in `SmolLM2SeqDepthCert.lean`; acquiring the floating-point forward-pass activations and perplexity measurements from `HuggingFaceTB/SmolLM2-360M` occurs in an external offline Python harness outside the kernel.
- In the recorded `SmolLM2-360M` run, `N_cal = 738 < K = 2560` sits in the under-determined Wishart regime, where sequential compilation genuinely overfits held-out evaluation and shifted OOD perplexity and breaks its calibration-only a-priori bound (`8/24` layers passing). Those falsifications are formalized directly as negated `AllLe` theorems rather than relaxed after seeing evaluation data.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package pc-wsc-seq-lean --build
```
