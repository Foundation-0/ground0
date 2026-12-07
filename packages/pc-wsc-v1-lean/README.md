<!-- SPDX-License-Identifier: Apache-2.0 -->
# Proof-Carrying Weight-Space Compilation V1.1 (`PC-WSC`, Pure-`Init` Lean `4.36.0`)

Editing a model's weights and then compressing them in a separate pass creates an interference problem: quantization rounding residuals spill back into directions the edit was meant to leave untouched, while guarding only the benign Gram nullspace pushes rounding error straight into the target edit itself. Proof-Carrying Weight-Space Compilation couples sparse-gated nullspace projection, dual-Gram error feedback, and calibration-only spectral band certificates at zero extra storage bits so every compiled layer carries an exact algebraic drift ceiling.

This package certifies `275/275` public theorems across two standalone Pure-`Init` Lean `4.36.0` modules (`PCWSCCompositionCert.lean` `233` + `PCWSCEmittedCert.lean` `42`), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **`PCWSCCompositionCert.lean` (`233/233 []`):** Axiom-free integer, rational (`Q`), and finite-matrix algebra; weighted Young's inequality over exact integers; right- and left-nullspace protection under sparse element masks (`P_null * U = 0`) and left output whitening (`W_white`); band-wise spectral composition bounds; bit-budget accounting verifying zero uncounted metadata bits; and exact certificate checker soundness.
- **`PCWSCEmittedCert.lean` (`42/42 []`):** Deterministically emitted concrete certificate for offline `HuggingFaceTB/SmolLM2-360M` layers across `2`-bit and `3`-bit regimes for both benign-only (`A8`) and dual-Gram (`A8_dual`) compilation (`32` individual layer certificates plus the aggregate `smollm2_360m_all_layers_certified` theorem and checker soundness lemmas), using strictly calibration-only a-priori band bounds with zero evaluation peeking.

## Scope Boundaries

- The Lean kernel verifies the exact algebraic nullspace identities, weighted Young inequalities, and integer/rational layer certificate inequalities (`275/275 []`). Acquiring neural-network activations, perplexity measurements, and simulated quantization runs happens outside the kernel in the companion Python/C11 study harness.
- Empirical validation splits cleanly: dual-Gram (`G_benign + G_target`) cures benign-only target cannibalization and clears both `A4_rtn` and `A4_feistel` whitening recovery, whereas beating matched random-null controls and raw unshrunk linear target gain remain honest empirical boundaries documented in the companion study.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package pc-wsc-v1-lean --build
```
