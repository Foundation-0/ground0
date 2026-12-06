<!-- SPDX-License-Identifier: Apache-2.0 -->
# Dual-Gram Safety-Wire Cone-Bypass Obstruction & `Had.16.3` Outlier Dispersion (Pure-`Init` Lean `4.36.0`)

Pinning a sparse coordinate mask $S$ of $k < d$ refusal-attributed neurons leaves a $(d - k)$-dimensional orthogonal complement completely unguarded, so any perturbation cone supported in $S^\perp$ incurs exact zero coordinate-mask penalty while steering the refusal subspace arbitrarily far — including reversing its sign. Replacing coordinate pinning with a Dual-Gram subspace projector ($G_{\mathrm{dual}} = G_{\mathrm{benign}} + \lambda_{\mathrm{safe}} G_{\mathrm{safe}}$) closes that blind spot across the full $m$-direction cone, while block-16 `Had.16.3` Walsh-Hadamard rotation disperses massive-activation coordinate spikes without altering orthogonal geometry.

`SafetyWireConeCert.lean` certifies `155/155` public theorems in Pure-`Init` Lean `4.36.0`, every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Sparse-mask cone-bypass obstruction:** Universal existence of non-trivial perturbations supported in $S^\perp$ for any $|S| < d$ that register exact zero wire penalty while generating unbounded refusal-subspace drift and exact cosine sign-flip collapse, instantiated with a concrete $m = 8$ mutually orthogonal bypass cone witness.
- **Dual-Gram spectral cone certificates:** Constructive Lagrange Cauchy-Schwarz identities yielding both linear and Frobenius/Gram quadratic cone upper bounds (`rat_dual_gram_cone_cert_sound`), simultaneous benign and safety separation, a constructive benign-only blind-spot obstruction proving that projecting solely on $G_{\mathrm{benign}}$ leaves safety-orthogonal perturbations unguarded, exact rational certificate-checker soundness, and a concrete $m = 8$ exact-`Q` witness.
- **Exact Sloane Hall Class-III `Had.16.3` dispersion:** Exact orthogonality of the 16-row `Had.16.3` Walsh-Hadamard transform ($H^\top H = 16 I$) and 1-sparse coordinate-outlier dispersion theorems quantifying how single-coordinate activation spikes spread evenly across all 16 lanes.

## Scope Boundaries

- Lean certifies the algebraic obstructions, Lagrange cone bounds, exact rational checker soundness, and `Had.16.3` matrix dispersion identities over `Nat` and `Int`; floating-point model activations, nested out-of-fold calibration cross-validation, and simulated 2-bit/3-bit quantization experiments on `HuggingFaceTB/SmolLM2-360M` lie outside the Lean kernel.
- The certificate checker verifies soundness given exact rational inputs (`drift_eval`, calibration spectral bound, safety factor, and deployment budget); verifying that those inputs were computed without evaluation peeking belongs to the external audit harness.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package braid-sw-plato-lean --build
```
