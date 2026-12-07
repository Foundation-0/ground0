<!-- SPDX-License-Identifier: Apache-2.0 -->
# Aerospace & Maritime Frontier Operators (`AeroMaritimeOperators`, Pure-`Init` Lean `4.36.0`)

High-speed maritime and aerospace systems operate on knife-edge coupling laws: hydrofoil catamarans sail faster than the true wind only while the product of air and water drag ratios stays strictly below unity; multi-stage vibration rafts drop transmissibility quartically at high frequency while opening a sharp upper-resonance peak; and phased arrays gain coherent $N^2$ beam power only while element spacing stays inside the Nyquist anti-aliasing bound.

This package certifies `265/265` public theorems in `AeroMaritimeOperators.lean` (`153` domain theorems across six operator families plus `112` axiom-free arithmetic and reflective `ZExpr` core theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **AC75 Apparent-Wind Self-Amplification & Hydrofoil Escape:** Exact algebraic amplification whenever $d_1 d_2 < 1$, the hard impossibility wall at $d_1 d_2 \ge 1$, the regime-gap witness $(3/5, 3/5)$ where exact nonlinear speed beats linearized and beam-reach bounds, and sub-takeoff vs. foil-borne wave-drag escape.
- **Coprime Rotor-Stator Anti-Resonance, 2-Stage Isolation & Impedance Matching:** Exact prime/coprime mode-overlap suppression, cascaded $1/\omega^4$ isolation alongside the coupled 2-DOF upper-resonance obstruction, quarter-wave cancellation nulls, and detuned/even-harmonic bounds.
- **Planform Specular-Lobe Sparsification & Dual-Gram Twin:** Exact zero protected-sector leakage under sparse-lobe steering vs. isotropic leakage and spike-conservation trade-offs.
- **Fly-By-Wire Relaxed Static Stability (RSS) & Bandwidth Cliffs:** Aft-CG trim-drag reduction, over-relaxation degradation witnesses, and discrete over-gain / actuator-bandwidth stability cliffs.
- **Oswatitsch Multi-Shock `1/N^2` & Whitcomb Area-Rule Curvature:** Exact cubic/quadratic multi-shock loss compression, skew-stage penalties, overhead crossovers, and area-rule second-difference curvature cancellation.
- **Single-Crystal Yield & AESA Coherent `N^2` Beamforming:** Zero-grain-boundary multiplicative yield decay, exact $N^2$ coherent vs. $N$ incoherent power scaling, alternating-phase nulls, and Nyquist grating-lobe aliasing conditions.

## Scope Boundaries

- Lean certifies the exact integer/rational algebraic laws, regime gaps, and constructive counterexamples (`265/265 []`).
- Continuous Bode waterbed quadrature, DFT sidelobe sweeps, and random-phase Monte Carlo trials sit outside the kernel in the companion Python benchmark suite.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package aero-maritime-operators-v1-lean --build
```
