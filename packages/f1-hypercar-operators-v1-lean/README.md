<!-- SPDX-License-Identifier: Apache-2.0 -->
# Formula 1 & Hypercar Frontier Operators (`F1HypercarOperators`, Pure-`Init` Lean `4.36.0`)

Motorsport engineering pushes coupled dynamical and resource-allocation constraints right up against sharp physical ceilings: igniting a chamber before knock triggers, opening valves faster than cam profiles allow, dispatching finite battery energy under dual-reservoir loss, damping relative suspension motion without grounding inertia to the chassis, spending tire traction along a coupled friction circle, and extracting ground-effect downforce without tripping into porpoising.

This package certifies `243/243` public theorems in `F1HypercarOperators.lean` (`146` domain theorems across six operator families plus `97` axiom-free arithmetic core theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Pre-Chamber Turbulent Jet Ignition (TJI):** Multi-jet covering-radius reduction vs. single-point and clustered-jet collapse obstructions, plus knock-survival inequalities.
- **Camless Freevalve Bang-Bang Dominance:** Exact area dominance of bang-bang trapezoidal/rectangular lift profiles over triangular and ramped profiles, irreducible finite slew-rate ramp loss, and pneumatic spring mass-resonance bounds.
- **Hybrid Dual-Reservoir Co-State `lambda*` KKT Optimality:** Exact integer/rational KKT marginal-utility allocation with zero improving pairwise swaps, homogeneous null invariance, inverted-allocation degradation, and round-trip efficiency deadband ($\eta$-gap blocking transfer).
- **Malcolm Smith Inerter (`J-Damper`):** Two-terminal force balance ($F_1 + F_2 = 0$), exact translation/common-mode invariance under rigid shifts, and contrast with grounded-mass common-mode drift.
- **Kamm Friction Circle & Active Torque Vectoring:** Exact $\ell_2$-ball longitudinal/lateral coupling, strict dominance of active torque vectoring under asymmetric load, symmetric-load null invariance, and inner-wheel lateral saturation choking open differentials to zero.
- **Venturi Porpoising, Helmholtz Phase-Matching & Axial-Flux `R^3`:** Discrete stall-reattach limit-cycle vs. physical floor-clamp bounds, constructive vs. alternating-phase Helmholtz cancellation, and axial-flux vs. radial-flux torque aspect-ratio crossover.

## Scope Boundaries

- Lean verifies the exact discrete algebraic, covering, KKT, invariance, and geometric inequalities (`243/243 []`).
- Continuous ODE porpoising simulations, Proof-DAG reachability rollouts, and floating-point quantization comparisons live outside the Lean kernel in the companion verification harness.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package f1-hypercar-operators-v1-lean --build
```
