<!-- SPDX-License-Identifier: Apache-2.0 -->
# Vehicle & Propulsion Exact Operators (`VehicleOperators`, Pure-`Init` Lean `4.36.0`)

Across steam governors, multi-cylinder engines, high-bypass propulsion, three-phase electric drives, and naval hulls, stability and efficiency hinge on exact algebraic invariants rather than empirical tuning alone. Break a Routh-Hurwitz margin, a firing-order mirror symmetry, a frame synchronization, or a metacentric height sign, and the system does not degrade gently — it hunts, vibrates, leaks across axes, or capsizes.

This package certifies `223/223` public theorems in `VehicleOperators.lean` (`130` domain theorems across six operator families plus `93` axiom-free arithmetic and reflective `ZExpr` polynomial core theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Watt-Maxwell 3rd-Order Routh-Hurwitz Stability & Droop:** Exact critical-gain threshold ($a_1 a_2 = a_0 a_3$), irreducible finite-gain steady-state droop $1/(1+K) > 0$, undamped instability for all $K > 0$, and supercritical hunting witnesses.
- **Inline-6 Mirror Balance vs. Inline-4 & Lanchester `2x`:** Exact primary and secondary force/moment cancellation for mirror-symmetric 6-cylinder phases, the Inline-4 secondary `k = 2` obstruction and counter-rotating `2x` Lanchester cancellation, broken-mirror rocking moments, and tertiary `k = 3` resonance retention.
- **Froude-Rankine High-Bypass, Cauchy-Schwarz & Exact Betz `16/27`:** Quadratic energy reduction from distributing momentum flux uniformly across $B$ channels, strict skew penalty, exact Betz power-coefficient ceiling $16/27$ uniquely at $a = 1/3$, choking at $a = 2/3$, and necessity of the physical domain guard $4 - 3a \ge 0$.
- **Clarke-Park Orthogonal Decoupling & Regenerative Bounds:** Exact orthogonal $dq$-frame transformation preserving norm and eliminating cross-axis leakage, desynchronized phase-leakage witnesses, and strict round-trip dissipative loss $\eta_1 \eta_2 < \min(\eta_1, \eta_2) < 1$.
- **Coaxial Torque, Cavitation Margin & Metacentric Stability:** Counter-rotating torque cancellation, outlier-dispersion cavitation ceilings, and exact sign separation between ballasted ($GM > 0$) stability and top-heavy ($GM < 0$) capsizing.

## Scope Boundaries

- Lean verifies the exact integer/rational algebraic and order theorems (`223/223 []`).
- Continuous RK4 ODE trajectories, Monte Carlo variance benchmarks, and floating-point softmax KL measurements are external CPU benchmarks explicitly separated from the Lean kernel proofs.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package vehicle-operators-v1-lean --build
```
