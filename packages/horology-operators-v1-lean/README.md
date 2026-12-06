<!-- SPDX-License-Identifier: Apache-2.0 -->
# Classical Horology Exact Operators (`HorologyOperators`, Pure-`Init` Lean `4.36.0`)

Mechanical horology spent centuries solving precision-control problems under unforgiving physical constraints: averaging out gravitational bias without exciting harmonics, approximating irrational ratios with finite tooth counts, delivering impulse energy without shifting oscillation period, and cancelling thermal drift across temperature swings. Stripped to exact algebra, those six mechanisms form reusable operators with sharp failure boundaries when their symmetry or order assumptions break.

This package certifies `240/240` public theorems in `HorologyOperators.lean` (`144` domain theorems across six operator families plus `96` axiom-free arithmetic and reflective polynomial-ring core theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Breguet Tourbillon / Karussel Cyclic Orbit Averaging:** Exact cancellation of non-resonant directional harmonics over $N$-point cyclic orbits, alongside explicit resonance retention at $k = mN$ and $2N$-step rescue.
- **Stern-Brocot Mediant & Unimodular `SL(2, Z)` Gear Trains:** Exact determinant-1 mediant invariants, monotonicity, and rational approximation certificates for finite-tooth gear cascades.
- **Willis Epicyclic Differential & Multi-Wheel CRT:** Exact planetary velocity-ratio identities and coprime modular cycle composition.
- **Airy's Escapement Phase-Symmetry Theorem:** Exact zero period drift for impulses symmetric about equilibrium, contrasted with signed early/late off-phase drift obstructions.
- **Fusee Equalization & Harrison Gridiron Nullspace + Quadratic MTE:** Inverse-lever torque equalization, 2-material linear thermal nullspace cancellation, the strictly positive quadratic Middle Temperature Error obstruction over wide temperature ranges, and 3-material Cramer annihilation of both linear and quadratic drift.
- **Euler Involute Contact, Huygens Isochronism & Linear Intertwiner Bridge:** Base-radius velocity-ratio invariance under centre-distance perturbation, cycloidal vs. circular-pendulum cubic softening, and linear intertwiner ($PA = BP$) kernel/eigenspace preservation.

## Scope Boundaries

- Lean verifies the exact integer/rational algebraic identities, inequalities, and constructive counterexamples (`240/240 []`).
- Companion exact-`Q` and floating-point transfer benchmarks (including the honest finding that 2-material Steel/Brass gridiron hits an exact `2240/51 = 43.92x` quadratic MTE ceiling over `[-20, +40] K`) live outside the kernel.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package horology-operators-v1-lean --build
```
