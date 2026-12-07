<!-- SPDX-License-Identifier: Apache-2.0 -->
# Math-to-Stat Weight-Space Compilation (`MathToStatCompiler`, Pure-`Init` Lean `4.36.0`)

Turning a formal mathematical invariant into a statistical weight-space edit looks straightforward on paper, until finite calibration samples and non-orthogonal feature geometry collide. If the target direction overlaps the benign subspace, exact nullspace projection attenuates the edit; if the calibration sample count falls below the subspace rank, empirical covariance becomes singular and overfits the calibration span unless shrinkage is applied.

This package certifies `292/292` public theorems in `MathToStatCompiler.lean`, every one depending on zero axioms (`[]` literal) with zero Mathlib and zero external Lake packages.

## What the Lean Kernel Certifies

- **Constructive Arbitrary-Dimension Algebra (`IVec n`, `Mat m n`, exact `Q`):** Zero-quotient rational pairs, recursive-tuple inner products, matrix algebra, Gram positive semidefiniteness, and generalized ridge positive definiteness.
- **Gauge-Aligned Nullspace Compilation & Overlap Obstruction:** Exact invariance of benign readouts when the gauge-aligned nullspace condition holds, paired with constructive obstructions quantifying loss when target and benign eigenspaces overlap.
- **Closed-Form Verifier-Covariance Optimality (`Delta W*`):** Exact first-order optimality and quadratic-objective dominance of the closed-form ridge/verifier-covariance update over sub-optimal perturbations.
- **Fraction-Free `N_cal < r` Rank Obstruction & Recovery:** Constructive integer-matrix rank witness proving that under-determined calibration (`N_cal < r`) leaves a non-trivial blind-spot kernel that cannot be separated without full rank or shrinkage, together with exact recovery once full rank holds.

## Scope Boundaries

- Lean verifies the exact finite-dimensional algebraic, quadratic-form, and fraction-free rank theorems (`292/292 []`).
- Companion empirical probes (synthetic Gaussian splits and an initial Stage-1 CPU baseline on a small 0.5B model before scaling to modern frontier bases) sit outside the kernel; they confirm exact gauge-aligned invariance and the rank law while showing margin-only rather than pass-rate gains on the small 0.5B probe.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package math2stat-wsp-v1-lean --build
```
