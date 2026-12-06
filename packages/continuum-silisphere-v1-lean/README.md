<!-- SPDX-License-Identifier: Apache-2.0 -->
# Extranumeric `Continuum-SiliSphere` Foundations (`ContinuumExtranumeric`, Pure-`Init` Lean `4.36.0`)

Tokenizing numbers into radix strings or binning continuous quantities onto fixed grids hard-wires representation artifacts directly into a model's input space: change the base, rescale the coordinate system, or apply a monotone warp, and the same underlying relationship fractures across incompatible buckets. If representation invariance is instead built into a gauge-quotient lift on the hypersphere, those coordinate changes act as trivial gauge orbits rather than distribution shifts.

This package certifies `203/203` public theorems in `ContinuumExtranumeric.lean`, every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Gauge-Group Actions & Quotient Universality:** `GaugeAction`, `SameOrbit`, `IsGaugeQuotient`, constructive quotient universality (`quotient_universality_constructive`), Reynolds involution invariance, sign-gauge actions, and signed-triangle switching actions.
- **Discrete-Tokenization & Fixed-Grid Aliasing Obstructions:** Constructive radix-slicing aliasing dichotomies across bases `{3, 7, 13}`, collapse forced by zero-drift radix maps, fixed-grid scale and ratio obstructions, monotone-warp invariance failure, and finite token-bucket aliasing.
- **`SiliSphere` Core & Continuum Relational Lifts:** Exact rational `Cayley-2D`, `Cayley-SU(2)`, and arbitrary-dimension cleared-denominator implicit-midpoint / rank-1 Woodbury Cayley norm-squared conservation; scaled orthogonality of `Had4` and `Had16` with `16x` 1-sparse spike dispersion; injective coincidence, affine cross-ratio, monotone strict-order, and switching-invariant signed-cycle lifts with non-orbit separation witnesses.
- **Multi-Layer `PC-WSC` Compatibility:** Preservation of benign nullspaces and dual-Gram quadratics under `Had16` and scaled-orthogonal transforms, plus depth-$L$ telescopic drift bounds, zero orbit drift, and hypersphere norm-squared conservation.

## Scope Boundaries

- Lean certifies the exact integer/rational gauge, aliasing, Cayley, Hadamard, and multi-layer algebraic invariants (`203/203 []`).
- Companion PyTorch POC training and held-out gauge-shift evaluations live outside the kernel; notably, a 2-layer pairwise relational architecture still hits an expressivity wall on held-out 3-way associativity (`E1`) even at near-zero orbit drift, which is an architectural depth/arity boundary rather than a gauge-leakage failure.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package continuum-silisphere-v1-lean --build
```
