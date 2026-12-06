<!-- SPDX-License-Identifier: Apache-2.0 -->
# `Caelis-NeDO` $SO(3)$-Equivariant Preconditioner (`NedoCaelisPrecond`, Pure-`Init` Lean `4.36.0`)

A shared-$r_k$ secant preconditioner cancels the global residual scale identically across $10^{12}\times$ stiffness rescaling, and a 1-hop graph smoother lifts soft-mode energy removal over diagonal Jacobi—an insight cleanly attributed to NeDO (*Neural Deformable Optimizer*, Jingyu Zhou et al., `Apache-2.0`; this formalization is written completely clean-room with zero upstream source copied). Yet any Cartesian implementation breaks $SO(3)$ rotational equivariance through coordinate-wise soft-clipping and axis-aligned scaling, and a single global `free_rms` couples unrelated disconnected bodies under local stiffness spikes.

This package certifies `158/158` public theorems in `NedoCaelisPrecond.lean` (`0` private theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Axiom-Free Integer Ring & Reflected Multivariate Polynomial Normalizer (`ZDiff`, `PExpr`, `Poly`):** Structural insertion-sorted monomial and polynomial normalization over `Int` proved sound with zero axioms (`[]`), powering exact polynomial identities with zero `propext`, zero `Quot.sound`, and zero `Classical.choice`.
- **Abstract `IsScaledSO3` & Parametric Euler–Rodrigues Quaternions (`rotQ`):** Universal 3D dot-product, squared-norm, and triple-product invariance (`det3 (A * B) = det3 A * det3 B` via trilinear alternating row expansion) for any $R$ satisfying $R^\top R = R R^\top = s^2 I_3$ and $\det R = s^3$, populated constructively by the 4-parameter integer Euler–Rodrigues quaternion family `rotQ a b c d` for all $a, b, c, d \in \mathbb{Z}$.
- **3-Body `Caelis` Cayley Triangle Gram Invariants (`cayleyGram3`):** Exact 3D matrix identity `cayleyGram3 u v w = (u · (v × w))^2` (via $G = M^\top M$), unconditional non-negativity (`0 ≤ cayleyGram3 u v w`), exact $SO(3)$ invariance (`s^6` scaling matching $\|Ru\|^2\|Rv\|^2\|Rw\|^2$), Schur-complement identity, coplanar vanishing, and an explicit proof (`cayleyGram3_triangle_loop_zero`) that closed triangle edge loops are identically coplanar—establishing why 3D gating must operate on non-coplanar vertex-star wedges.
- **Exact $SO(3)$-Equivariant 1-Hop SPD Preconditioner & Universal Finite-Graph Lifting:** Symmetry, positive-semidefiniteness (via Lagrange's 3D identity), zero-gradient equilibrium preservation (`edgeBlock α β e 0 = 0`), and exact $SO(3)$ equivariance & quadratic-form invariance of the spherical-frame edge block $B_e = \alpha e e^\top + \beta(\|e\|^2 I_3 - e e^\top)$; exact edge-wise sum-of-squares decomposition proving strict positive-definiteness (`0 < quad`) of the 1-hop operator $D + A_\omega$ for all per-edge $\omega_{ij} \in [0, W]$ (including free-pinned boundary edges), lifted by induction to arbitrary finite edge lists (`graphTotalQuad1Hop_strict_pos`, `graphTotalQuad1Hop_isScaledSO3_invariance`, and `congruence_spd_transfer`).
- **Shared-$r_k$ & Rayleigh Secant 0-Homogeneity, Cross-Component Decoupling & Cartesian Separation:** Cleared-denominator exact scale cancellation in shared-$r_k$ and Rayleigh-calibrated secant steps, exact $SO(3)$ invariance of the Rayleigh scalar, exact zero-leakage per-component RMS invariance under spikes on disjoint components (contrasted with the `100000099 / 100 > 1000^2` global `free_rms` witness), and a constructive Pythagorean `(3, 4, 5)` rotation witness (`rot345 = rotQ 2 0 0 1`, `s = 5`) separating broken coordinate-wise box clamping from exact radial equivariance.

## Scope Boundaries

- Lean certifies all exact algebraic identities, inequalities, universal finite-graph SPD and $SO(3)$ equivariance theorems, and constructive separation witnesses (`158/158 []`).
- Floating-point Haar $SO(3)$ sweeps (`128` rotations, `8.1e-16` max error vs `57.0%` Cartesian), multi-seed anisotropic PCG benchmarks, `tanh` radial soft-clipping, and exponential velocity damping live outside the kernel in [`aska-physical/optifab#30`](https://github.com/aska-physical/optifab/pull/30).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package nedo-caelis-precond-v1-lean --build
```
