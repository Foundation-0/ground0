<!-- SPDX-License-Identifier: Apache-2.0 -->
# Platonic Gauge Bridge (`PlatonicGaugeBridge`, Pure-`Init` Lean `4.36.0`)

Two independently trained models solving the same underlying task can agree on every output while wearing completely different internal coordinates, because any invertible change of basis $P \in \mathrm{GL}_r(\mathbb{Q})$ leaves a factored map $B A = (B P^{-1})(P A)$ intact. Checking whether two models share a common representation therefore requires distinguishing genuine gauge-equivariant core structure from nuisance projections and constant activation sinks that inflate raw cosine similarity.

This package certifies `229/229` public theorems in `PlatonicGaugeBridge.lean` (`0` private theorems), every one depending on zero axioms (`[]` literal).

## What the Lean Kernel Certifies

- **Exact Algebraic Platonic Key & Groupoid Cocycle (`GL_r(Q)`):** General-dimension unit-inverse and scaled-rational ($s_1, s_2 > 0$) theorems showing that $P = L_2 B_1$ with explicit inverse $P^{-1} = L_1 B_2$ uniquely intertwines $A_2 = P A_1$ and $B_2 = B_1 P^{-1}$, satisfies the three-model cocycle $P_{32} P_{21} = P_{31}$, and admits concrete non-unimodular ($\det P = 5$) witnesses.
- **Orthogonal Core-vs-Nuisance Gauge Decomposition & Converse Obstructions:** Direct-sum projectors, Pythagorean energy split $\|h\|^2 = \|P_{\mathrm{core}} h\|^2 + \|P_{\mathrm{nuis}} h\|^2$, nuisance task invariance $B(A + N) = BA$, core key invariance under nuisance perturbations, and four constructive alignment-failure witnesses (zero uncentred inner product, $-16$ sign-flip, unbounded negative drift, and a $+19{,}998$ massive-activation constant sink masking a $-2$ centred/core inner product).
- **Scaled-Orthogonal / `Had163` Invariance & `G_dual` Dominance:** Preservation of inner products, Frobenius norms, $\cos^2$, key conjugation, and linear $R^2$ under scaled-orthogonal gauge transforms; exact Sloane Hall Class-III `Had163` orthogonality ($H H^\top = H^\top H = 16 I_{16}$, $H \neq H^\top$), exact $16\times$ one-sparse $L_\infty^2/L_2^2$ dispersion ($1 \to 1/16$), three-sparse Cauchy bound ($\le 3/16$), and Dual-Gram $G_{\mathrm{dual}} = G_{\mathrm{benign}} + \lambda G_{\mathrm{math}}$ positive-semidefinite dominance and `Had163` invariance.

## Scope Boundaries

- Lean verifies the exact algebraic intertwiner, orthogonal-decomposition, Hadamard dispersion, and Dual-Gram inequalities (`229/229 []`).
- Empirical cross-family probes (`google/gemma-4-E2B-it <-> Qwen/Qwen3.5-9B`, including the honest falsification of strict synthetic nuisance separation under Grassmannian subspace overlap $R^2 \approx 24/32 = 0.75$) live outside the kernel in the companion empirical benchmark suite.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package platonic-wsp-interp-lean --build
```
