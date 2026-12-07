# `GwPcwscCocycle` (Pure-`Init` Lean `4.36.0`)

Standalone Pure-`Init` Lean `4.36.0` theorem library (`packages = []`, zero Mathlib, zero `sorry`, literal `[]` axiom set on all `198` public theorems) for `EXP-GW-PCWSC-JLENS-COCYCLE-V1`.

## What is proved

1. **Unit-Sphere (`Caelis`) Householder Swap Gate & Oblique Swap Blow-Up (`A1`):**
   - Arbitrary-dimension scaled Householder reflection $H_u(h) = \|u\|^2 h - 2\langle u, h\rangle u$ is symmetric, involutive ($H_u^2 = \|u\|^4 I$), isometric ($\|H_u(h)\|^2 = \|u\|^4 \|h\|^2$), and swaps $v_s \leftrightarrow v_t$ whenever $\|v_s\|^2 = \|v_t\|^2$.
   - Exact 2D cleared-denominator oblique swap $S_{\mathrm{obl}} = ac\,T_{s,t}$ is always a traceless involution with $\det S_{\mathrm{obl}} = -(ac)^2$, and satisfies the exact Frobenius law $\|S_{\mathrm{obl}}\|_F^2 = 2(ac)^2 + (b^2 + c^2 - a^2)^2$ — minimal and orthogonal *iff* $\|v_t\|^2 = \|v_s\|^2$.
   - Exact Pythagorean witness (`2499^2 + 100^2 = 2501^2`, $r=2$): $\|S_{\mathrm{obl}}\|_F^2 / (ac)^2 = 56375009/40000$ and perpendicular norm-squared blow-up `56215009/40000` (`37.4883x`), vs `1` exact isometry on $\mathbb{S}^{d-1}$.
2. **Arbitrary-`(d, k)` KKT Nonnegative Cone Optimality & Span Separation (`A2`):**
   - Global KKT optimality for $\min_{\beta \ge 0} \|x - V\beta\|^2$ across arbitrary dimension $d$ and ray count $k$, plus strict exact-$\mathbb{Q}$ separation witnesses ($d_{\mathrm{span}}^2 = 0$ vs $d_{\mathrm{cone}}^2 \in \{1, 9/25\}$).
3. **Simultaneous-Cotangent `56x` Blow-Up vs Exact 2D Causal-Triangle Midpoint Quadrature (`A3`):**
   - Induction over all $M \in \mathbb{N}$ proving $2 \cdot \mathrm{causalPairs}(M) = M(M+1)$ (`56x` blow-up at $M=111$), and exact zero-discretization-error midpoint quadrature ($w_{\mathrm{diag}} = 1/M^2$, $w_{\mathrm{off}} = 2/M^2$) integrating every affine field $c_0 + c_1 u + c_2 v$ on $\{0 \le u \le v \le 1\}$ identically for all $M \ge 1$.
4. **Platonic Jacobian Groupoid Cocycle & Two-Sided Bilinear Kronecker Risk:**
   - Arbitrary-dimension transitive cocycle closure $J_\ell^{(C)} = P_{CA}^{(L)} J_\ell^{(A)} (P_{CA}^{(\ell)})^{-1}$ and contravariant unembedding readout invariance $W_U^{(B)} J_\ell^{(B)} (P_{BA}^{(\ell)} h) = W_U^{(A)} J_\ell^{(A)} h$.
   - Universal bilinear Kronecker risk identity $\sum_{n=0}^{N-1} \|A \Delta W h_n\|^2 = \operatorname{tr}((A^\top A) \Delta W G_H \Delta W^\top)$ and constructive cross-subspace nuisance-leakage obstruction explaining why right-only input Gram weighting fails while two-sided left-frame workspace decoupling cures leakage.

## Replay

```bash
lake build GwPcwscCocycle VerifyAxioms
lake env lean VerifyAxioms.lean
LEAN_PATH="$(lake env printenv LEAN_PATH)" leanchecker --fresh GwPcwscCocycle
```
