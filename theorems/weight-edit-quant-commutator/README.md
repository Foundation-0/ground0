<!-- SPDX-License-Identifier: Apache-2.0 -->
# Does adding weight edits commute with rounding?

Let $u=1/32$. Store $(1,0)$ and $(0,u)$ separately on symmetric INT4 grids scaled to their respective peaks. Both vectors survive. Add them first and $u$ disappears. Now try $(1,u)$ and $(u,1)$. Rounding each vector erases both small entries, whereas the sum has equal coordinates and survives intact.

**Originating public study (open)** [`Foundation-0/f0#103`](https://github.com/Foundation-0/f0/pull/103) at [`1418cfe6ee51330fadfc908fa4c46dc5d78ebcaf`](https://github.com/Foundation-0/f0/commit/1418cfe6ee51330fadfc908fa4c46dc5d78ebcaf).

## Which error matters?

For edits $D_i$ and metrics $L,G$, the Gram matrix $M_{ij}=\operatorname{tr}(L D_i G D_j^\top)$ gives the energy $\alpha^\top M\alpha$ of their linear combination. For $k$ unit edits with off-diagonal magnitudes at most $\varepsilon$, the spectrum lies in $[1-d,1+d]$ where $d=(k-1)\varepsilon<1$. For two edits the condition number can reach $(1+d)/(1-d)$, giving the $\sqrt{2}$ boundary at $3-2\sqrt{2}$.

With a protected subspace $XU=0$, minimising the free coordinates in a block quadratic gives $y^\top(C-B^\top A^{-1}B)y$. Freezing those coordinates instead costs an extra $\lVert A^{-1}By\rVert_A^2$. The right-metric and Euclidean losses $49/5$ and $14$ differ by $21/5$. Across 24 synthetic seeds the Schur choice beat the Euclidean one 23 times with matched metrics and lost all 24 comparisons when reversed.

For independent dropping with rescaling, a drop probability $p$ adds $p/(1-p)$ times the sum of the diagonal energies. At $p=1/3$ the 256-mask example gives $180+184/2=272$. The half gaps on the specified INT2, INT3, INT4 and FP4 grids are $1/2,1/6,1/14,1/6$.

## Reusing the same edit

The first variation of a power in direction $E$ is $D_T(E)=\sum_{j=0}^{T-1}W^j E W^{T-1-j}$. For $W=I+2e_{12}$, the two initially orthogonal directions $e_{12}$ and $e_{21}$ acquire a cross Gram entry $4T\binom{T}{3}$ because terms with the shear on both sides of $e_{21}$ contribute along $e_{12}$.

## Exact operators (open)

- [`Moissanite-Labs/transverse-interp#29`](https://github.com/Moissanite-Labs/transverse-interp/pull/29) at [`95add54f10d40313fd905c97a3f63cb8b5d89282`](https://github.com/Moissanite-Labs/transverse-interp/commit/95add54f10d40313fd905c97a3f63cb8b5d89282). The `exact_stability/` toolkit passed 44 tests across six law classes. Its verifier covers five families.
- [`Moissanite-Labs/transverse-interp#30`](https://github.com/Moissanite-Labs/transverse-interp/pull/30) at [`da384a7439935cf6504edc389ee51f864f652db5`](https://github.com/Moissanite-Labs/transverse-interp/commit/da384a7439935cf6504edc389ee51f864f652db5). The adapter guards reproduce the rounding reversals and cross Gram entry. They also check an expected loss of 272 over 256 masks and carry widths of 10 and 9 bits for full and symmetric ranges. The suite passed 44 tests and 85 self-checks.

## Verification

The [local checker](verify.py) compares maximum coordinate errors in separate and fused storage, including alternating signs for which the separate error grows as $ku$ for even $k$. It computes the cross Gram entry directly for depths 1 through 12.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/weight-edit-quant-commutator
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `7716f56e32618792fe94f357141c387808a94b8a9402f4000265e51c6ea4bc7a` |
| Originating study | `9e759b7a1df7fa3c7fb0e374bcda11a59142c32f20d2803dd61337fa62630c4b` |
