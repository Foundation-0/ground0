<!-- SPDX-License-Identifier: Apache-2.0 -->
# Tropical label stability, ternary probes, reflected compounds and reset words

A line can still win somewhere after rounding and lose at the input where we needed it. Likewise, a ternary coordinate that separates one triple can fail on the next. The order in which the perturbation, input and probe are chosen determines what the certificate guarantees.

**Originating public study (open)** [`Foundation-0/f0#98`](https://github.com/Foundation-0/f0/pull/98) at [`166387060fbfe18b7746fb4ad7edfb39f1373ecc`](https://github.com/Foundation-0/f0/commit/166387060fbfe18b7746fb4ad7edfb39f1373ecc) ([`studies/tropical-ternary-cerny-ml-bounds/`](https://github.com/Foundation-0/f0/tree/166387060fbfe18b7746fb4ad7edfb39f1373ecc/studies/tropical-ternary-cerny-ml-bounds)). The arguments are in [`PROOFS.md`](https://github.com/Foundation-0/f0/blob/166387060fbfe18b7746fb4ad7edfb39f1373ecc/studies/tropical-ternary-cerny-ml-bounds/PROOFS.md).

## Labels and probes

For the upper envelope of affine functions on a line, write $p_j=(a_j,b_j)$ for the slope and intercept. A strict winner somewhere corresponds to an exposed upper vertex with a unique label. With at least one rival, the smallest independent common box radius allowing deletion is

$$
\delta_j=\tfrac12\operatorname{dist}_\infty\left(p_j,\operatorname{conv}\{p_i:i\ne j\}+\{(0,t):t\le0\}\right).
$$

The factor of two comes from moving the chosen point and its rivals towards each other. At equality one can lose strict exposure. This Newton polygon test assumes a convex upper envelope. A downward kink escapes it.

For ternary words $u,v,w$ the number of coordinates that distinguish all three is

$$
R=\tfrac14\sum_i[(u_i-v_i)(v_i-w_i)(w_i-u_i)]^2.
$$

A nonzero summand contributes one after division. An adaptive one-coordinate probe works for every known triple exactly when the book is trifferent. The triples `000 012 021` and `000 012 102` have equal Gram matrices but only the first separates. See the [independent certificate for the known value $T(8)=20$](../trifferent-codes-t8-equals-20/README.md).

## Two variance calculations

Let $A$ be doubly stochastic of order $n\ge3$, $J_{ij}=1/n$, $0\le t\le1/2$ and $T=J-t(A-J)$ entrywise nonnegative. For the matrix $P(A)$ of two-by-two permanents on unordered pairs, let $V$ be the population variance of its combined row and column sums. The [reflected compound bound](../three-distance-gaps-permanental-compounds-grid-covers/README.md) improves to

$$
\lVert P(A)\rVert_2-\lVert P(T)\rVert_2
\ge\frac{(1-t^2)\lVert A-J\rVert_F^2}{n(n-1)}+\frac{2247}{6400}V .
$$

For a vector $x$ and diagonal signs $D$, the least coordinate variance of $Dx$ is the variance of the magnitudes. For normalised Walsh $H_d$ at a power of two and independent fair signs, the fourth moment instead gives
$\mathbb E_D\operatorname{Var}_i((H_dDx)_i^2)=2(\lVert x\rVert_2^4-\lVert x\rVert_4^4)/d^2$.
A spike becomes flat while a flat nonzero magnitude vector gains dispersion in expectation for $d>1$.

## Finite controllers

For edge swaps of a connected graph and a single merge $u\to w$, the [shortest reset length](../cerny-connected-swap-and-trifference-lp/README.md) is $n-1+\sum_x d(x,u)-d(w,u)$. Capped age needs $n-1$ advances. The cyclic Černý family with the single merge $n-1\to0$ has exact length $(n-1)^2$. These results require the stated complete finite state and alphabet. A general attention or cache eviction horizon does not follow.

## Verification

Standard-library Python 3.12. The exact counts include 2,255 polygon, 4,464 ternary, 920 compound, 28,044 sign and 335 reset checks. There are 16 rejected claims and 13 source mutations. The paired experiments are synthetic. The verifier and certificate are byte-identical to the pinned study.

```bash
cd theorems/tropical-ternary-cerny-ml-bounds
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_bounds.py
  sha256sum -c SHA256SUMS
done
python3 -I -B test_mutants.py
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`BOUNDS_CERT.json`](BOUNDS_CERT.json) | `7c10b526ac2b2443cdcb6e7fd016b286c6eee9a19c47847e4ffdd7f4144389b6` |
