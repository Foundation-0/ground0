<!-- SPDX-License-Identifier: Apache-2.0 -->
# Carry Walls by Prime, the Disphenoid Phase Boundary, and Three Wells on Unit-Charge Pentagons

Three independent results with one exact verifier. For the carry sums $V(N,m,s)$ at $m=p^h-1$, the primes $3,5,11,13,19,23$ are walls, while $7$ has exactly the exceptional steps $s=4,5,6$ and $17$ the steps $9$ through $16$. An equal-charge disphenoid holds its central minimum exactly above $\alpha_{\mathrm{crit}}=\max(H,2/H-1)$, $H=h^2$, and a pyramid is isotropic on the curve $2Ht^2+3t=1$. Five **unit** charges at $(3,0),(2,\pm4),(-2,\pm2)$ have at least three strict Coulomb minima.

**Originating public study (merged):** [`Foundation-0/math0#140`](https://github.com/Foundation-0/math0/pull/140), merged as [`d3f7a644b668e11f0db31276a99ee0fef39b4544`](https://github.com/Foundation-0/math0/commit/d3f7a644b668e11f0db31276a99ee0fef39b4544) ([`studies/convex-pentagons-disphenoid-carry-walls/`](https://github.com/Foundation-0/math0/tree/d3f7a644b668e11f0db31276a99ee0fef39b4544/studies/convex-pentagons-disphenoid-carry-walls)).

## Where the carry sum vanishes

For an odd prime $p$, $s\ge3$ and $m\ge0$ put

$$V(N,m,s)=\sum_{j=0}^N(-4)^{N-j}\binom Nj\binom{2j}j\binom{mN+sj}{sj},\qquad\Delta=V(p,m,s)-V(1,m,s).$$

With $n=(p-1)/2$, $c_j=\lfloor sj/p\rfloor$ and $w_j=\binom{2j}j/(j4^{j-1})$, the exact first-digit test at every height $h\ge1$ for $m=p^h-1$ is

$$\Delta/p\equiv-\sum_{1\le j\le n,\ p^h\nmid c_j}w_j\pmod p.$$

Once $p^h>\lfloor s(p-1)/(2p)\rfloor$ this becomes a finite criterion: with the Fermat quotient $q=(2^{p-1}-1)/p$, the digit is $\sum_{j=1}^{\lfloor(p-1)/s\rfloor}w_j-8q\pmod p$. A prime is a wall for every eligible step precisely when no attainable prefix of the $w_j$ equals $8q$ modulo $p$.

| $p$ | $8q\bmod p$ | Exceptional steps | Exact $v_p(\Delta)$ there |
|---|---|---|---|
| 3, 5, 11, 13, 19, 23 | 2, 4, 7, 11, 5, 21 | none | — |
| 7 | 2 | 4, 5, 6 | 3, 2, 2 |
| 17 | 2 | 9 through 16 | $\min(h+1,4)$ at step 10, otherwise 2 |

The exact orders come from the lower Newton polygon of $\Delta(X-1)$: on these rows only the first two coefficients survive at $X=0$, and with $(a,b)=(v_p(d_0),v_p(d_1))$ the order is $\min(a,b+h)$. Step 10 at 17 is the one row with $(a,b)=(4,1)$; step 4 at 7 has $(3,2)$, the uniform cancellation already known. Separately, at $m=1$ direct integer summation gives $\Delta/557^2\equiv239\pmod{557}$ at $(s,p)=(7,557)$ and $\Delta/1031^2\equiv238\pmod{1031}$ at $(6,1031)$, each of order exactly two. Those two are local first differences, not walls.

## When a simplex loses its minimum

At an equilibrium with $\mu_i=w_i/\sum w_j$ and $S=\sum_i\mu_iv_iv_i^T/R_i$, the Hessian is proportional to $sS-I$, so the threshold is $1/\lambda_{\min}(S)-2$.

**Isotropic pyramid.** A regular triangular base of circumradius one with apex at height $h$ over its centre, balanced at axial barycentric $t$, is isotropic exactly when

$$2Ht^2+3t=1,\qquad t=\frac{2}{3+\sqrt{9+8H}}.$$

**Equal charges.**

| | $0<H\le1$ | $H\ge1$ | Corner exponent |
|---|---|---|---|
| Disphenoid $(x,y,hxy)$, $x,y=\pm1$ | $2/H-1$ | $H$ | 1 |
| Cyclic 4-simplex $(\cos\theta,\sin\theta,h\cos2\theta,h\sin2\theta)$ | $2/H$ | $2H$ | 2 |

These are physical thresholds: a unique local minimum exists exactly above them. At the corner $H=1$ the least-curved subspace switches and every eigenvalue equals $1/D$. Uniqueness uses $J_0(\log(M/J_0))''=2|w|^2-(1-r)w^TS^{-1}w$ on barycentric chords together with a four-term sum of squares that forces $M^{(4)}<0$, so a minimum and a distinct symmetry image cannot coexist.

## Three wells on unit-charge pentagons

| $\alpha$ | $(a,b,c,d,e)$ | Weights |
|---|---|---|
| 1 | 213, 169, 145, 0, 111 | 3, 1, 4 |
| 2 | 124, 117, 64, 0, 63 | 2, 1, 6 |
| 1/10 | 22, 9, 22, −14, 13 | 1, 1, 1 |
| 1/4 | 25, 12, 28, −15, 16 | 1, 1, 1 |
| 1/2 | 10, 6, 13, −6, 7 | 1, 1, 1 |
| 1 | 3, 2, 4, −2, 2 | 1, 1, 1 |
| 2 | 5, 4, 8, −3, 4 | 1, 1, 1 |
| 4, 10 | 22, 21, 38, −11, 19 | 1, 1, 1 |

Sites are the tip $(a,0)$ and pairs $(b,\pm c),(d,\pm e)$; weights are per vertex in that order. Each of the three squares of coordinate radius $10^{-6}$ contains one strict minimum **throughout** $[\alpha-2^{-41},\alpha+2^{-41}]$, by a rational Krawczyk test with every directed edge checked. For every sufficiently small $\alpha>0$ there is a strictly convex integer pentagon with unit charges and three nondegenerate minima: moving the five vertices prescribes a quartic $P$, and the three attracting fixed points of $Z\mapsto\overline{P(Z)}$ at $0,1\pm2i$ survive. With four sites the corresponding polynomial is cubic, which gives at most two wells in this limit. Every **fixed** row loses all of its minima before $\alpha$ reaches zero.

## Trifference distance rows

For a trifferent code of size $M$ and $b_i=2^{-d_i}$ in increasing order of distance from a fixed word, the sharp prefix bounds are $\sum_{i\le k}b_i\le1-2^{-k}$ for $k<M-1$ and $\sum_ib_i\le1$. One code attains all of them at once, with distances $1,2,\ldots,M-3,M-2,M-2$, so it is a simultaneous extremiser for **every increasing convex cost** (weak majorisation). The scalar row bound satisfies $r_3=2\rho$, $r_M=\rho(1+r_{M-1})$; at $\rho=1/3$, $r_4=5/9$ and $2(1+r_4)=28/9$, and the asymptotic fourth-moment constant is $(1+t)/t+o(1)$, which is $3+o(1)$ at $t=1/2$. The sharper $55/18$ and $5/2+o(1)$ are in [`cerny-connected-swap-and-trifference-lp`](../cerny-connected-swap-and-trifference-lp/README.md).

## Scope

The limiting, symmetry, Newton-polygon and projection arguments are proofs on paper in the originating study; the verifier checks the interval inclusions, the limiting quartic, the polynomial identities on grids exceeding their degrees, the carry and valuation tables, all admissible dyadic rows of two through eight entries, and extremal codes of sizes three through twenty. A fixed universal pentagon for all small $\alpha$, the unrestricted four-site question, and continuation between the two certified intervals of the last pentagon row are open.

The pentagon table, the simplex thresholds and the carry orders are self-contained. The equal-charge small-exponent construction uses the five-site construction of `math0#137` (pinned upstream at `e0c88edb`, unchanged at that PR's head), and the distance-row recurrence is re-derived here while the stronger component bound at $t=1/2$ is credited to `math0#139`; see [`riesz-tao-transcendental-folds-convex-polygons`](../riesz-tao-transcendental-folds-convex-polygons/README.md) and [`cerny-connected-swap-and-trifference-lp`](../cerny-connected-swap-and-trifference-lp/README.md).

## Verification

Standard-library Python only, Python 3.11 or later. The verifier rewrites `CERT.json` beside itself byte for byte.

```bash
cd theorems/carry-walls-disphenoid-thresholds-unit-pentagons
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_study.py   # PASS CERT.json 61c45807...
done
sha256sum -c SHA256SUMS
```

`CERT.json` SHA-256: `61c4580761a858bf1546f0f754b3731f425581a678db7b653972a97c76022d33`. Both files are byte-identical to the merged `math0` study above (its tree equals the reviewed head `f13f0092`).
