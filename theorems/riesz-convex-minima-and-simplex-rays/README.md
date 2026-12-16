<!-- SPDX-License-Identifier: Apache-2.0 -->
# Three Wells on Four Convex Sites, the Triangle Caustic at Every Exponent, and Regular-Simplex Rays

Four positive Riesz charges at the vertices of a strictly convex quadrilateral can hold three strict local minima, so $M_2^{\mathrm{convex}}(4)\ge3$. The lowest certified exponent is $\alpha_*=12484029160831/2^{40}=11.3541583785545\ldots$, and because the feasible set is open no least exponent is attained. In a triangle the physical critical curve is one smooth oval for every $\alpha>0$, with no physical cusps and exactly three ordinary cusps in its charge image. On a regular $D$-simplex with equal charges every equilibrium lies on a face ray, and every ray is classified.

**Originating public study (merged):** [`Foundation-0/math0#134`](https://github.com/Foundation-0/math0/pull/134), merged as [`e2bb68ea9f9186f1e793ad1e0b410763925ac9e4`](https://github.com/Foundation-0/math0/commit/e2bb68ea9f9186f1e793ad1e0b410763925ac9e4) ([`studies/riesz-simplex-open-questions/`](https://github.com/Foundation-0/math0/tree/e2bb68ea9f9186f1e793ad1e0b410763925ac9e4/studies/riesz-simplex-open-questions)). The prior-art credit below is in the follow-up [`Foundation-0/math0#138`](https://github.com/Foundation-0/math0/pull/138), merged as [`545e6bc79a369773732a40c9eaddbdc237f7aa54`](https://github.com/Foundation-0/math0/commit/545e6bc79a369773732a40c9eaddbdc237f7aa54). The source paper is Moran and Cordella, [arXiv:2612.22234](https://arxiv.org/abs/2612.22234).

Write $U_\alpha(p)=\sum_i q_i|p-a_i|^{-\alpha}$ with positive charges, $s=\alpha+2=2d$ and $r=1-1/d$. This is the **distance** exponent, twice the power on squared distance used in the paper.

## Prior work at Coulomb

At $\alpha=1$ the triangle result is already proved, twice. [Kintali, *A Sharp Maxwell Bound for Three Point Charges*](https://shivakintali.github.io/papers/Maxwell3.pdf) (1 August 2026) proves it by hand, and [Besevic, hexagon:2612.01132v2](https://hexagonmath.org/pdf/2612.01132v2) (10 December 2026, [doi:10.5281/zenodo.25069237](https://doi.org/10.5281/zenodo.25069237)) proves it with interval certification. Kintali's shape function $\Xi$ is our $Z$, his fold $|\Xi|=1/3$ is our $|Z|=r$ at $r=1/3$, and Besevic's Theorem 3.1 is our determinant identity at $d=3/2$. Moran and Cordella already bound three positive Riesz charges by four equilibria at every exponent, so the triangle statement here concerns the geometry of the caustic, not a count.

What the triangle section adds is every other exponent, where the cusp count needs the sign of the power mean's fourth derivative for all $r\in(0,1)$, a one-line orientation identity in place of Kintali's degree-11 polynomial, and the incentre as the unique zero of $Z$. Neither paper treats strict minima at convex sites or the regular simplex.

## T1 · Strictly convex quadrilaterals

Order the sites counterclockwise as $(1,0),(0,T),(-1,0),(0,-B)$.

| $\alpha$ | $T,B$ | Charges in cyclic order | Certificate |
|---|---|---|---|
| 20 | 7, 9 | $1,10^{14},1,10^{19}$ | 3 minima, 6 saddles, rational Krawczyk $K<10^{-5}$ |
| 30 | 5, 5 | $1,10^{13},1,10^{20}$ | same |
| 50 | 3, 3 | $10,1,10,10^{23}$ | same |
| 12 | 7, 40 | $1,2263557000,1,197560550000000000000$ | 3 minima, boxes of radius $10^{-14}$ |
| $\alpha_*$ | $6.180061949782806$, $10^{15}$ | exact rationals in the certificate | 3 minima, boxes of radius $10^{-40}$ |

Each box is checked against all four directed edges, so every certified minimum is strictly inside the hull. The nine degrees in the first three rows add to $3-6=-3$, the budget for four planar poles. Small changes of positions, charges and exponent preserve the wells, which makes the feasible set $E$ open; with Sard's theorem the minima can be taken strict, so $\inf E<\alpha_*$ is not attained. Whether $\inf E=0$, whether $E$ is an interval and whether $1\in E$ all remain open. We have no certificate at $\alpha=10,5,4,2,1,1/2$ or $1/10$, and the logarithmic limit is harmonic off the sites, so it has no strict interior minimum.

## T2 · The triangle caustic for every $\alpha>0$

Normalise the charges at an equilibrium as $q_i=\kappa\mu_iR_i^d$ with $\sum_i\mu_i=1$, write $z_i=a_i-p$ as complex numbers and put $Z=\sum_i\mu_i z_i/\bar z_i$. Then

$$\frac{\det H}{(\alpha\kappa)^2}=(d-1)^2-d^2|Z|^2,$$

and the interpolant $z_i/\bar z_i=Z+bz_i+c\bar z_i$ satisfies $|b/c|^2=1-4A^2\prod_i\mu_i/J^2<1$ by the orientation identity $[e_1,e_2,e_3]=-4[v_1,v_2][v_2,v_3][v_3,v_1]/(R_1R_2R_3)$. The physical fold $|Z|=(d-1)/d$ is therefore one smooth oval with no physical cusps. Null cubic zeros are image contacts, and the signed crossing $F_{yyyy}-3F_{xyy}^2/F_{xx}<0$ gives exactly three ordinary cusps in the projective charge image. At the incentre $S=\tfrac12I_2$ for every shape, so the gap to the critical curve is $\alpha^2/(4(\alpha+1)^2)$.

## T3 · Regular simplex with equal charges

Let $n=D+1$ vertices on circumradius $R$. The centre is a minimum iff $\alpha>D-2$, with $\lambda_{\mathrm{centre}}=\alpha qnR^{-\alpha-2}(\alpha+2-D)/D$. On the ray $p=t\sum_{i\in I}v_i$ through the centroid of a $k$-face, with $m=k+1$, $\ell=n-m$ and $0<t<1/m$, put $A=D-2\ell t+m\ell t^2$ and $B=D+2mt+m\ell t^2$. Equilibria solve

$$\left(\frac BA\right)^d=\frac{1+\ell t}{1-mt}.$$

For $m=1$ there is one root iff $s<D$. For $m\ge2$ there is one if $s>D$, and at $s=D$ one iff $2m<n$. For $2<s<D$ and $m\ge2$ there are none if $2m\ge n$, and otherwise $0,1,2$ below, at and above the fold

$$\sigma_m=\min_{0<t<1/m}\frac{2\log\bigl((1+\ell t)/(1-mt)\bigr)}{\log(B/A)},\qquad 2\le m<n/2.$$

Companions have Morse index $\ell-1$ ascending and $\ell$ descending, folds have nullity one and degree zero, and there is never a companion minimum. The flat signed index is $(-1)^{D+j}\binom Dj$ with $j=\lfloor D/2\rfloor$, and the total is $(-1)^D(1-n)$. In four dimensions at the harmonic exponent $\alpha=2$ ($s=D=4$) all ten edge rays carry companions at the real root of $9t^3-6t^2+13t-3=0$ (discriminant $-57375$), and their indices force $+6$ at the origin. At Coulomb the same simplex has only five vertex companions and a central maximum. [`riesz-tao-transcendental-folds-convex-polygons`](../riesz-tao-transcendental-folds-convex-polygons/README.md) proves every equal-weight $\sigma_m$ transcendental.

## Scope

| Claim | Status |
|---|---|
| T2 at $\alpha=1$: one smooth oval, no physical cusps, three ordinary image cusps | `N0` (Kintali; Besevic v2) |
| T2 cusp count for every $\alpha\ne1$; orientation identity; incentre as unique zero of $Z$ | `N1` |
| Determinant identity for general $d$ | `N0` at $d=3/2$ (Besevic, Theorem 3.1), `N1` otherwise |
| T1, $M_2^{\mathrm{convex}}(4)\ge3$ down to $\alpha_*$; $E$ open | `N1`; matching upper bound and $\inf E$ open |
| T3, every face ray of the equal-charge regular simplex in every dimension | `N1` |

The verifiers check rational identities, polynomial reductions and rational Krawczyk boxes. The flow, winding and all-dimension arguments are proofs on paper in the originating study. There is no Lean component.

## Verification

Python 3.12 with SymPy 1.14.0. Each verifier rewrites its certificate beside itself byte for byte.

```bash
cd theorems/riesz-convex-minima-and-simplex-rays
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_riesz_open_strike.py   # PASS | 27 quad boxes | triangle + charge cusp | simplex
  python3 $flags verify_riesz_boundary.py      # PASS | six strict minima in two kites | slope ratio | harmonic degree
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `RIESZ_OPEN_STRIKE_CERT.json` | `c21f8a92fc9686d6c6591cef80e66159699a2ce14f5103f6ba41248a2d3d05e1` |
| `RIESZ_BOUNDARY_CERT.json` | `a97a714df723fd5eda4ef0f128afd64ebf7c8ef25f1490dfa70a0e02699db010` |

All four files are byte-identical to the merged `math0` study.
