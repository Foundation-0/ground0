<!-- SPDX-License-Identifier: Apache-2.0 -->
# Each Riesz Cusp of a Triangle Belongs to One Vertex, at Every Positive Exponent

Three positive charges at the vertices of any triangle have one smooth critical oval, and its image in the plane of charge ratios has three ordinary cusps. Which vertex owns which cusp can be read off the Hessian: at the equilibrium $p$ take a unit null vector $u$, invert the three sites about $p$ and project onto $u$,

$$h_i=\frac{u\cdot(a_i-p)}{|a_i-p|^2}.$$

At a cusp the three projections are distinct, and reversing $u$ leaves the same site in the middle. That middle site labels the cusp, and **each label occurs exactly once**, for every triangle and every exponent $\alpha>0$ of $V_\alpha=\sum_iq_i|p-a_i|^{-2\alpha}$.

**Originating public study (open):** [`Foundation-0/math0#148`](https://github.com/Foundation-0/math0/pull/148) at [`3c82a4dc2716dbb2bd12fdc715520fd9b61d5485`](https://github.com/Foundation-0/math0/commit/3c82a4dc2716dbb2bd12fdc715520fd9b61d5485) ([`studies/triangle_caustic_classification/`](https://github.com/Foundation-0/math0/tree/3c82a4dc2716dbb2bd12fdc715520fd9b61d5485/studies/triangle_caustic_classification)). The count of three cusps is from the earlier Riesz study preserved in [`riesz-convex-minima-and-simplex-rays`](../riesz-convex-minima-and-simplex-rays/README.md); the source paper is Moran and Cordella, [arXiv:2612.22234](https://arxiv.org/abs/2612.22234), with the Coulomb case also in Kintali and in Besevic v2.

**Status: PROVED** (written proofs with exact certificates for their finite inputs; no literature priority claimed).

## The labelled chart

For a chosen middle site the proof writes the whole family of cusps in two positive coordinates. The map from those coordinates to the squared shape of the triangle is rational, and **all 919 nonzero coefficients of its Jacobian numerator are negative**, so the map is a local diffeomorphism everywhere on the positive chart; properness then makes it a bijection onto squared shapes, one cusp per label. The same chart constructs examples directly. As $\alpha\to\infty$ the cusp preimage approaches its labelling vertex along the root of

$$Pz^3+(2P-M)z^2+(M-2Q)z-Q=0,$$

where $P,Q$ are the squared incident edge lengths and $M$ their dot product.

## An integer witness at $\alpha=1$

Take $V(p)=\sum q_i/|p-a_i|^2$ and $p=(0,0)$.

| Site | Charge | Barycentric weight | Projection after inversion |
|---|---:|---:|---:|
| $(-13,26)$ | 2197 | $10/36$ | $-1/65$ |
| $(5,-25)$ | 1690 | $13/36$ | $1/130$ |
| $(5,5)$ | 10 | $13/36$ | $1/10$ |

The normalized Hessian is $\operatorname{diag}(0,2)$; the critical curve has a horizontal tangent and a nonzero vertical determinant derivative, so the charge image has a cusp labelled by the second site. The bivariate gcd is $1$, which rules out a shared curve component but by itself says nothing about isolated contacts; the cusp is certified separately.

## What is new and what is not

| Layer | Content |
|---|---|
| N0 (supplied) | Incentre isotropy $S(I)=\mathrm{Id}/2$, $H(I)=\alpha\,\mathrm{Id}$; one regular physical oval with no boundary points; three ordinary image cusps; the four possible equilibrium counts (outside/inside/fold/cusp $=2/4/3/2$); one strict planar minimum, inside the charge curve only |
| N1 (proved here) | The middle-projection label; the rational positive chart per label with the all-negative Jacobian; the large-exponent vertex cubic; a strict transverse derivative bound; continuation of the two saddle branches across fold arcs, with the exterior circuit swapping them |
| N1 (finite certificates) | 27 certified cusps on nine triangle and exponent rows, 90 exact eliminations, 10 symbolic-exponent runs, five rejected negative controls, the integer witness above |

All statements concern positive charges, noncollinear labelled sites and planar critical points of the potential. The topology and analysis are written proofs; the verifier checks the universal polynomial sign, the rational enclosures and the eliminations.

## Verification

Standard-library Python, 3.10 or later, about five seconds. The verifier rebuilds the certificate and compares its bytes with the file beside it; it writes nothing unless given `--write`.

```bash
cd theorems/triangle-riesz-cusps-labelled-by-vertex
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_triangle_caustics.py   # PASS 919 Jacobian coefficients, 27 enclosures, ... SHA256 8f557b75...
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `TRIANGLE_CAUSTICS_CERT.json` | `8f557b759124624fb65f3dd613edfaa1cc8515588756e1a301243b87202bc77e` |

Both shipped files are byte-identical to the `math0` study head above. The study's proof text and follow-up questions stay upstream.
