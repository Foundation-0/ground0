<!-- SPDX-License-Identifier: Apache-2.0 -->
# N − 2 Wells on Unit-Charge Polygons, Dimension 558 at Two Moment Orders, and Four Further Exact Thresholds

Why does each extra minimum of a unit-charge potential cost one site rather than two? In one construction the difference literally counts triangles: three consecutive sites enclose one well and two of them take part in the next. For every $N\ge3$ and every $\alpha\ge7/4$ a strictly convex integer $N$-gon with unit charges has **at least $N-2$ strict local minima** of $\sum_a|z-a|^{-\alpha}$, and for each fixed $N$ the same holds on some interval $0<\alpha<\alpha_N$. In the scalar disk problem, keeping the signs on both sides of one cut excludes 555 middle atoms, and with an interior construction this gives $D^*_{\mathrm{int}}(9)=D^*_{\mathrm{int}}(10)=558$.

**Originating public study (open):** [`Foundation-0/math0#145`](https://github.com/Foundation-0/math0/pull/145) at [`d136c9a8c1d8bedb1695bf29c00e7558a5bbedac`](https://github.com/Foundation-0/math0/commit/d136c9a8c1d8bedb1695bf29c00e7558a5bbedac) ([`studies/six-exact-thresholds/`](https://github.com/Foundation-0/math0/tree/d136c9a8c1d8bedb1695bf29c00e7558a5bbedac/studies/six-exact-thresholds)). The disk bracket $554\le D^*(9)\le558$ it closes is in [`tao-isp-beyond-companion-shielding`](../tao-isp-beyond-companion-shielding/README.md); the connected-swap, trifference and carry questions continue [`cerny-connected-swap-and-trifference-lp`](../cerny-connected-swap-and-trifference-lp/README.md) and [`carry-walls-disphenoid-thresholds-unit-pentagons`](../carry-walls-disphenoid-thresholds-unit-pentagons/README.md).

## One well for each consecutive triangle

Place sites $a_i=(\sqrt3\,i/2,\,y_i/2)$ with $y_i=2$ for even $i$ and $-1$ for odd $i$; consecutive triples are equilateral with circumradius one and triangulate their strip. On the homothetic copy of ratio $1/3$ the inward derivative on every face is negative for every finite strip once it is negative for the doubly infinite one, and multiplying by $D^s$ makes that a single endpoint check: 256 face pieces, integer eighth roots, and a tail beyond $|i|\ge27$ costing at most $1875/174928$. An interior minimum is then forced, and the Laplacian with the analytic implicit function theorem makes one of them strict without assuming a nonsingular Hessian. Bending the rows by $\mp\epsilon x^2$, rational approximation and dilation give strictly convex integer polygons. The strip test genuinely fails at $3/2$, where a face midpoint has derivative over $\alpha$ above $7/100$, so its sharp threshold lies in $(3/2,7/4)$; that says nothing about the minima themselves below it. Near zero a separate argument with $P(Z)=Z+i\eta f(Z)$, $f$ monic with $N-1$ distinct real roots, gives the same count. Rational interval certificates add 26 wells on four polygons, including six on eight sites and seven on nine sites at both $\alpha=1$ and $\alpha=2$.

## Dimension 558 at orders nine and ten

At radius $1/2$, with $s=2u$ in the closed unit disk and $R_j+iI_j=s^j$, the harmonic extension of

$$H=\frac{137+72R_2+40R_4+64R_6+128R_8}{1024}=(R_2-5/8)^2(R_2+3/4)^2$$

has sum only $451/1024$ on a hypothetical list, and eight sign-retaining cuts reject all 620 sector tuples, excluding **555** atoms through degree eight. Conversely 74 conjugate pairs at radius $9999/10000$ and cosine $623/1000$, 63 at cosine $-943/1250$, and four roots of a degree-four truncation (certified interior by a Schur–Cohn descent) give **556** strictly interior atoms through degree nine after taking both square roots. Hence

$$D^*_{\mathrm{int}}(9)=D^*_{\mathrm{int}}(10)=558$$

on a common interval just below radius one half, including its right endpoint. Order eleven forces $\sum v^{10}=-2048$, and the next principal block of the moment matrix with $y=(1025,260,80,80,260,1025)$ gives $n\ge6574528/2999>2192$, so **$d\ge11$ requires dimension at least $2195$**.

## Connected swaps, trifference, carries and Hessians

| Question | Exact result | Verifier |
|---|---|---|
| Connected swaps with one rank-$(n-1)$ letter | Maximum reset threshold $8,13,19,26,34$ for $n=4,\ldots,8$; at $n=8$ all $25{,}966{,}080$ tree-maps, $24{,}954{,}480$ disposed of by the upper bound; six prefix families attain $n(n+1)/2-2$ for all $n$ via exact price potentials | `verify.py` |
| Trifferent codes | Pair LP values $63/5$, $423/23$; $F\le190/81+3(5/6)^n$; $T(5),T(6),T(7)=10,13,16$ | `verify.py` |
| Trifference, sharpened | Leading coefficient **2** is infimal for the partition and projection rules (unpartitioned barrier $2+2/27$); a 21-set at length eight needs columns $7,7,7$, size 20 attained, so $T(8)\in\{20,21\}$ | `verify_second.py` |
| Carry congruences | All 49 first hits among 75,791 pairs through $p\le1000$; for $s<p$ on the hit locus $S\equiv8q$, $v_p(\Delta(p^h))\ge3$ **iff** $D+[h=1]B\equiv0\pmod p$, with three vanishing second digits $(7,4),(17,10),(29,8)$ | both |
| Equal-charge Hessians | For spectrum $1/T,H/T$ with multiplicities $k,D-k$, $\alpha_*=\max\{k-2+(D-k)H,\ D-k-2+k/H\}$, realised for every $k$ by all sign choices of $(1,\ldots,1,\sqrt H,\ldots,\sqrt H)$ with strict minimality exactly above threshold; grounded one-edge thresholds $1/(n-1)$, $0$, $(n-2)/2$ for ring, star, complete | `verify.py` |

At $(17,10)$ height one has order two although the constant term has order four: $v_p(\Delta(17^h))=\min(h+1,4)$, and $(29,8)$ gives $\min(h+1,3)$.

## Scope

All general statements are written proofs in the originating study; the verifiers check their finite inputs, interval enclosures, census and tables. Open: the intermediate exponent range for arbitrary $N$ and the optimal multiplicity, attainment at the next even disk constraint, a universal connected-swap upper bound, $T(8)=20$ or $21$ and sharpness for the fourth moment itself, the carry distribution beyond the checked primes, and equality with variable projected lengths. No priority claim is made.

## Verification

Standard-library Python only, Python 3.11 or later; the code enumerations take several minutes. `verify.py` compares its reconstruction with `CERT.json` beside it; `verify_second.py` prints its reconstruction for comparison with `SECOND_CERT.json`. Neither writes into the folder.

```bash
cd theorems/unit-charge-wells-and-disk-dimension-558
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py                                  # PASS 6ef7eff1...
  python3 $flags verify_second.py | cmp - SECOND_CERT.json
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `CERT.json` | `6ef7eff11ecf001283a9327468f4f60637c2b5db40580dd1f9311df2d57c7dbf` |
| `SECOND_CERT.json` | `ebed995b2dc92482ba1599278830342bf6066c875832e3f6e5574df602059735` |

`verify_second.py` and `SECOND_CERT.json` are byte-identical to the `math0` study head above. In `verify.py` and `CERT.json` the six top-level certificate keys carry descriptive names here (`planar_charges`, `scalar_disk`, `connected_swaps`, `trifference`, `carry_digits`, `hessian_thresholds`, in the original order); every other byte is unchanged, and the payload under each key equals the upstream payload exactly (upstream `CERT.json` SHA-256 `aec27ccb29e61eaf5450758ba2a3430f4bde09a95dc6f0ccb3d64a2aa1445a74`).
