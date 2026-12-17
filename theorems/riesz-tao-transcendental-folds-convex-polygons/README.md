<!-- SPDX-License-Identifier: Apache-2.0 -->
# Transcendental Simplex Folds and Convex Polygons with Many Wells at Every Exponent

At a rational exponent the equilibrium equation on a regular simplex is a polynomial, so why should the exponent at which two equilibria coalesce be algebraic? The degree of that polynomial changes with the exponent while the logarithmic derivative stays quartic, and the answer is that it is not. **Every equal-weight interior fold threshold $\sigma_m$ is transcendental** for $2\le m<(D+1)/2$. In the plane, for **every** $\alpha>0$, a strictly convex pentagon with positive charges has at least three nearby strict minima, and a strictly convex heptagon or octagon has at least four. More generally, $2m-1$ positively charged vertices on the unit circle hold $m$ strict minima inside an arbitrarily small ball, for every $m\ge3$ and every $\alpha>0$.

**Originating public study (merged):** [`Foundation-0/math0#137`](https://github.com/Foundation-0/math0/pull/137), merged as [`60c34953f8cd5479a45019046795a085d952edd4`](https://github.com/Foundation-0/math0/commit/60c34953f8cd5479a45019046795a085d952edd4) ([`studies/riesz-tao-braid-transcendence/`](https://github.com/Foundation-0/math0/tree/60c34953f8cd5479a45019046795a085d952edd4/studies/riesz-tao-braid-transcendence)). It applies the companion construction from [`tao-isp-beyond-companion-shielding`](../tao-isp-beyond-companion-shielding/README.md) to the simplex rays of [`riesz-convex-minima-and-simplex-rays`](../riesz-convex-minima-and-simplex-rays/README.md).

Notation: $U(p)=\sum_i q_i|p-a_i|^{-\alpha}$ with positive charges, $s=\alpha+2=2d$, $h=(d-1)/d$.

## Folds on the regular simplex

**Transcendence.** The stationary quartic leaves at most two possible Galois conjugates for the contact point at a rational exponent. Denominator divisibility and the algebraic-integer cases reduce the remaining candidates to eight nonzero resultants, and Gelfond–Schneider excludes algebraic irrational exponents. An independent regression over $D=4,\ldots,128$ covers $3{,}969$ pairs and $736$ gcd checks and finds zero rational folds.

**Two weight classes.** Rational weights change the answer. For a simple stationary $y>1$, a rational exponent $d=a/b$ is admissible exactly when $y^b(A/B)^a$ is a positive rational $b$-th power. At fixed group sizes the admissible rational exponents are locally finite. A relative charge of $7/8$ gives a fold at $D=8$, $m=2$, $s=6$, while $D=4$, $m=2$, $s=4$ is forbidden. Varying the relative weight at $(D,m,d)=(4,2,2)$ gives an algebraic fold at the unique positive root of $64c^3+272c^2-223c-96=0$ in $(0,1)$.

**Cross-polytopes and cubes.** Over $D=3,\ldots,24$ there are $594$ ray types. All $246$ interior first folds ($77$ for the cross-polytope family and $169$ for the cube family) are bracketed to width $2^{-42}$ in $d$, which excludes every denominator up to $10{,}000$. Their transcendence remains undecided.

**Counting contacts.** After removing endpoint factors and taking the square-free part, the number $N$ of distinct real roots in $(0,1/m)$ satisfies $2N=\operatorname{sig}H_1+\operatorname{sig}H_{t(1-mt)}$ (Hermite–Bézout), and a gcd with the derivative detects multiplicities. The $D=4$ cubic $9t^3-6t^2+13t-3$ has discriminant $-57{,}375$ and one interior root.

## Convex polygons at every exponent

Keeping one reflection and solving for the motion of the transverse critical point gives:

| Sites | Nearby strict minima for every $\alpha>0$ |
|---|---|
| 5, strictly convex, positive charges | at least 3 |
| 6 movable or 8 fixed | at least 3 |
| 7 or 8, strictly convex | at least 4 |

**Many wells in one small ball.** For every $m\ge3$, every $\alpha>0$ and every radius $\eta>0$, positive charges at $N=2m-1$ unit-circle sites with one reflection, or $N=2m$ with both, have at least $m$ strict minima in one ball of radius $\eta$. With both reflections a single centred flat point works at every exponent. With one reflection the odd all-order proof moves the first wells towards a short arc, where further pairs can be inserted near the boundary; a single centred odd jet is proved near $\alpha=0$ for each $m$, and at every $\alpha>0$ for $m=3,4,5$. The rank counts are sharp for the specified moment data. A second certificate holds $40$ disjoint Krawczyk minima for $m=5$ on eight rational nine- and ten-site polygons at $\alpha=1/2,1,2,4$ (half-width $10^{-24}$), together with the positive decic at every exponent; a bend of $1/4$ works throughout, while $1/2$ fails at $\alpha=2$.

The literal Kac–Murdock–Szegő progression fails at the quartic. A positive octic needs eight sites with both reflections on the circle, and seven suffice with one. The certificate holds rational Krawczyk boxes at $\alpha=1/2,1,2,4$ on $20$ strictly convex positive polygons: $68$ strict minima and $20$ logarithmic saddle boxes. The least $N$ without restrictions, the higher centred odd signs, and the four-site infimum remain open.

**The harmonic collapse as $\alpha\to0^+$.** The logarithmic kernel is harmonic off the poles and has no strict minimum, and the raw trace is $\alpha^2\sum_iq_ir_i^{-\alpha-2}$. Along the path $\varepsilon=\alpha$ the large eigenvalue scales as $\lambda_{\max}\sim\alpha^2$. The small eigenvalue and the local barrier scale as $\alpha^5$ and $\alpha^7$ on $N=5,6$, and as $\alpha^6$ and $\alpha^8$ on the fixed octagon. Along the centred perturbation for $m$ wells they are $\alpha^{2m-1}$ and $\alpha^{2m+1}$: $(5,7),(7,9),(9,11)$ for $m=3,4,5$.

## Bridges to the cyclic chain

- **Directional Fejér–Riesz.** For a triangle $b/c=-\overline{\mathbb E[z^2]}/\mathbb E[|z|^2]$, and with $Z=\mathbb E[u^2]$ a directional Fejér–Riesz factor exists exactly when $|Z|\le h$. Bare positive semidefiniteness is not enough.
- **Power means.** Affine squared spectra preserve $(-1/3)$-convexity of $|M_r''|$ at positive variance for $-1<r<3/2$, $r\ne1$.
- **Odd atom counts.** A Schur–Cohn step gives $D^*_{\mathrm{int}}(2M+1,\varepsilon)\ge2M+4$ for $\varepsilon<1$, including both endpoints, even over $\mathbb C$.

**Falsified along the way:** equal force weights forcing $c_1=0$ (one equilibrium has $c_1=(2+i)/15$); a rank-one wall or unique triangle phase; a symmetric KMS butterfly, which would need $c_4/c_2>1$ against $(4-s)/(s+2)<1$; a universal norm onset (a $13$-slot fixed-link example at $M=2$); and any identification of the odd count with the isotropy codimension $(D-2)(D+1)/2$ or the flat index.

## Scope

The analytic and Galois arguments are proofs on paper in the originating study; the verifiers check their finite and algebraic inputs. The transcendence theorem covers equal weights only. The $246$ cross-polytope and cube folds are excluded from small denominators, not proved transcendental. The main arguments have had no peer review and no formal verification; only the finite arithmetic below is machine-checked upstream.

`FoldArithmetic.lean` holds the finite denominator sieve and the eight nonzero modular obstructions as three Pure-`Init` declarations (`cutoff`, `sieve`, `exclusions`) with `#print axioms` lines. The originating study reports it checked with `lean` 4.37.0 and empty axiom lists. **It was not compiled for this dossier** (status `uncompiled_source`), it is not a hosted package, and the `packages/` Lean CI does not build it.

## Verification

`verify_braid_riesz_x_tao.py` needs SymPy 1.14.0; `verify_folds_and_polygons.py` and `verify_convex_polygons.py` use the standard library alone. Each rewrites its certificate beside itself byte for byte.

```bash
cd theorems/riesz-tao-transcendental-folds-convex-polygons
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_braid_riesz_x_tao.py    # PASS | exact algebra, three convex wells, ...
  python3 $flags verify_folds_and_polygons.py   # Verified 20 polygons (about 40 s)
  python3 $flags verify_convex_polygons.py      # m wells on 2m-1 sites, 40 minimum boxes
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `BRAID_RIESZ_X_TAO_CERT.json` | `664a5e33213eed260bb163905b3d788c09e6b998c621fadc4fc51eed1b236602` |
| `FOLDS_AND_POLYGONS_CERT.json` | `4043d753188291c23538fd458cb1d20ed223cb656b6e78c35e8e16cc7ab2a0f6` |
| `CONVEX_POLYGONS_CERT.json` | `6c56f9dd209e822382a8904cd6202bcb3258a90ebb28a9799b9bf6436dd5be2e` |

All seven files are byte-identical to the merged `math0` study above (its tree equals the reviewed head `6555ba0d`).
