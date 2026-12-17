<!-- SPDX-License-Identifier: Apache-2.0 -->
# The Reduced Quotient Has the Inertia of the Potential, for Any Number of Riesz Sites

When the sites are affinely dependent, the quotient $F=-\log Q$ of Moran and Cordella ([arXiv:2612.22234](https://arxiv.org/abs/2612.22234)) is strictly concave along every barycentric fiber, so its critical points are saddles, never minima, as soon as there are more sites than the affine span needs. Maximising out the fiber removes exactly those directions. The reduced quotient $\widetilde F(x)=\max_{\lambda\in K_x}F(\lambda)$ then has, at every equilibrium, the paper's own Hessian form and the inertia of the potential:

$$\operatorname{Hess}\widetilde F=\frac1J\Bigl(2I-\frac1dS^{-1}\Bigr),\qquad \operatorname{In}\bigl(d^2F|_{T_\Delta}\bigr)=\operatorname{In}\bigl(\operatorname{Hess}V_\alpha|_\Pi\bigr)+(0,\ N-1-m,\ 0),$$

for every number of sites $N$, every span dimension $m$ and every $\alpha>0$, degenerate equilibria included.

**Originating public study (open):** [`Foundation-0/math0#149`](https://github.com/Foundation-0/math0/pull/149) at [`09b20b5d735cc27fc5315b963a39917b24a4d23b`](https://github.com/Foundation-0/math0/commit/09b20b5d735cc27fc5315b963a39917b24a4d23b) ([`studies/reduced-quotient-inertia-equivalence/`](https://github.com/Foundation-0/math0/tree/09b20b5d735cc27fc5315b963a39917b24a4d23b/studies/reduced-quotient-inertia-equivalence)). It continues [`riesz-convex-minima-and-simplex-rays`](../riesz-convex-minima-and-simplex-rays/README.md), which already took the supremum over the fiber.

**Status: PROVED** (written proofs; 116,821 exact rational checks on their finite instances).

## The paper is right; the dependent case needs the reduction

The paper's Section 2 assumes the sites affinely independent throughout, and Proposition 7.2 sits under that hypothesis; its converse inverts $\Lambda$ by the inverse function theorem, which needs $\dim\Pi=N-1$, and Section 10 flags the limitation itself. Dropping the hypothesis, together with reducing by the infimum over the fiber, was a mistake in our own notes, not in the paper, and is corrected here; the earlier public Riesz study did not rely on it. The unit square shows the failure: with equal charges and the Coulomb exponent the centre is a strict minimum of the potential, $\operatorname{Hess}V=2I$ for $q_i=R_i^{3/2}$, while along $v=(1,-1,1,-1)$ the quotient has curvature $-32/3$.

## Results

1. **Fiber concavity.** On $K_x$, $F$ is $\tfrac1r\log G$ after a projective change of variables, with one critical point, a nondegenerate maximum; $\widetilde F$ is real-analytic. At a critical point $d^2F[v,v]=-\frac1{dJ}\sum_i\frac{R_i}{\lambda_i}(v_i-\lambda_i\tau)^2$ on $K$, $\tau=\sum_iv_iR_i/J$.
2. **Inertia law.** $d^2F$ splits as the reduced Hessian in $w=\sum_iv_ia_i$ minus a nonnegative fiber residual, by the Gauss–Markov least-norm identity with weights $R_i/\lambda_i$; Haynsworth additivity and Sylvester's law give the displayed formula, and $\operatorname{In}\operatorname{Hess}\widetilde F=\operatorname{In}\operatorname{Hess}V_\alpha|_\Pi$ always.
3. **Two ordered envelopes.** $\widetilde F$ and $\alpha^{-1}\log V_\alpha$ are maxima of the same Hölder pairing over the fiber and over the whole simplex. They touch only at equilibria, where $\alpha^{-1}\operatorname{Hess}\log V_\alpha-\operatorname{Hess}\widetilde F=\frac1{dJ}S^{-1}(2dS-I)^2\succeq0$.
4. **Corrected Proposition 7.2.** Through $\Theta(y)=\sum_i\Lambda_i(y)a_i$, whose differential at an equilibrium is $2dS$ whatever the rank of the sites, $p$ is a local minimum of $V_\alpha|_\Pi$ exactly when it is a local minimum of $\widetilde F$, with no nondegeneracy assumed. The unqualified statement holds exactly when the sites are independent or $V_\alpha|_\Pi$ has no local minimum, and fails for every $N\ge m+2$ once $\alpha>(m-2)/2$.

A degenerate Coulomb quadrilateral on $(0,0),(5,0),(4,3),(1,4)$ with $\lambda=(1/3,1/12,1/3,1/4)$ has $\operatorname{In}V=(1,0,1)$ and $\operatorname{In}F=(1,1,1)$, as the law predicts.

## Scope

All four results are written proofs. The verifier covers triangles as the independent control, quadrilaterals, pentagons, hexagons and octagons in the plane, sites on a line and in space, the degenerate equilibrium above and a vanishing fourth charge: 2,164 equilibria in all, with six rejected wrong claims. A small floating-point section maximises $F$ along the fiber directly and confirms $\operatorname{Hess}\widetilde F$ by finite differences; it reports booleans only. Open: whether minima stay nondegenerate on dependent sites. The paper's Proposition 7.3 argues along chords in $\lambda$, and the reduction does not carry that argument over. No priority claim is made.

## Verification

Standard-library Python, about ten seconds per run. The verifier rewrites `REDUCED_QUOTIENT_CERT.json` beside itself; `sha256sum -c` afterwards confirms the bytes reproduced.

```bash
cd theorems/reduced-quotient-inertia-dependent-sites
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_reduced_quotient.py   # checks 116821, cases 2164, cert_sha256 fff84e5e..., PASS
  sha256sum -c SHA256SUMS
done
```

| Certificate | SHA-256 |
|---|---|
| `REDUCED_QUOTIENT_CERT.json` | `fff84e5ebaf95b6d0ba16ee2bcf543ed9656080d199682147a3c81a721950289` |

Both shipped files are byte-identical to the `math0` study head above.
