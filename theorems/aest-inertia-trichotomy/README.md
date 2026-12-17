<!-- SPDX-License-Identifier: Apache-2.0 -->
# AeST inertia and the fold-stress obstruction

Classify AeST charge inertia and bound the two-moment rank estimate · open on 16 December 2026. [Foundation-0/gravity#40](https://github.com/Foundation-0/gravity/pull/40) · [`6765c9408389480d88c02a975056e284a072191e`](https://github.com/Foundation-0/gravity/commit/6765c9408389480d88c02a975056e284a072191e)

For $r>0$, $0<B<2$ and $\lambda\ge-1/2$, set $S=(2-B)r\lambda-4(1+\lambda)$. Completing squares gives inertia $(2,1,0)$, $(2,0,1)$ or $(3,0,0)$ as $S$ is negative, zero or positive, in positive, negative, zero order. The two-moment ratio $R=(\operatorname{tr}H)^2/\operatorname{tr}(H^2)$ in canonical coordinates has sharp supremum $66/65$ on $S\ge0$.

The expanding tracking branch has velocity Hessian $K=\operatorname{diag}(8a^3,2aBk^2)$ and $\det K=16a^4Bk^2$. Density, momentum, pressure and its derivative recover the linear state through a separate Jacobian of determinant $C^2r^2(q-3)$ on the stated branch.

For the ballistic crossing $x(\ell,t)=\ell+t(\ell^3/L^2-2\ell)$, the three preimages of $x=0$ at $t=1$ give $(M_0,M_1,M_2)=(2,0,L^2)$. Varying $L$ preserves density and momentum while changing stress. The nonlinear AeST continuation remains open.

N1 for the exact reduction certificate. N0 for priority of the sharp bound and derivative reconstruction.

[`ANALYSIS.md`](https://github.com/Foundation-0/gravity/blob/6765c9408389480d88c02a975056e284a072191e/studies/aest-inertia-trichotomy/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/gravity/blob/6765c9408389480d88c02a975056e284a072191e/studies/aest-inertia-trichotomy/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/gravity/blob/6765c9408389480d88c02a975056e284a072191e/studies/aest-inertia-trichotomy/README.md)

## Verification

522 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/aest-inertia-trichotomy
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/gravity/blob/6765c9408389480d88c02a975056e284a072191e/studies/aest-inertia-trichotomy/CERT.json) · [`verify.py`](https://github.com/Foundation-0/gravity/blob/6765c9408389480d88c02a975056e284a072191e/studies/aest-inertia-trichotomy/verify.py)
