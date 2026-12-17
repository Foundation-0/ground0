<!-- SPDX-License-Identifier: Apache-2.0 -->
# Schur continuation and spectral damping for coupled edits

With a free coordinate and a retained error of one, unit diagonals and coupling $3/4$ give a minimum loss of $7/16$. If the free coordinate must lie in $\{-1,0,1\}$, the best choice is $-1$ at cost $1/2$. Rounding the free target independently to zero costs one.

**Originating public study (open)** [`Moissanite-Labs/transverse-interp#26`](https://github.com/Moissanite-Labs/transverse-interp/pull/26) at [`f060c199c8f06f8dad9c0124ec88341650b241b5`](https://github.com/Moissanite-Labs/transverse-interp/commit/f060c199c8f06f8dad9c0124ec88341650b241b5) ([`schur-spectral-consolidation/`](https://github.com/Moissanite-Labs/transverse-interp/tree/f060c199c8f06f8dad9c0124ec88341650b241b5/schur-spectral-consolidation)). The arguments are in [`THEOREMS.md`](https://github.com/Moissanite-Labs/transverse-interp/blob/f060c199c8f06f8dad9c0124ec88341650b241b5/schur-spectral-consolidation/THEOREMS.md).

## The cost left after elimination

For a damped symmetric metric with blocks $A,C,C^\top,B$ and $A\succ0$, put $U=A^{-1}C$ and $S=B-C^\top U$. Completing the square gives

$$
q(x,y)=y^\top Sy+\lVert x+Uy\rVert_A^2.
$$

The shear adds the inertias of $A$ and $S$. The free minimiser is $-Uy$, so the extra cost on a finite grid is the squared $A$-distance to that grid. For a positive semidefinite metric with singular pivot, $AU=C$ is solvable and lifts are unique modulo $\ker A$. When adding $tI$ to a positive definite metric, eliminating first misses the term $C^\top[A_0^{-1}-(A_0+tI)^{-1}]C$ for undamped pivot $A_0$. This complements the [reduced quotient calculation](../reduced-quotient-inertia-dependent-sites/README.md).

## Conditioning and prediction loss

Let $m,L$ be the spectral extrema of $H\succeq0$ and $\ell,u$ those of $H+D\succ0$. The new condition number beats isotropic damping $t>0$ iff $u(m+t)<\ell(L+t)$. Every symmetric perturbation of spectral norm at most $\rho$ preserves strict positivity iff $\ell>\rho$. The condition number alone cannot order the losses on a given signal.

For $H=X^\top X\ne0$ and observations $Xw+e$, zero cross moment and isotropic second moments $sI,vI$ with $s,v>0$ give the unique optimal scalar ridge pressure $v/s$ for prediction. Uniform centred errors of width $2A2^{-b}$ give $A^2/(3s4^b)$. The [storage test](../exact-operator-ml-braids/README.md) imposes a further constraint.

The paired weight and observation experiments use synthetic matrices and 20 seeds. The block penalty lost to fixed ridge in four of six weight cells and both two-bit replay cells. The ideal rule beat the original replay controls in every cell, but a permutation of pressures across widths beat it once. These are measured comparisons.

## Verification

The standard-library rational suite records 3,435 checks and 15 rejected controls. Full replay needs Python 3.12 and NumPy 2.x. The [protocol](PROTOCOL.md) fixes the comparisons. The script compares three regenerated certificates byte for byte on one host and tests 12 source mutations. The saved 2,280-row benchmark requires exact discrete agreement and uses relative and absolute tolerances of `2e-7` and `2e-10` for continuous metrics. The verifier and certificate are byte-identical to the pinned study. The [MIT license](LICENSE) covers the files from the study.

```bash
cd theorems/schur-spectral-consolidation
python3 -I -B verify_consolidation.py --exact
bash check.sh
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`BENCHMARK_CERT.json`](BENCHMARK_CERT.json) | `e612d8e69f40f066a83440abadd44716ba29ade85e972b968600fe08b8c3e994` |
