<!-- SPDX-License-Identifier: Apache-2.0 -->
# Frobenius enclosure decisions, passive gain and the Hagedorn tail

Exact gain realizability, the Hagedorn tail, and enclosure sign decisions · open on 16 December 2026. [Foundation-0/continuum#83](https://github.com/Foundation-0/continuum/pull/83) · [`964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789`](https://github.com/Foundation-0/continuum/commit/964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789)

In a symmetric Frobenius ball of radius $\rho>0$ about $B$, all matrices are positive definite iff $\lambda_{\min}(B)>\rho$. The ball misses the positive definite cone iff $\sum_{\lambda_i<0}\lambda_i^2\ge\rho^2$. Otherwise both outcomes occur.

The passive rank-one gain is $g=G\tau/(1+\tau)$ with $G\le\min(\rho,1/\rho)$ for the resistance ratio $\rho=R_{uw}/R_0$. Every allowed rational pair with $G\rho$ a rational square is realised by a triangle. For bundles, the Gram determinant $U-FY$ vanishes with one free vertex, which removes the interior of the bundle interval from three-vertex networks.

The reflection $z(y)+z(1/y)=2$ yields $(y+1)^4(y^2-4y+1)$ and $y_H=2-\sqrt3=\tan(\pi/12)$. The degree-12 prefix of $q_{4a}$ is $-2479248084397/8+(1610318867525/9)\sqrt3$. The tail bracket $[-0.734947,-0.727646]$ assumes the later coefficient ratios continue to decrease.

N1 for the classical identities and decision regions. N0 for priority of the realizability region and conditional tail bounds.

[`ANALYSIS.md`](https://github.com/Foundation-0/continuum/blob/964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789/studies/gain-realizability-hagedorn-tail/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/continuum/blob/964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789/studies/gain-realizability-hagedorn-tail/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/continuum/blob/964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789/studies/gain-realizability-hagedorn-tail/README.md)

## Verification

26,361 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/gain-realizability-hagedorn-tail
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/continuum/blob/964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789/studies/gain-realizability-hagedorn-tail/CERT.json) · [`verify.py`](https://github.com/Foundation-0/continuum/blob/964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789/studies/gain-realizability-hagedorn-tail/verify.py)
