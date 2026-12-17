<!-- SPDX-License-Identifier: Apache-2.0 -->
# Kerr superradiance threshold and the cubic fold

Classify the roots and rational factors of the leading Kerr threshold · open on 16 December 2026. [Foundation-0/fractals#68](https://github.com/Foundation-0/fractals/pull/68) · [`e884cf35d9338bdbc856e576bc8192a76dca58d2`](https://github.com/Foundation-0/fractals/commit/e884cf35d9338bdbc856e576bc8192a76dca58d2)

For the leading threshold, set $t=2\Omega_H$, $h=mt/n$ and $y=\alpha/n$. The equation is $y^3-2y+h=0$, with discriminant $\Delta=n^6(32-27h^2)$ in $\alpha$. The two positive roots coalesce at $y=\sqrt{2/3}$ when $27h^2=32$. The hydrogenic range $0<m\le\ell<n$ keeps $h<1$ and excludes the fold.

At extremal spin and $n=m=1$, the factors are $(y-1)(y^2+y-1)$ and the lower root is $(\sqrt5-1)/2$. At rational $t$ the rational-root parametrisation and a modulo-nine obstruction exclude a second rational root. Separately, two five-point adjacency graphs with the same characteristic polynomial and equal total counts have squared-count sums $20$ and $16$. Their spectrum therefore leaves the second count moment undetermined.

N0 for priority. The fold lies outside the hydrogenic labels of the leading-order model.

[`ANALYSIS.md`](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/README.md)

## Verification

2,497 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/kerr-superradiance-caustic
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py --emit | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/CERT.json) · [`verify.py`](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/verify.py)
