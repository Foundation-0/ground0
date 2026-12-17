<!-- SPDX-License-Identifier: Apache-2.0 -->
# When rounding changes the fixed point of a training step

With target $1/4$, grid spacing one and start one, rounding to nearest leaves the iterate at one for $h=1/4$. Start it at zero and it stays at zero. The same step and the same grid give squared errors $9/16$ and $1/16$.

**Originating public study (open)** [`Foundation-0/f0#105`](https://github.com/Foundation-0/f0/pull/105) at [`4a6070ce64a4e0fd8c0e4c929ab4e927491ed5fb`](https://github.com/Foundation-0/f0/commit/4a6070ce64a4e0fd8c0e4c929ab4e927491ed5fb).

## Bias and variance

For $h=\eta\lambda$ in $(0,2)$ the map before rounding is $x\mapsto (1-h)x+h x_\star$. At a rounded fixed point the displacement before rounding cannot exceed half a grid interval $\Delta$, so the bias in magnitude is at most $\Delta/(2h)$. Conditionally unbiased stochastic rounding injects variance at most $\Delta^2/4$ per step. Summing the geometric series bounds its limiting mean squared error by $\Delta^2/[4h(2-h)]$.

The ratio of the latter bound to the squared bias bound crosses one at $h=1$. Starting from one in the unit-grid example, nearest rounding switches to zero at $h=2/3$ with ties to even. At $h=1/4$ the stationary stochastic error is $3/16$, below $9/16$. At $h=3/2$ it is $29/112$, above $1/16$.

## Rounding an iteration and rounding its state

The cubic Newton–Schulz map $x(3-x^2)/2$ vanishes at $\sqrt{3}$ and first reaches equal magnitude with reversed sign at $\sqrt{5}$ on the positive axis. For the quintic studied here, the outer escape threshold is $\sqrt{(9550+\sqrt{11746472})/8126}$. Rechecking the cap at each step removed all first crossings in the synthetic panel, yet the FP4 orthogonality defect in the reported quintic example rose from 0.326634 to 0.913634.

With $\epsilon=10^{-8}$, writing a second moment $v=2^{-12}$ as zero multiplies the adaptive step by $(\sqrt v+\epsilon)/\epsilon=1562501$. The 7,488 synthetic rows cover 24 seeds.

## Verification

The [local checker](verify.py) applies the stochastic transition to both proposed stationary laws, checks the nearest fixed points and brackets the quintic threshold between 1.26372 and 1.26373.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/quant-training-newton-schulz
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `eb4528d4e7fb44386dbcd1cf202e77cbe44ba8ac048c1b175f89929371903a45` |
