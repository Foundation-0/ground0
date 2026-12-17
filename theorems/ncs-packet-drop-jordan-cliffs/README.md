<!-- SPDX-License-Identifier: Apache-2.0 -->
# Packet loss, mean-square stability and Jordan transients

With equal chances of multiplying a scalar by 1 or by $-2$, the mean contracts by $-1/2$ at each independent step while the second moment grows by $5/2$. Correcting the mean after a packet drop can destabilise the loop.

**Originating public study (open)** [`aska-physical/works#45`](https://github.com/aska-physical/works/pull/45) at [`096c76d1d8d601c662fd4dc0314476ee2ccfb4a7`](https://github.com/aska-physical/works/commit/096c76d1d8d601c662fd4dc0314476ee2ccfb4a7).

## Choosing the gain

Let $f$ be the multiplier on a drop and $f+sk$ the multiplier on receipt. At drop probability $p<1$ the second-moment multiplier is

$$
\rho_2=p|f|^2+(1-p)|f+sk|^2.
$$

With unbiased gain $s=1/(1-p)$ this becomes $|f+k|^2+p|k|^2/(1-p)$. Write $b=1-|f+k|^2>0$. Strict decay requires $p<b/(b+|k|^2)$, which gives $1/4$ for $f=1$, $k=-3/2$. The interior minimiser over real gains for $k\ne0$ is $-\Re(\bar f k)/|k|^2$. At $p=1/2$, $f=5/4$ and $k=-1/2$, moving from unit gain to $5/2$ takes $\rho_2$ from $17/16$ to $25/32$.

A single gain may have to serve more than one mode. At $p=1/2$ the pairs $(1,-2)$ and $(1,-1)$ give equal second moments $5/9$ at $s=2/3$. Below this gain the second moment of the second mode exceeds $5/9$, while above it the first mode exceeds $5/9$. This fixes the minimax gain.

## What changes under coupling?

Take $F=I/2+e_{12}$, $K=3e_{21}/8-e_{22}/2$ and $G=F+K/(1-p)$. The second-moment operator is $M_2=p F\otimes F+(1-p)G\otimes G$. The coupled threshold drops from the diagonal prediction $4/5$ to $11/16$. At $p=3/4$ the determinant of $I-M_2$ is already negative.

In the three-dimensional Jordan example at $p=3/8$, both second-moment radii lie below one. The $53/80$ case peaks at 90.91539 on step seven and the $27/128$ case at 18.66252 on step three. Eventual decay leaves room for substantial transient amplification.

## Exact operators (open)

- [`Moissanite-Labs/siliquant#197`](https://github.com/Moissanite-Labs/siliquant/pull/197) at [`e66fd801ef571c8656ff048a49761b6fb61d1276`](https://github.com/Moissanite-Labs/siliquant/commit/e66fd801ef571c8656ff048a49761b6fb61d1276). The serving guards recover the scalar cutoff and the second moment at a drop probability of one half.
- [`Moissanite-Labs/siliquant#198`](https://github.com/Moissanite-Labs/siliquant/pull/198) at [`1788d3c08899a9035839cdf81e9f2a80b00ba823`](https://github.com/Moissanite-Labs/siliquant/commit/1788d3c08899a9035839cdf81e9f2a80b00ba823). The coupled example reproduces both thresholds and the determinant at gain four.

## Verification

The [local checker](verify.py) evaluates the scalar examples, checks the minimax tie and expands the four-dimensional determinant at $1/2$, $11/16$ and $3/4$. The transient peaks are observations from the study.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/ncs-packet-drop-jordan-cliffs
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `d582284736bf3bc49e6d3bfb0ce01525e2580a24b51d4d3dc1855e3ac3c12469` |
