<!-- SPDX-License-Identifier: Apache-2.0 -->
# The classical chord operator for two quadratic units

Recover two quadratic units by chord halving · open on 16 December 2026. [Foundation-0/bayt-al-hikma#39](https://github.com/Foundation-0/bayt-al-hikma/pull/39) · [`59fbe30361dec6c7329f563873f663283eabb91b`](https://github.com/Foundation-0/bayt-al-hikma/commit/59fbe30361dec6c7329f563873f663283eabb91b)

For an acute angle, let $C=2\sin\theta$ and $S=2\cos\theta$. The circle factorisation $(2-S)(2+S)=C^2$ gives the positive half-angle quotient $u=C/(2+S)=t/(1+\sqrt{1+t^2})$ with $t=C/S$. At $t=1$ it yields the Ising fixed point $\sqrt2-1$ of norm $-1$. At $t=1/\sqrt3$ it yields the Hagedorn root $2-\sqrt3$ of norm $+1$ and recovers the circumscribed 12-gon tangent. In the same chart al-Bīrūnī’s dip ratio is $(1-u^2)/(2u^2)$.

The exact chord identity uses the acute-angle branch and recovers al-Bīrūnī’s dip chart.

[`README.md`](https://github.com/Foundation-0/bayt-al-hikma/blob/59fbe30361dec6c7329f563873f663283eabb91b/studies/chord-half-angle-units/README.md)

## Verification

1,514 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit. Set `BAYT_REPO` to a checkout of the pinned source commit for the six source-identity checks and their hashes.

```bash
cd theorems/chord-half-angle-units
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py --repository "$BAYT_REPO" | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/bayt-al-hikma/blob/59fbe30361dec6c7329f563873f663283eabb91b/studies/chord-half-angle-units/CERT.json) · [`verify.py`](https://github.com/Foundation-0/bayt-al-hikma/blob/59fbe30361dec6c7329f563873f663283eabb91b/studies/chord-half-angle-units/verify.py)
