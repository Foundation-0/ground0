<!-- SPDX-License-Identifier: Apache-2.0 -->
# Two-adic valuations and resonance in the Sabra shell law

Resolve 2-adic ties and finite power sums in the Sabra shell law · open on 16 December 2026. [Foundation-0/fractals#69](https://github.com/Foundation-0/fractals/pull/69) · [`aa38fc0492d4cfa784af524585162d8f0f0aa517`](https://github.com/Foundation-0/fractals/commit/aa38fc0492d4cfa784af524585162d8f0f0aa517)

For $k_n=k_0\,2^n$, the balance $3k_n\Sigma_n=\epsilon-\delta(-1/2)^n$ gives $v_2(\Sigma_n)=\min(A+n,B)-2n-v_2(k_0)$ away from the tie, where $A=v_2(\epsilon)$ and $B=v_2(\delta)$ for nonzero rational fluxes. At the only possible tie $n_*=B-A\ge0$, add $v_2(2^{n_*}\epsilon/\delta-(-1)^{n_*})$. The jump can be arbitrarily large, including an exact zero. Signed binomial carries give the order of every finite sum of positive integer powers, with different endpoints for odd and even powers.

With unit fluxes, changing spacing to three alone gives $v_3(\Sigma_n)=v_3(n)-n$. Retuning the invariant to $c=-1/3$ gives $1-2n$. The first shell agrees and the second separates the two controls.

N1 for replay of the shell balance and Legendre's identity. N0 for priority of the valuation results.

[`ANALYSIS.md`](https://github.com/Foundation-0/fractals/blob/aa38fc0492d4cfa784af524585162d8f0f0aa517/studies/sabra-2adic-valuation/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/fractals/blob/aa38fc0492d4cfa784af524585162d8f0f0aa517/studies/sabra-2adic-valuation/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/fractals/blob/aa38fc0492d4cfa784af524585162d8f0f0aa517/studies/sabra-2adic-valuation/README.md)

## Verification

50,473 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/sabra-2adic-valuation
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/fractals/blob/aa38fc0492d4cfa784af524585162d8f0f0aa517/studies/sabra-2adic-valuation/CERT.json) · [`verify.py`](https://github.com/Foundation-0/fractals/blob/aa38fc0492d4cfa784af524585162d8f0f0aa517/studies/sabra-2adic-valuation/verify.py)
