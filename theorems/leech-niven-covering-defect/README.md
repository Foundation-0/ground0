<!-- SPDX-License-Identifier: Apache-2.0 -->
# The sharp Leech covering angle and the signed Foster control

Derive the sharp Leech covering angle from transverse shell moments · open on 16 December 2026. [Foundation-0/continuum#84](https://github.com/Foundation-0/continuum/pull/84) · [`1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f`](https://github.com/Foundation-0/continuum/commit/1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f)

For the Leech minimal shell, the polar argument puts $4\cos^2\theta_{\rm cov}$ at a rational value in $(1,3/2]$. Niven's obstruction rules out rational $\theta_{\rm cov}/\pi$ on that interval with rational $4\cos^2\theta_{\rm cov}$. The sharp value $3/2$ uses the Euclidean covering theorem and the ratio of transverse fourth and second moments, $18/60$, on the 552 maximum-projection contacts at squared length six. The length-six directions attain equality.

In the signed triangle, changing one conductance from $1/4$ to $-1/4$ changes the Foster contributions from $(1/3,5/6,5/6)$ to $(-1,3/2,3/2)$. Their sum is still two and the Kron terminal reductions agree with the inverse calculation. The individual bounds require positive conductances.

N1 for the local certificate. The extremal orbit is known. N0 for priority of the moment proof.

[`ANALYSIS.md`](https://github.com/Foundation-0/continuum/blob/1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f/studies/leech-niven-covering-defect/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/continuum/blob/1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f/studies/leech-niven-covering-defect/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/continuum/blob/1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f/studies/leech-niven-covering-defect/README.md)

## Verification

574 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/leech-niven-covering-defect
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/continuum/blob/1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f/studies/leech-niven-covering-defect/CERT.json) · [`verify.py`](https://github.com/Foundation-0/continuum/blob/1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f/studies/leech-niven-covering-defect/verify.py)
