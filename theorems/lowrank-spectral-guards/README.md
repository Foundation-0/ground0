<!-- SPDX-License-Identifier: Apache-2.0 -->
# Low-rank spectral and precision guards

Add exact low-rank spectral and precision guards · open on 16 December 2026. [Moissanite-Labs/siliquant#203](https://github.com/Moissanite-Labs/siliquant/pull/203) · [`21a68db623b75809cb69eb047698da04bb4db8fb`](https://github.com/Moissanite-Labs/siliquant/commit/21a68db623b75809cb69eb047698da04bb4db8fb)

Normalising singular values by their maximum before squaring preserves rank two for an equal pair at the bottom of the floating-point range. Energy shares and relative thresholds use rational arithmetic. Entropy is evaluated numerically after normalisation.

The two-QR guard checks the supplied isometries and reconstruction, compares Gram power sums by cyclic trace, and uses Newton identities to recover the squared-spectrum polynomial for deficient factors and rectangular cores. For rational squared spectra it checks multiplicities and the top-$k$ energy share. The same module constructs width-$2r$ centred residual factors and compares precision thresholds before rounding.

Exact rational Gram and threshold checks, numerical entropy after normalisation, synthetic CPU inputs.

## Verification

10 CPU tests. Standard-library Python. The source module and unit tests are byte-identical to the pinned commit.

```bash
cd theorems/lowrank-spectral-guards
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags tests/test_lowrank_spectral_guards.py
done
sha256sum -c SHA256SUMS
```

[`lowrank_spectral_guards.py`](https://github.com/Moissanite-Labs/siliquant/blob/21a68db623b75809cb69eb047698da04bb4db8fb/siliquant/lowrank_spectral_guards.py) · [`test_lowrank_spectral_guards.py`](https://github.com/Moissanite-Labs/siliquant/blob/21a68db623b75809cb69eb047698da04bb4db8fb/tests/test_lowrank_spectral_guards.py)
