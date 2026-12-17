<!-- SPDX-License-Identifier: MIT -->
# Rollout signs and signed-permutation guards

Add exact rollout sign and signed-permutation guards · open on 16 December 2026. [Moissanite-Labs/transverse-interp#32](https://github.com/Moissanite-Labs/transverse-interp/pull/32) · [`862dfab44437b48b4c3b84e27672d0cbc9c97605`](https://github.com/Moissanite-Labs/transverse-interp/commit/862dfab44437b48b4c3b84e27672d0cbc9c97605)

Every signed permutation preserves the Gram. Their mixtures can lose rank, and the uniform barycentre is zero. The guard checks all 64 products in the real Pauli subgroup, computes the mixed Gram and tests contraction by positive semidefiniteness. Ordered paths retain exact probabilities when multiple updates remain possible.

A translation inserted mid-rollout carries the prefix sign. The affine guard computes the shift and its compensating insertion, audits the raw fixed-gate soft response, and abstains from inversion below its support and gain thresholds. Constructive witnesses reach each attainable integer in the requested number of steps.

The CPU tests include a 12,288-case parity panel, with exact path probabilities for discrete alternatives.

## Verification

9 CPU tests. Standard-library Python. The source module and unit tests are byte-identical to the pinned commit.

```bash
cd theorems/rollout-sign-d4-guards
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags tests/test_rollout_sign_d4_guards.py
done
sha256sum -c SHA256SUMS
```

[`rollout_sign_d4_guards.py`](https://github.com/Moissanite-Labs/transverse-interp/blob/862dfab44437b48b4c3b84e27672d0cbc9c97605/scripts/rollout_sign_d4_guards.py) · [`test_rollout_sign_d4_guards.py`](https://github.com/Moissanite-Labs/transverse-interp/blob/862dfab44437b48b4c3b84e27672d0cbc9c97605/tests/test_rollout_sign_d4_guards.py)
