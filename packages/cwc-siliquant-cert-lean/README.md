<!-- SPDX-License-Identifier: Apache-2.0 -->
# Signed Even-Parity Constant-Weight Lattice Lift, Optimal `Int^6` Decoder, and Parseval Ceiling (Pure-`Init` Lean `4.36.0`)

`CWCSiliQuantCert.lean` certifies `162/162` public theorems with `[]` empty axioms in Pure-`Init` Lean `4.36.0` (`VerifyAxioms.lean` and `leanchecker --fresh`).

## What the Lean Kernel Certifies

- **Binary-to-Euclidean lift & minimum distance separation:** `binaryIdentity`, `weightSix`, `bitVec24_weightSix`, `liftSameDist`, `liftCrossGeHamming`, `liftCrossEight`, and `evenParityPacking32` prove that the `32`-word even-parity sign lift (`2,432` directions over `76` weight-6 supports) achieves **minimum** squared Euclidean distance $d_E^2 = 8$ (spectrum `{8, 10, 12, 14, 16, 24}`), separating cleanly from the full `64`-sign lift (`4,864` directions, minimum $d_E^2 = 4$ via `signs6OneFlip_distance4`).
- **Universal optimal `Int^6` decoder:** `optEvenSign6_even` and `optEvenSign6_optimal` prove that flipping the smallest-magnitude coordinate when parity is odd attains the exact maximum inner product over all `32` even-parity sign masks.
- **Parseval flat ceiling & conditional clique-cover bounds:** `flat24_hadamard_ceiling` proves $4|\langle x, v\rangle|^2 \le (24 c^2)\cdot 6$ ($\cos^2 \le 1/4$, $\approx 1.2494\,\mathrm{dB}$) for bounded 24-vectors and weight-6 ternary vectors; incidence bounds `johnson92_of_degree23`, `johnson23_of_degree5`, `disjointWeight4_bound5`, and conditional `johnson88_conditional_extension` (`<= 88` under `cliques.length <= 65` / `max_deg <= 22`).

## Scope Boundaries

- `johnson92_of_degree23` takes `colDegree <= 23` as an explicit hypothesis, and `johnson88_conditional_extension` / `cliqueCover_extension88` prove `23 + ext <= 88` conditionally on `cliques.length <= 65`; unconditional $A(24, 8, 6) \le 88$ is not proved here.
- `CWCSiliQuantCert.lean` includes one file-top `set_option maxRecDepth 20000` for kernel reductions and zero external imports.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package cwc-siliquant-cert-lean --build
```
