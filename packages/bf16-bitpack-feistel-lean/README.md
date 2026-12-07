<!-- SPDX-License-Identifier: Apache-2.0 -->
# Feistel Bit-Permutation Bijectivity, SWAR Range Tightness, BF16 Packing, and `Had.16.3` Trellis Algebra (Pure-`Init` Lean `4.36.0`)

`BF16BitPack.lean` certifies `47` public theorems (plus `30` `private` internal helper lemmas whose dependencies are transitively audited through the `47` public theorems; `<= [propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **`BitVec 32` Feistel permutation algebra (clean-room model of `trymirai/uzu`, MIT):** Two-sided explicit inverse for multipliers `0xCFCCB83F`, `0x584B4AA3`, `0x85EBCA6B` (`fullFeistelHash_left_inv`, `fullFeistelHash_right_inv`), 1-round fold involution, 16-bit lane factorisation (`state_pair_weights`), and a corrupted-even-multiplier non-injectivity negative control.
- **Exact 4-lane SWAR `biased_weights` equivalence & tight `[0, 109]` range:** Zero cross-nibble borrow or cross-byte carry across all $2^{32}$ inputs, exact uniform moments (mean `111/2`, variance `1477/4`), and proof that values `110` and `111` are unreachable.
- **BF16 `| 0x4300` & FP16 `| 0x6400` exact rounding domains:** Characterises exactness iff $x \le 128$ (first break $129 \mapsto 130$ via $2x - 128$) versus FP16 odd-exponent wraparound ($x \le 1023$, $1024 \mapsto 0$), plus `trellis_store_permuted` involution.
- **Sloane Hall Class-III `Had.16.3` algebra:** Proves `H * H^T = 16 I`, `H^T * H = 16 I`, separation from Sylvester `H_16`, Parseval inner-product and norm preservation, Euclidean Trellis distortion isometry, exact 4-phase `column_sums` BF16 bias-correction dot identity, and `perturbed_Had163_not_orthog`.

## Scope Boundaries

- Also submitted in [Moissanite-Labs/siliquant#141](https://github.com/Moissanite-Labs/siliquant/pull/141).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package bf16-bitpack-feistel-lean --build
```
