<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sum-vs-OR `|P| + |Q| = 154` and Unconditional `k = 18` Stern Sequence Monotonicity Refutation (Pure-`Init` Lean `4.36.0`)

Two standalone Pure-`Init` Lean `4.36.0` modules (`331` public theorems total; `packages = []`, zero Mathlib, zero `Classical.choice`, zero `sorry`) grouped into one package:

1. **`SumOrGap.lean` (`204` theorems):** Proves $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$ on Watson's $5 \times 5$ matrix via fraction-free integer determinant and kernel arithmetic (`watsonTAdj * watsonTLeft4 = 2 I`), constructs a `24`-rectangle disjoint partition of $B \otimes B$ with $|P| + |Q| = 89 + 65 = 154 < 157$, certifies `PG(2, q)` $K_{2,2}$-freeness universally for primes `q >= 154`, and amplifies the `q = 157` unequal and equal-size separations fourfold to `99,228 = 4N` and `2,461,548,996 = 4N^2`.
2. **`UlasStern18.lean` (`127` theorems):** Gives an unconditional `k = 18` refutation of eventual monotonicity in Ulas's conjecture (`arXiv:1909.10844`, Conjecture 4.2) for all `n >= 4` at rational parameters $t_A = -4/5 < t_B = -2/3$, together with the sharp threshold at $n = 3$ where monotonicity holds.

## Scope Boundaries

- Every public theorem (`331/331`) is checked in `VerifyAxioms.lean` against `axioms_manifest.txt` (`<= [propext, Quot.sound]`, zero disallowed axioms).
- `SumOrGap.lean` models monotone/cancellation-free sum DAGs; the broader $\mathrm{gap}_{\mathrm{SUM/OR}}(n) = n^{1-o(1)}$ conjecture remains open, and `SumOrGap154Tighten.lean` (`|P|+|Q| = 148`, `q = 149`) further tightens the wire constant.
- Also submitted as part of [Foundation-0/math0#79](https://github.com/Foundation-0/math0/pull/79).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package sum-or-gap-ulas18-lean --build
```
