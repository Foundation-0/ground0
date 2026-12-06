<!-- SPDX-License-Identifier: Apache-2.0 -->
# Open-Math Lifts, Centred Attention Shift Invariance, and Weight-Space Holonomy (Pure-`Init` Lean `4.36.0`)

Three zero-import Pure-`Init` Lean `4.36.0` modules totalling `703/703` public theorems, all reporting literal `[]` empty axioms in `VerifyAxioms.lean` and `leanchecker --fresh`:

1. **`OpenMathLifts.lean` (`277/277 []`):**
   - Noncommutative `NCRing` identity/shift incompatibilities (`xy = 1, yx = 2 \implies 1 = 0`, `trace_discrepancy`, `shift_failure`, and Euclidean weave/split bijections).
   - Rank-$4m$ integer factorisations of $n = 2m(2m+1)$ circulant fooling matrices (`factorization`, `fooling`, `quadratic`).
   - OEIS `A061313` recurrence, Hirzebruch continued fractions on the $(2k-1, 2k)$ tree, Stern–Brocot mediant unimodularity, and Zabolotskii's equality (`canonicalStrong`, `eval_exact`, `zabolotskii`, `boundary` at $n = 1$).
   - Tournament volume inequalities (`chord`, `chord_eq`, `star_lower`, `star_eq`) and circulant attainment (`circ_attains`).
2. **`ProbFormerShift.lean` (`259/259 []`):**
   - Positive-denominator rationals and a reflective `rfl`-verified polynomial normaliser (`rexprEqOfNorm`) certifying that uncentred attention-variance propagation breaks under constant shift $v \mapsto v + c$ (`eq33_shift`, `eq33_second_diff`, `eq33_obstruction`), while mean-centred propagation restores exact shift invariance (`repaired_zero_iff`, `varQ_*`).
3. **`WeightSpaceHolonomy.lean` (`167/167 []`):**
   - Depth-$L$ affine intertwining chains (`affine_eval`, `affine_comp`, `affine_chain`), LoRA span preservation and multitask cross-orthogonality (`lora_span`, `lora_left_inverse`, `projector_compile`, `multitask`), exact integer-scale quantization commutation (`residual_iff`, `integer_scale`), orthogonal Frobenius bounds (`frobenius_bound`), rank annihilation under quantizer projection (`bottleneck`), and a concrete 4-bit witness (`witness4`).

## Scope Boundaries

- Every theorem (`703/703`) reports `does not depend on any axioms`.
- In `OpenMathLifts.lean`, `C.canonical` allows an empty tail (`GoodTail [] = True`) while `canonicalStrong` explicitly proves `xs ≠ []` for all $n \ge 2$; `OpenMathLifts` `Family D` formalises the arithmetic score/volume model directly; `WeightSpaceHolonomy.frobenius_bound` quantifies over arbitrary integer codes while `witness4` checks the explicit 4-bit `Grid4` bounds `[-8, 7]`.
- `OpenMathLifts.lean` is also submitted in [Foundation-0/math0#79](https://github.com/Foundation-0/math0/pull/79), and `WeightSpaceHolonomy.lean` is also submitted in [Moissanite-Labs/silitrain#3](https://github.com/Moissanite-Labs/silitrain/pull/3).

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package open-math-probformer-holonomy-lean --build
```
