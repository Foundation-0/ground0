# `Gauge` — Exact Gauge Quotients for Small Neural Blocks (Pure-`Init` Lean `4.36.0`)

Standalone Pure-`Init` Lean `4.36.0` theorem library (`packages = []`, zero Mathlib, zero `sorry`, literal `[]` axiom set on all `55` public theorems plus `35` `private` helper theorems — `90` verified theorems total across `GaugeMatrix`, `GaugeOrbit`, `GaugeTraces`, and `GaugeExamples`).

Positive rescaling of hidden units and invertible internal basis changes on attention projections alter raw weights arbitrarily without changing network outputs, yet raw coordinates and truncated moment summaries lose either invariance or injectivity at sharp, constructible thresholds.

## What is proved

1. **Finite Rectangular Matrix Algebra & Full-Rank Separation (`GaugeMatrix`, `GaugeExamples`):**
   - Entrywise semiring laws and matrix associativity (`assoc`, `left`, `right`) without function extensionality, `GL` and orthogonal invariance on $XY$, $Q^\top K$, and $VO$ (`group_laws`, `invariant`, `attention`, `rotate`), and complete orbit separation on full inner rank (`separation`, `orthogonal_separation`).
   - `GaugeExamples` gives explicit scalar rank-deficient obstructions (`raw_zero`, `finite_obstructions`, `missing_determinant`).
2. **Hidden-Unit Monomial Quotient & Width-4 Sharpness (`GaugeOrbit`):**
   - Exact semidirect action laws (`move_one`, `move_mul`), canonical balancing (`canon_invariant`, `geometric_balance`), and universal factorization through the normalized pair multiset (`orbit_iff`, `universal`).
   - Sharp power-sum separation at widths 2 and 3 (`Hidden.Sharp.two`, `Hidden.Sharp.three`) contrasted with the width-4 Prouhet–Tarry–Escott collision `(1, 5, 8, 12)` vs. `(2, 3, 10, 11)` at $(26, 234, 2366)$ (`Hidden.moment_obstruction`) and the width-8 all-live sign-parity collision (`Hidden.Parity.collision`) yielding identical balanced Grams with ReLU outputs $4$ and $8$.
3. **Whitened Traces & Faddeev–LeVerrier Recurrences (`GaugeTraces`):**
   - Cyclic trace invariance (`cyclic`, `cyclic_powers`), similarity (`similarity`), Wishart invariance (`wishart_invariant`, `gl_wishart`), and the algebraic Newton–Faddeev–LeVerrier recurrences (`flv_newton`) with rational checks (`Example.rational_check`, `Example.raw_flip`).

## Scope

The Lean modules establish exact algebraic identities over explicit scalar laws; real analysis, neural optimization, softmax evaluation, general characteristic polynomials, and binary64 rounding sit outside the formal proofs. Companion exact-$\mathbb{Q}$ witness and trace checks live in [`theorems/gauge-quotient-pte-obstruction/`](../../theorems/gauge-quotient-pte-obstruction/README.md).

## Replay

```bash
lake build GaugeMatrix GaugeOrbit GaugeTraces GaugeExamples VerifyAxioms
lake env lean VerifyAxioms.lean
LEAN_PATH="$(lake env printenv LEAN_PATH)" leanchecker --fresh GaugeOrbit
```
