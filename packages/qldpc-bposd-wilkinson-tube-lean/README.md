# qLDPC CSS Syndrome Soundness, Min-Sum Algebra, and Wilkinson-Tube Guarded OSD

Belief-propagation plus ordered-statistics decoding (BP+OSD) on CSS quantum LDPC codes depends on three algebraic invariants: stabilizer cosets must vanish under the orthogonal check matrix without changing logical parity, normalized min-sum (`alpha = 5/8`) check-node updates must preserve sign exclusion and contractive monotonicity, and OSD's reliability-column sort must not pick the wrong pivot basis when quantized log-likelihood ratios sit within roundoff error $\varepsilon$ of a tie.

This package formalises all three layers in Pure-`Init` Lean `4.36.0`, culminating in extensional equivalence between the two-tier Wilkinson-tube guarded OSD column comparator (fast quantized comparison outside the closed $2\varepsilon$ band, exact integer fallback inside) and the exact canonical comparator, together with sharp boundary witnesses showing that a $2\varepsilon$ gap admits a tie and a $2\varepsilon - 1$ gap admits strict priority inversion.

## Pure-`Init` Lean `4.36.0` Verification (3 Modules)

All `40/40` public theorems (`24` primary domain theorems plus `16` public algebraic helper theorems, alongside `9` private helpers) across `CssSyndromeSoundness`, `MinSumAlgebra`, and `OsdWilkinsonTube` compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`14 []`, `26 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`4/4` modules including `VerifyAxioms`):

- **`CssSyndromeSoundness` (`21` theorems):** `GF(2)` XOR/dot-product algebra, `syndrome_xor_linear`, `dotBool_inRowSpace_zero`, `syndrome_inRowSpace_zero`, `css_syndrome_invariance`, `residual_in_kernel_of_valid_decode`, `logical_parity_stabilizer_invariant`, and `fom_champions_and_null_exact` (`[]`).
- **`MinSumAlgebra` (`12` theorems):** sign monoid associativity/commutativity/involution, `signProd_extrinsic_cancel`, `signedMsg_roundtrip`, `listMinMag_le_mem`, `listMinMag_nonneg_int`, and exact `5/8` round-half-to-even scaling (`scale58Rne_zero`, `scale58Rne_contractive`, `scale58Rne_monotone`).
- **`OsdWilkinsonTube` (`7` theorems):** `wilkinson_tube_preserves_lt`, `wilkinson_tube_no_inversion`, `wilkinson_observed_gap_certifies_exact`, `wilkinson_boundary_tie_witness`, `wilkinson_subboundary_inversion_witness`, `osd_comparator_invariant_when_tube_separated`, and `wilkinson_guarded_comparator_exact`.

## Scope and Provenance

- **Upstream provenance:** [`Foundation-0/math0#111`](https://github.com/Foundation-0/math0/pull/111) at commit [`5da03f8e9f38206c8721d7958ab84c78f2eef208`](https://github.com/Foundation-0/math0/commit/5da03f8e9f38206c8721d7958ab84c78f2eef208) (`Apache-2.0` license). Module paths are flattened to top-level Pure-`Init` libraries (`CssSyndromeSoundness`, `MinSumAlgebra`, `OsdWilkinsonTube`), and `VerifyAxioms.lean` checks all 40 public declarations (the 24 primary theorems printed upstream plus the 16 public helper theorems).
- **Scope boundary:** The Lean modules certify the algebraic decoder invariants and Wilkinson-tube comparator equivalence over exact Boolean and integer arithmetic. Monte Carlo code-capacity threshold curves and hardware LLR quantization sweeps live in the companion pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
for mod in CssSyndromeSoundness MinSumAlgebra OsdWilkinsonTube VerifyAxioms; do
  LEAN_NUM_THREADS=1 lake env leanchecker --fresh "$mod"
done
```
