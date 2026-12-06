<!-- SPDX-License-Identifier: Apache-2.0 -->
# Weight-Space Compiler Algebraic Normalisation, Dyadic Packing, and CSR Splice Verification (Pure-`Init` Lean `4.36.0`)

`WSCompilerCert.lean` certifies `119/119` public theorems in Pure-`Init` Lean `4.36.0` with `[]` empty axioms (`VerifyAxioms.lean` and `leanchecker --fresh`).

## What the Lean Kernel Certifies

- **Reflective ring normalisation & bilinear invariants:** `zNorm`, `zEvalPoly_zNorm`, bilinear MLA contraction (`mla`), and kernel intertwining invariance (`hbri`).
- **Low-bit dyadic packing, universal automaton parity, and PTQ drift:** Exact 2-bit/4-bit dyadic roundtrips (`round2`, `round4`, `dyadic_pair_round2`, `dyadic_pair_round4`), universal `toggleFn` compiled automaton parity (`compiled_parity_universal`), INT4 low-bit depth flips (`int4_low_bit_depth_witness`), and ties-to-even PTQ drift witnesses (`ptq_ties_even_k2`).
- **Unconditional `CSR.WellFormed` initialisation, preservation, and iterated splice:** Proves `(csrFromRules rs).WellFormed` unconditionally (`csrFromRules_wellFormed`), proves `(csrUpdate c e v).WellFormed` unconditionally from `c.WellFormed` across both `i <= e` and `i > e` regimes (`csrUpdate_wellFormed`), and establishes hit-row contents plus single-step and two-step non-target lookup preservation (`csrRow_update_eq`, `csrLookup_update_eq`, `csrLookup_fromRules_update_ne`, `csrLookup_update_two_ne`).

## Scope Boundaries

- `CSR.WellFormed` proves monotonicity of `rowPtr` and `rowPtr i <= entries.length`; `csrRow` slices strictly `[rowPtr j.castSucc, rowPtr j.succ)`, so lookup preservation holds across all reachable `from_rules`/`update` states without needing an extra `rowPtr n = entries.length` conjunct.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package ws-compiler-cert-lean --build
```
