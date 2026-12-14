# HoneX24 24-Byte Strictly-Causal `Q32.32` Budget Controller Certificates

A streaming escalation controller does not need a 2,048-step sliding history buffer to enforce a sharp long-horizon budget: three signed 64-bit fixed-point slots (`192` bits = `24` bytes, a $341.\overline{3}\times$ reduction relative to an 8,192-byte window) suffice when the debt, threshold, and drift accumulators are updated causally in `Q32.32` arithmetic with saturating anti-windup bounds.

[`HoneX24CausalCert.lean`](HoneX24CausalCert.lean) formalises the exact fixed-point specification of `src/honex_24b.h`: bijective 192-bit bitpacking, exact C11 floor-shift arithmetic (`fshr`), invariant-box preservation across arbitrary traces, zero signed `int64` overflow across every intermediate product and sum, unconditional adversarial budget bounds via debt super-telescoping, two-sided conservation on unsaturated windows, anti-windup descent under hard caps, and a sharp single-step jump obstruction showing why per-step spikes cannot be tightened further.

## Pure-`Init` Lean `4.36.0` Verification (`HoneX24CausalCert.lean`)

All `40/40` public theorems (`23` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`7 []`, `33 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `HoneX24CausalCert`, `VerifyAxioms`):

- **24-byte layout and bijective encoding (`8` theorems):** `state_bits_eq_192` (`[]`), `state_bytes_eq_24` (`[]`), `compression_ratio_w2048_exact` (`[]`), `pack192_lt_pow192` (`[]`), `unpack192_pack192`, `pack192_injective`, `encodeI64_lt_u64Mod`, `decodeI64_encodeI64`.
- **Clamping and exact C11 arithmetic floor-shift (`10` theorems):** `clampInt_bounds`, `clampInt_le_right`, `clampInt_eq_self`, `fshr_zero`, `c11_neg_fshr_exact`, `fshr_nonneg`, `fshr_le_of_mul_ge`, `fshr_ge_of_mul_le`, `fshr_abs_le`, `fshr_mono_right`.
- **Configuration validity, invariant box, and `int64` non-overflow (`13` theorems):** `default_config_p10_valid` (`[]`), `default_config_p05_valid` (`[]`), `init_in_box`, `in_box_fits_int64`, `state24_pack_unpack_roundtrip`, `step_scale_bounds`, `step_prod_and_adj_no_overflow`, `step_eta_and_tau_no_overflow`, `step_debt_and_drift_no_overflow`, `step_no_overflow_all_intermediates`, `step_preserves_box`, `step_esc_binary` (`[]`), `trace_preserves_box`.
- **Super-telescoping budget conservation, anti-windup, and sharp obstruction (`9` theorems):** `init_upper_debt_safe`, `step_preserves_upper_debt_safe`, `step_debt_super_telescoping`, `trace_super_telescoping`, `unconditional_adversarial_budget_bound`, `exact_telescoping_conservation`, `unsaturated_window_two_sided_bound`, `anti_windup_hard_cap_still_descends`, `step_jump_single_step_growth_obstruction`.

## Scope and Provenance

- **Upstream provenance:** [`Moissanite-Labs/hone#22`](https://github.com/Moissanite-Labs/hone/pull/22) at commit [`205aa6657d2af0a099ddb7155d893301f4a7e0a2`](https://github.com/Moissanite-Labs/hone/commit/205aa6657d2af0a099ddb7155d893301f4a7e0a2) (`Apache-2.0` license).
- **Scope boundary:** The Lean theorems verify the mathematical fixed-point transition function, bit-packing bijectivity, `int64` range safety, and adversarial budget bounds. Equivalence between the C11 source `src/honex_24b.h` and this Lean transition model is tested empirically via C11/Python differential suites in the companion pull request rather than proved by a verified C compiler.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh HoneX24CausalCert
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
