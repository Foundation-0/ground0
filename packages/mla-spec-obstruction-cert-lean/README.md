<!-- SPDX-License-Identifier: Apache-2.0 -->
# Speculative Decoding Unbiasedness, Clamped Sampling, MLA Prefix Rollback, and Recurrent SSM Obstruction (Pure-`Init` Lean `4.36.0`)

`MLASpecObstructionCert.lean` certifies `190/190` public theorems (`<= [propext, Quot.sound]`, zero `Classical.choice`, zero `sorryAx`) in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **Constructive ordered `RatQ` field & speculative unbiasedness:** `spec_unbiased` proves exact rejection-sampling marginal unbiasedness universally over valid probability distributions `IsProbDist V p` and `IsProbDist V q`, splitting cleanly across `beta < 1` and `beta = 1`.
- **Clamped `tok-0` sampling & EOS length safety:** `invCDFClamped_tok0_iff` establishes exact `0` iff `u < p 0` for `0 <= u < 1` (contrasted with `unclamped_cdf_spurious_tok0_witness`), and `eos_trim_preserves_valid` / `eos_trim_no_post_eos_tokens` prove exact post-EOS trimming versus `naive_eos_length_mismatch_witness`.
- **MLA prefix rollback vs. recurrent SSM collision impossibility:** `mla_prefix_rollback_exact` and `mla_zero_recompute_prefix_latents` certify exact slice rollback for latent caches, `ssm_rollback_impossible_of_collision` proves no deterministic inverse map `R` can recover collided recurrent states (instantiated on forget-zero, axis GDN, and tilted unit-key GDN matrices), and `ssm_ring_buffer_exact_rollback` proves exact checkpoint recovery by induction over `ssmRolloutTrace`.

## Scope Boundaries

- `split_attention_lse_merge_exact` formalises rational weighted-average merging rather than transcendental `exp`/`log`; `mla_rollback_attention_readout_exact` transports attention readouts along prefix cache equality via `congrArg`, and `hybrid_eka1_layer_stack_exact` bundles three separate invariants in a conjunction.
- `MLASpecObstructionCert.lean` uses two scoped `set_option ... in` bounds and zero external imports.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package mla-spec-obstruction-cert-lean --build
```
