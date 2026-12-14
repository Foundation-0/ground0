# Blackwell `sm_120a` `K8V4-FWHT` Softmax-Key Wilkinson-Tube Law and Nibble Bijection

Softmax sits between attention keys and values as an asymmetric nonlinear boundary: quantising values enters linearly inside a convex combination with bounded Lipschitz envelope, whereas quantising keys perturbs logits inside an exponential where crossing the top-2 gap flips attention mass abruptly. Applying a Sylvester Walsh–Hadamard rotation (`d = 2, 4, 8, 16, 128`) preserves inner products while spreading worst-case coordinate spikes uniformly, and packing asymmetric `K8V4` values into byte nibbles admits an exact bijection with closed-form KV-cache byte budgets.

## Pure-`Init` Lean `4.36.0` Verification (`K8V4SoftmaxTubeLaw.lean`)

All `27/27` public theorems (`15` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`2 []`, `25 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `K8V4SoftmaxTubeLaw`, `VerifyAxioms`):

- **Value-side convex Lipschitz linearity and split-KV merge:** `weightedSum_sub`, `weightedSum_value_upper_bound`, `weightedSum_value_lower_bound`, `weightedSum_value_lipschitz_envelope`, `weightedSum_constant_exact`, `weightedSum_scale_weights`, and `split_kv_merge_exact`.
- **Key-side logit-margin Wilkinson-tube law and `K4`/`K8` separation:** `logit_margin_shift_invariant`, `key_margin_flip_iff`, `wilkinson_tube_margin_preserved`, and `k4_cliff_vs_k8_preservation_and_v_linearity_witness`.
- **Sylvester Walsh–Hadamard orthogonality, involution, and impulse dispersion:** `hadamard_entry_sq`, `hadamard_symm`, `hadamard_gram_sylvester`, `hadamard_orthog_d2`, `hadamard_orthog_d4`, `hadamard_orthog_d8`, `hadamard_orthog_d16`, `hadamard_orthog_d128`, `hadamard_involution`, `hadamard_inner_product_preservation`, and `hadamard_impulse_uniform_spread`.
- **`K8V4` nibble pack/unpack bijection, E2M1 symmetry, and byte budgets:** `k8v4_nibble_pack_unpack_lo`, `k8v4_nibble_pack_unpack_hi`, `k8v4_nibble_unpack_pack_byte`, `e2m1_symmetry_and_nonzero_distinct`, and `kv_byte_budget_exact_identities`.

## Scope and Provenance

- **Upstream provenance:** [`Moissanite-Labs/silikernels#38`](https://github.com/Moissanite-Labs/silikernels/pull/38) at commit [`4dbf20ae7f4a07103de03d42cc9eec5e699dc072`](https://github.com/Moissanite-Labs/silikernels/commit/4dbf20ae7f4a07103de03d42cc9eec5e699dc072) (`Apache-2.0` license).
- **Hosting adaptation:** The proof module `K8V4SoftmaxTubeLaw.lean` is verbatim from the upstream commit; the axiom-audit file is named `VerifyAxioms.lean` to match `ground0` package layout.
- **Scope boundary:** This package certifies exact integer/bit-level algebra for weighted value envelopes, key-margin flip conditions, Sylvester Hadamard orthogonality through `d = 128`, nibble packing bijections, and exact KV byte budgets. Blackwell `sm_120a` CUDA benchmarks, synthetic KL/top-1 flip evaluations, and the FP8 negative control reside in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh K8V4SoftmaxTubeLaw
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
