# Batched Tensor-Core Dual-Projection (`Joint1b x 4/6`) and GPU-Resident `Hone-X 24B` Epilogue

Single-token autoregressive decode is bandwidth-bound, whereas batched decode ($B \ge 2$) crosses an arithmetic-intensity ridge where Tensor-Core `HMMA` throughput overtakes SIMT `HFMA2`. Because the $16 \times 16$ Walsh–Hadamard matrix $H_{16}$ is symmetric and orthogonal ($H_{16}^2 = 16 I_{16}$), lifting the dual-projection identity to a batched activation matrix $X \in \mathbb{R}^{K \times B}$ moves the butterfly out of the inner GEMM loop into a single $O(BK)$ pre-pass that amortises across all $N$ output rows. Pairing that batched GEMM with a fused LM-head top-2 reduction and a 24-byte `Q32.32` causal controller requires associative merge order and box-preserving, fail-closed step updates across disjoint sequences.

## Pure-`Init` Lean `4.36.0` Verification (`BatchedDualProjectionHoneX.lean`)

All `42/42` public theorems (`25` upstream headline theorems plus `17` public finite-sum and total-order helper theorems audited 1-to-1; `0` private helpers) compile against Lean `4.36.0`'s core `Init` prelude alone (`packages = []`, zero Mathlib, zero `omega`, zero `sorry`, zero `native_decide`) with axioms strictly inside `{propext}` (`9 []`, `33 [propext]`, `0 [Quot.sound]`) and pass cold kernel replay under `leanchecker --fresh` (`2/2` modules: `BatchedDualProjectionHoneX`, `VerifyAxioms`):

- **Batched dual-projection and Walsh–Hadamard algebra:** `h16_symm`, `h16_orthog_self`, `h16_orthog_ne`, `batched_block_dual_proj`, `batched_dual_proj_gated_partition`, `batched_dual_proj_multi_block`, `scale_factor_commutes`, and `pretransform_amortization_strict` (with finite-sum linearity helpers `sumN_congr`–`sumN_swap`).
- **Bitwidth accounting and Tensor-Core ridge dominance:** `exact_block_bit_widths`, `joint1b46_vs_bf16_bw_bounds`, `joint1b46_vs_plain_overhead_lt_24pct`, `exceedsRidge_mono_B`, `tc_dominates_simt_above_ridge`, and `sm120_concrete_ridge_witness`.
- **GPU-resident `Hone-X 24B` epilogue and fail-closed batch folds:** `clampInt_bounds`, `fshrInt_eq_ediv`, `validConfig_neg_dmax_le_dmax`, `honex_step_preserves_box`, `honex_hard_debt_cap_blocks_finite`, `gpu_epilogue_nonfinite_fail_closed`, `gpu_epilogue_preserves_box`, `batched_disjoint_seq_commute`, and `batched_fold_preserves_all_boxes`.
- **Commutative, associative top-2 margin reduction:** `mergeTop2_ordered_and_nonneg_margin`, `mergeTop2_comm`, and `mergeTop2_assoc` (supported by total-order lattice laws `leEntry_refl`–`maxEntry_eq_left_of_le`).

## Scope and Provenance

- **Upstream provenance:** [`Moissanite-Labs/silikernels#36`](https://github.com/Moissanite-Labs/silikernels/pull/36) at commit [`845f4229de0e1aee27ba1bf03f6701091447d730`](https://github.com/Moissanite-Labs/silikernels/commit/845f4229de0e1aee27ba1bf03f6701091447d730) (`Apache-2.0` license).
- **Hosting adaptation:** The proof module `BatchedDualProjectionHoneX.lean` is verbatim from the upstream commit; `VerifyAxioms.lean` extends the upstream 25-theorem audit to check all `42/42` public declarations 1-to-1 in declaration order.
- **Scope boundary:** This package certifies exact integer algebra for batched dual-projection linearity, compression ratios, ridge monotonicity, fixed-point box invariance, and top-2 reduction associativity. Blackwell `sm_120a` PTX/SASS lowering, NVML power telemetry, and the latency overhead trade-off of the fused epilogue reside in the upstream pull request.

## Reproducing Everything

```bash
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh BatchedDualProjectionHoneX
LEAN_NUM_THREADS=1 lake env leanchecker --fresh VerifyAxioms
```
