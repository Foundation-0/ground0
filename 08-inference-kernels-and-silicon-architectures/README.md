# Inference Kernels and Silicon Architectures

> Topic `08-inference-kernels-and-silicon-architectures` of [Ground Zero](https://github.com/Foundation-0/ground0). 13 verified public entries.

Measured inference kernels, quantized model releases, verified compilers and the silicon and telemetry constraints that bound them.

Every result below is published in its own originating public repository. Ground Zero records the originating commit and links to a local package when one is available.

**Pure-Init Lean 4.36.0 theorems in this topic: 288.**

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [Siliconcordat Layer-1 hardware theory and verification limits](#siliconcordat-loom-hardware-theory) | `2026-11-19T08:11:53Z` | `N1` | `exact-Q` |
| 2 | [Bare-metal zero-spill Ampere sm_86 and AVX-512 kernel foundry](#silikernels-zero-spill-foundry) | `2026-11-25T13:08:28Z` | `N1` | `CUDA` |
| 3 | [Trig-free rational CayleySU2 beats RoPE at 4x length on zero-spill sm_86](#holosphere-cayleysu2-silicon) | `2026-11-25T22:16:04Z` | `N1` | `CUDA` |
| 4 | [NVML ~10 Hz zero-order-hold power-telemetry obstruction](#silisense-zoh-obstruction) | `2026-11-25T23:32:19Z` | `N1` | `empirical` |
| 5 | [Lean-verified zero-spill sm_86 PTX and AVX-512 micro-compiler](#holoemit-verified-compiler) | `2026-11-26T11:21:28Z` | `N2` | `Lean4` |
| 6 | [SiliQwen 1.0 4.5-bpw A_16 flagship release](#siliqwen-1-0-release) | `2026-11-27T17:11:18Z` | `N1` | `CUDA` |
| 7 | [SiliGemma-4-E2B Form A/Form B zero-spill releases](#siligemma-formab-release) | `2026-11-27T21:06:42Z` | `N1` | `CUDA` |
| 8 | [Silqing V1 zero-spill Inkling-2-Mini engine](#silqing-v1-release) | `2026-11-28T07:50:54Z` | `N1` | `CUDA` |
| 9 | [Zero-backpropagation evolutionary-strategies training and prefix hoisting](#silitrain-zero-backprop-es) | `2026-11-28T11:46:51Z` | `N1` | `empirical` |
| 10 | [Fail-closed tokenizer contracts and 262K CPU-PLE DMA](#silitok-fail-closed-contracts) | `2026-11-28T11:48:08Z` | `N1` | `C11` |
| 11 | [Moissanite Labs stack reproducibility manifest and DAG planner](#silistack-reproducibility-dag) | `2026-11-28T12:00:46Z` | `N1` | `methodology` |
| 12 | [Pure-Init persistent GPU work-queue safety, bounded EF epoch-drain liveness, 6/6 reachable protocol mutations, and Ampere sm_86 static SASS/PTX auditor (152 pure-Init Lean 4.36.0 declarations)](#sm86-workqueue-verifier) (pending merge) | `2026-12-02T21:41:44Z` | `N1` | `Lean4` |
| 13 | [Exact gauge and rotary intertwiners](#cross-arch-gauge-intertwiner) | `2026-12-16T00:06:18Z` | `N1` | `Lean4` |

---

## Siliconcordat Layer-1 hardware theory and verification limits

- **Slug:** `siliconcordat-loom-hardware-theory`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-19T08:11:53Z`
- **Author date (UTC):** `2026-11-19T08:11:53Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-19T08:11:53Z`
- **Originating commit:** [`d5564c296aab916d21c98a94854411b1f77b1271`](https://github.com/siliconcordat/loom/commit/d5564c296aab916d21c98a94854411b1f77b1271)
- **Preservation tag:** [`preserve/ground0/siliconcordat-loom-hardware-theory`](https://github.com/siliconcordat/loom/releases/tag/preserve/ground0/siliconcordat-loom-hardware-theory)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`siliconcordat/loom`](https://github.com/siliconcordat/loom) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `NOASSERTION`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Derives hardware physics, formal-verification limits and weight-subspace math from measured bottlenecks with roofline arithmetic and analytical verification scripts. Verified by convergence verifiers and exact replay; contains no RTL/drivers so theory never blocks delivery.

**Verification.** Derives hardware physics, formal-verification limits and weight-subspace math from measured bottlenecks with roofline arithmetic and analytical verification scripts. Verified by convergence verifiers and exact replay; contains no RTL/drivers so theory never blocks delivery.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/siliconcordat/loom/blob/d5564c296aab916d21c98a94854411b1f77b1271/README.md)

---

## Bare-metal zero-spill Ampere sm_86 and AVX-512 kernel foundry

- **Slug:** `silikernels-zero-spill-foundry`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-25T13:08:28Z`
- **Author date (UTC):** `2026-11-25T13:08:28Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-25T13:08:28Z`
- **Originating commit:** [`34e07603ab679b36c5ee5edfc10d192a58d226b2`](https://github.com/Moissanite-Labs/silikernels/commit/34e07603ab679b36c5ee5edfc10d192a58d226b2)
- **Preservation tag:** [`preserve/ground0/silikernels-zero-spill-foundry`](https://github.com/Moissanite-Labs/silikernels/releases/tag/preserve/ground0/silikernels-zero-spill-foundry)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/silikernels`](https://github.com/Moissanite-Labs/silikernels) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `CUDA` - measured on GPU hardware

**Discovery.** Rewrites A_16 lattice-quantization, Block-H4 Walsh-Hadamard fusion and full-model inference kernels as bare-metal sm_86 PTX/SASS and Intel AVX-512 with zero register spills, including holonomy scan, Cayley2x2, dp4a22, IMMA K=64 and 0-ULP tree reduction. Verified by ptxas/SASS receipts (0 B stack/spill, 0 LDL/STL) and exact parity tests.

**Verification.** Rewrites A_16 lattice-quantization, Block-H4 Walsh-Hadamard fusion and full-model inference kernels as bare-metal sm_86 PTX/SASS and Intel AVX-512 with zero register spills, including holonomy scan, Cayley2x2, dp4a22, IMMA K=64 and 0-ULP tree reduction. Verified by ptxas/SASS receipts (0 B stack/spill, 0 LDL/STL) and exact parity tests.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/README.md)
- [`cuda/sm86/aletheion_sm86_ptx_foundry.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/aletheion_sm86_ptx_foundry.cu)
- [`cuda/sm86/hf_reference_sm86_a16_blockh4.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/hf_reference_sm86_a16_blockh4.cu)
- [`cuda/sm86/qwen25_sm86_a16_engine.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/qwen25_sm86_a16_engine.cu)
- [`cuda/sm86/rtx3080_live_llm_transcode_kernels.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/rtx3080_live_llm_transcode_kernels.cu)
- [`cuda/sm86/rtx3080_qwen3b_kernels.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/rtx3080_qwen3b_kernels.cu)
- [`cuda/sm86/sm86_a16_blockh4_kernel.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/sm86_a16_blockh4_kernel.cu)
- [`cuda/sm86/sm86_s69_sorted_blockh4_kernel.cu`](https://github.com/Moissanite-Labs/silikernels/blob/34e07603ab679b36c5ee5edfc10d192a58d226b2/cuda/sm86/sm86_s69_sorted_blockh4_kernel.cu)

---

## Trig-free rational CayleySU2 beats RoPE at 4x length on zero-spill sm_86

- **Slug:** `holosphere-cayleysu2-silicon`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-25T22:16:04Z`
- **Author date (UTC):** `2026-11-25T22:16:04Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-25T22:16:04Z`
- **Originating commit:** [`bc1e45d3ef58e4841f1954a0f046cdc5783cdc1d`](https://github.com/Moissanite-Labs/holosphere/commit/bc1e45d3ef58e4841f1954a0f046cdc5783cdc1d)
- **Preservation tag:** [`preserve/ground0/holosphere-cayleysu2-silicon`](https://github.com/Moissanite-Labs/holosphere/releases/tag/preserve/ground0/holosphere-cayleysu2-silicon)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `CUDA` - measured on GPU hardware

**Discovery.** A trig-free pure-rational CayleySU2 rotation runs inside 27/27 zero-spill sm_86 kernels and beats RoPE-2D-nGPT by -11.31% equal-wall-clock BPB at T=2048 (4x length) at 0.80x mJ/tok. Verified on live RTX 3080 Laptop silicon with honest in-distribution scope notes.

**Verification.** A trig-free pure-rational CayleySU2 rotation runs inside 27/27 zero-spill sm_86 kernels and beats RoPE-2D-nGPT by -11.31% equal-wall-clock BPB at T=2048 (4x length) at 0.80x mJ/tok. Verified on live RTX 3080 Laptop silicon with honest in-distribution scope notes.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/holosphere/blob/bc1e45d3ef58e4841f1954a0f046cdc5783cdc1d/README.md)

---

## NVML ~10 Hz zero-order-hold power-telemetry obstruction

- **Slug:** `silisense-zoh-obstruction`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-25T23:32:19Z`
- **Author date (UTC):** `2026-11-25T23:32:19Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-25T23:32:19Z`
- **Originating commit:** [`21783a0e65782f9253a6af7bd8c4a94e41a63ed1`](https://github.com/Moissanite-Labs/silisense/commit/21783a0e65782f9253a6af7bd8c4a94e41a63ed1)
- **Preservation tag:** [`preserve/ground0/silisense-zoh-obstruction`](https://github.com/Moissanite-Labs/silisense/releases/tag/preserve/ground0/silisense-zoh-obstruction)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/silisense`](https://github.com/Moissanite-Labs/silisense) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `empirical` - measured against real-world data or instrumentation

**Discovery.** Shows GA104M NVML board power updates at ~10 Hz zero-order-hold steps versus ~1 kHz RAPL MSRs, so high-rate polling yields >90% zero increments and IAAFT surrogates inflate phase-dispersion scores to 31-446 sigma. Verified by live silicon telemetry with an actionable resampling remedy; also records HoloSphere-V2 6.30x faster / 5.97x lower-energy signatures.

**Verification.** Shows GA104M NVML board power updates at ~10 Hz zero-order-hold steps versus ~1 kHz RAPL MSRs, so high-rate polling yields >90% zero increments and IAAFT surrogates inflate phase-dispersion scores to 31-446 sigma. Verified by live silicon telemetry with an actionable resampling remedy; also records HoloSphere-V2 6.30x faster / 5.97x lower-energy signatures.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/silisense/blob/21783a0e65782f9253a6af7bd8c4a94e41a63ed1/README.md)

---

## Lean-verified zero-spill sm_86 PTX and AVX-512 micro-compiler

- **Slug:** `holoemit-verified-compiler`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-26T11:21:28Z`
- **Author date (UTC):** `2026-11-26T11:21:28Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-26T11:28:51Z`
- **Originating commit:** [`e0e843e3a118a12dcfc9562df6a7373bf1a2b591`](https://github.com/Moissanite-Labs/holoemit/commit/e0e843e3a118a12dcfc9562df6a7373bf1a2b591)
- **Preservation tag:** [`preserve/ground0/holoemit-verified-compiler`](https://github.com/Moissanite-Labs/holoemit/releases/tag/preserve/ground0/holoemit-verified-compiler)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** A dependency-free Lean 4.36 verified zero-spill micro-compiler emits sm_86 PTX 7.5 and 16-lane AVX-512 C11 with end-to-end lowering soundness and exhaustive A_16 SECDED proofs (2048 codewords, 32768 SEC states, 245760 DED states). Verified by 24 pure-Init theorems, cold leanchecker replay and offline ptxas/gcc parity.

**Verification.** A dependency-free Lean 4.36 verified zero-spill micro-compiler emits sm_86 PTX 7.5 and 16-lane AVX-512 C11 with end-to-end lowering soundness and exhaustive A_16 SECDED proofs (2048 codewords, 32768 SEC states, 245760 DED states). Verified by 24 pure-Init theorems, cold leanchecker replay and offline ptxas/gcc parity.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`lean/AxiomAudit.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/AxiomAudit.lean)
- [`lean/HoloEmit.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmit.lean)
- [`lean/HoloEmit/EmitAVX512.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmit/EmitAVX512.lean)
- [`lean/HoloEmit/EmitPTX.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmit/EmitPTX.lean)
- [`lean/HoloEmit/IR.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmit/IR.lean)
- [`lean/HoloEmit/Proofs.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmit/Proofs.lean)
- [`lean/HoloEmit/RegAlloc.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmit/RegAlloc.lean)
- [`lean/HoloEmitDump.lean`](https://github.com/Moissanite-Labs/holoemit/blob/e0e843e3a118a12dcfc9562df6a7373bf1a2b591/lean/HoloEmitDump.lean)

---

## SiliQwen 1.0 4.5-bpw A_16 flagship release

- **Slug:** `siliqwen-1-0-release`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-27T17:11:18Z`
- **Author date (UTC):** `2026-11-27T17:11:18Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-27T17:11:48Z`
- **Originating commit:** [`cc452cc68a2528f2cd0cf1c17060d9c9cdabe1e1`](https://github.com/Moissanite-Labs/siliqwen/commit/cc452cc68a2528f2cd0cf1c17060d9c9cdabe1e1)
- **Preservation tag:** [`preserve/ground0/siliqwen-1-0-release`](https://github.com/Moissanite-Labs/siliqwen/releases/tag/preserve/ground0/siliqwen-1-0-release)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/siliqwen`](https://github.com/Moissanite-Labs/siliqwen) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `CUDA` - measured on GPU hardware

**Discovery.** Ships SiliQwen 1.0 at 4.5 bpw with an A_16 anchor, WT2 PPL 13.9783, GSM8K Pass@1 9.38%, zero SECDED errors and 0.0 reload diff, published as ahrazzle/SiliQwen-1.0. Verified by green CI, a held-out Pareto suite and an independent non-Claude external audit.

**Verification.** Ships SiliQwen 1.0 at 4.5 bpw with an A_16 anchor, WT2 PPL 13.9783, GSM8K Pass@1 9.38%, zero SECDED errors and 0.0 reload diff, published as ahrazzle/SiliQwen-1.0. Verified by green CI, a held-out Pareto suite and an independent non-Claude external audit.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/siliqwen/blob/cc452cc68a2528f2cd0cf1c17060d9c9cdabe1e1/README.md)

---

## SiliGemma-4-E2B Form A/Form B zero-spill releases

- **Slug:** `siligemma-formab-release`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-27T21:06:42Z`
- **Author date (UTC):** `2026-11-27T21:06:42Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-27T21:06:42Z`
- **Originating commit:** [`b126d25c69a6de901df2a32651a77d133dd5634a`](https://github.com/Moissanite-Labs/siligemma/commit/b126d25c69a6de901df2a32651a77d133dd5634a)
- **Preservation tag:** [`preserve/ground0/siligemma-formab-release`](https://github.com/Moissanite-Labs/siligemma/releases/tag/preserve/ground0/siligemma-formab-release)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/siligemma`](https://github.com/Moissanite-Labs/siligemma) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `CUDA` - measured on GPU hardware

**Discovery.** Ships SiliGemma-4-E2B Form A (drop-in) and Form B (anchor-free bare-metal sm_86) with 20/20 zero-spill kernels, a 0-byte-KV L25..L33 K=2 44-layer recurrent loop (rho_hat=0.1062) and zero SECDED across 142M codewords. Verified by green CI and live-silicon receipts; published as ahrazzle/SiliGemma-4-E2B-FormA and FormB-Native.

**Verification.** Ships SiliGemma-4-E2B Form A (drop-in) and Form B (anchor-free bare-metal sm_86) with 20/20 zero-spill kernels, a 0-byte-KV L25..L33 K=2 44-layer recurrent loop (rho_hat=0.1062) and zero SECDED across 142M codewords. Verified by green CI and live-silicon receipts; published as ahrazzle/SiliGemma-4-E2B-FormA and FormB-Native.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/siligemma/blob/b126d25c69a6de901df2a32651a77d133dd5634a/README.md)

---

## Silqing V1 zero-spill Inkling-2-Mini engine

- **Slug:** `silqing-v1-release`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T07:50:54Z`
- **Author date (UTC):** `2026-11-28T07:50:54Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T07:50:54Z`
- **Originating commit:** [`9fa33b768bf6f6442a31894944e70068de819340`](https://github.com/Moissanite-Labs/silqing/commit/9fa33b768bf6f6442a31894944e70068de819340)
- **Preservation tag:** [`preserve/ground0/silqing-v1-release`](https://github.com/Moissanite-Labs/silqing/releases/tag/preserve/ground0/silqing-v1-release)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/silqing`](https://github.com/Moissanite-Labs/silqing) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `CUDA` - measured on GPU hardware

**Discovery.** Ships Silqing V1 with 166 zero-spill ptxas entries, 8.58e-6 B=1 logit parity, a static arena with 0-byte dynamic decode allocation and a HYST_2 ultrametric cache at 94.79% hit / 95.20% chatter cut. Verified on RTX 3080 Laptop sm_86 with NVML throughput/energy receipts; published as ahrazzle/Silqing.

**Verification.** Ships Silqing V1 with 166 zero-spill ptxas entries, 8.58e-6 B=1 logit parity, a static arena with 0-byte dynamic decode allocation and a HYST_2 ultrametric cache at 94.79% hit / 95.20% chatter cut. Verified on RTX 3080 Laptop sm_86 with NVML throughput/energy receipts; published as ahrazzle/Silqing.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/silqing/blob/9fa33b768bf6f6442a31894944e70068de819340/README.md)
- [`verify_silqing.py`](https://github.com/Moissanite-Labs/silqing/blob/9fa33b768bf6f6442a31894944e70068de819340/verify_silqing.py)

---

## Zero-backpropagation evolutionary-strategies training and prefix hoisting

- **Slug:** `silitrain-zero-backprop-es`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T11:46:51Z`
- **Author date (UTC):** `2026-11-28T11:46:51Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T11:46:51Z`
- **Originating commit:** [`732a7b6296f60face136ebbd72ad0b6da9eccbe1`](https://github.com/Moissanite-Labs/silitrain/commit/732a7b6296f60face136ebbd72ad0b6da9eccbe1)
- **Preservation tag:** [`preserve/ground0/silitrain-zero-backprop-es`](https://github.com/Moissanite-Labs/silitrain/releases/tag/preserve/ground0/silitrain-zero-backprop-es)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/silitrain`](https://github.com/Moissanite-Labs/silitrain) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `empirical` - measured against real-world data or instrumentation

**Discovery.** A zero-dependency 0-byte-backprop ES training, prefix-hoisting, functor-adapted valve and calibration library for quantized/recurrent LLMs. Verified by deterministic pure-Python core algorithms and calibration gates with leak-safe eval contracts.

**Verification.** A zero-dependency 0-byte-backprop ES training, prefix-hoisting, functor-adapted valve and calibration library for quantized/recurrent LLMs. Verified by deterministic pure-Python core algorithms and calibration gates with leak-safe eval contracts.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/README.md)
- [`silitrain/__init__.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/__init__.py)
- [`silitrain/__main__.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/__main__.py)
- [`silitrain/_validation.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/_validation.py)
- [`silitrain/calibration.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/calibration.py)
- [`silitrain/cli.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/cli.py)
- [`silitrain/es_core.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/es_core.py)
- [`silitrain/eval_harness.py`](https://github.com/Moissanite-Labs/silitrain/blob/732a7b6296f60face136ebbd72ad0b6da9eccbe1/silitrain/eval_harness.py)

---

## Fail-closed tokenizer contracts and 262K CPU-PLE DMA

- **Slug:** `silitok-fail-closed-contracts`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T11:48:08Z`
- **Author date (UTC):** `2026-11-28T11:48:08Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T11:48:08Z`
- **Originating commit:** [`28753d4af957db3ef771a5ac45272d9d7e56c5ee`](https://github.com/Moissanite-Labs/silitok/commit/28753d4af957db3ef771a5ac45272d9d7e56c5ee)
- **Preservation tag:** [`preserve/ground0/silitok-fail-closed-contracts`](https://github.com/Moissanite-Labs/silitok/releases/tag/preserve/ground0/silitok-fail-closed-contracts)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/silitok`](https://github.com/Moissanite-Labs/silitok) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `C11` - compiled and executed C11 reference implementation

**Discovery.** Enforces a fail-closed bos_token_id=2 contract (blocking a ~6.45-nat WikiText-2 collapse), a Neumaier token-weighted NLL accumulator and a 262K-vocabulary CPU-PLE async double-buffered DMA with bit-exact parity. Verified by cross-language C11/C++20/Python 0-ULP parity and 3-mode isolated tests.

**Verification.** Enforces a fail-closed bos_token_id=2 contract (blocking a ~6.45-nat WikiText-2 collapse), a Neumaier token-weighted NLL accumulator and a 262K-vocabulary CPU-PLE async double-buffered DMA with bit-exact parity. Verified by cross-language C11/C++20/Python 0-ULP parity and 3-mode isolated tests.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/README.md)
- [`include/silitok_contract.h`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/include/silitok_contract.h)
- [`silitok/__init__.py`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/silitok/__init__.py)
- [`silitok/__main__.py`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/silitok/__main__.py)
- [`silitok/cli.py`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/silitok/cli.py)
- [`silitok/contracts.py`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/silitok/contracts.py)
- [`silitok/cpu_ple.py`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/silitok/cpu_ple.py)
- [`silitok/errors.py`](https://github.com/Moissanite-Labs/silitok/blob/28753d4af957db3ef771a5ac45272d9d7e56c5ee/silitok/errors.py)

---

## Moissanite Labs stack reproducibility manifest and DAG planner

- **Slug:** `silistack-reproducibility-dag`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T12:00:46Z`
- **Author date (UTC):** `2026-11-28T12:00:46Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T12:00:46Z`
- **Originating commit:** [`73b70049564d00f7f6e738a3158a56ddc7077eb1`](https://github.com/Moissanite-Labs/silistack/commit/73b70049564d00f7f6e738a3158a56ddc7077eb1)
- **Preservation tag:** [`preserve/ground0/silistack-reproducibility-dag`](https://github.com/Moissanite-Labs/silistack/releases/tag/preserve/ground0/silistack-reproducibility-dag)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/silistack`](https://github.com/Moissanite-Labs/silistack) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `methodology` - documented, replayable process rather than a numeric oracle

**Discovery.** Pins an 8-layer LLM stack as an acyclic DAG of 13 public repositories with a SHA-256 manifest and a host-readiness verifier. Verified by silistack doctor/plan CLI runs under 3x isolated -I CPU replay.

**Verification.** Pins an 8-layer LLM stack as an acyclic DAG of 13 public repositories with a SHA-256 manifest and a host-readiness verifier. Verified by silistack doctor/plan CLI runs under 3x isolated -I CPU replay.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/silistack/blob/73b70049564d00f7f6e738a3158a56ddc7077eb1/README.md)
- [`stack_manifest.json`](https://github.com/Moissanite-Labs/silistack/blob/73b70049564d00f7f6e738a3158a56ddc7077eb1/stack_manifest.json)

---

## Pure-Init persistent GPU work-queue safety, bounded EF epoch-drain liveness, 6/6 reachable protocol mutations, and Ampere sm_86 static SASS/PTX auditor (152 pure-Init Lean 4.36.0 declarations)

- **Slug:** `sm86-workqueue-verifier`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-02T21:41:44Z`
- **Author date (UTC):** `2026-12-02T21:41:44Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-02T21:41:44Z`
- **Originating commit:** [`e3486ec1455e4f202a0cbda199dd8d47241e261a`](https://github.com/Foundation-0/continuum/commit/e3486ec1455e4f202a0cbda199dd8d47241e261a)
- **Preservation tag:** [`preserve/ground0/sm86-workqueue-verifier`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/sm86-workqueue-verifier)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** pending merge ([`Foundation-0/continuum#36`](https://github.com/Foundation-0/continuum/pull/36), ref `pull/36/head`)
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 152

**Discovery.** Self-contained pure-Init Lean 4.36.0 concurrency library (S262WorkQueue: Model 51, Invariants 34, FiniteExhaustive 33, Mutations 34; 152 public declarations) paired with a zero-dependency Ampere sm_86 static SASS/PTX auditor (sm_86_sass_audit.py, 23 R5 controls): formalizes a lock-free persistent GPU work-queue and last-arriver epoch-drain protocol with relational Step and computable step? equivalence (step?_iff_Step); proves parametric universal safety for all capacities T >= 1 and workers W >= 1 (conservation, no-double-claim, epoch monotonicity, drain safety, last-arriver uniqueness, deadlock freedom, 1-step CTA claim/finish enabledness, and bounded existential EF epoch drain within 3T + 1 steps via workMeasure s <= 3 * s.capacity); verifies 6 exhaustive finite-state BFS suites via pure kernel decide (zero native_decide); proves 6/6 broken/deadlock protocol mutations (missing GPU atomic, missing release fence, premature epoch drain, unbounded ticket claims, ABA epoch reset, predicated-barrier deadlock) both reachable from initState and caught by safety/deadlock counterexamples; and pairs with a static Ampere sm_86 SASS/PTX auditor closing strong GPU-scope atomics/MMA, LDL/STL spill and 4-bank GPR conflict, dual-issue/predicated-barrier, and orthogonal cache-hint blind spots plus an exact-Fraction multi-metric Pareto gate.

**Verification.** Lean 4.36.0 pure Init (lean/lake-manifest.json packages: [], zero external requires, zero Mathlib); isolated temporary-directory lake build RC=0 (0 errors, 0 warnings). lean/VerifyAxioms.lean executes a live 1-to-1 #print axioms sweep across all 152 public declarations (31 axiom-free, 91 [propext], 30 [propext, Quot.sound]; 0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms) plus full compiled-environment Lean.collectAxioms audit (423/423 constants, 0 forbidden). sm_86_sass_audit.py --check --test passes byte-identically across python3 -I -B, -I -O -B, and -I -B -W error (23/23 R5 controls, O_NOFOLLOW ancestor-walked I/O, strict JSON, 6/6 broken mutations caught and proved reachable). Pinned at open pull-request head Foundation-0/continuum#36 (e3486ec1455e4f202a0cbda199dd8d47241e261a); pending merge.

**Law-4 novelty and scope.** Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Lock-free GPU-scope persistent work-queue atomics, streaming cache hints, multi-metric Pareto governance, and static SASS auditing (dgx-station-autoresearch, sm103_static_audit.ts), TLA+ mutation-testing methodology (everystate), and prior GPU kernel verification tools (GPUVerify, Faial, Coq PTX semantics, Lean 4 GPU DSLs) are credited prior art. Honest boundaries: all claims are strictly static (Ampere sm_86 SASS/PTX analysis anchored to offline ptxas V13.4.92 / cuobjdump reference syntax) and mathematical (pure-Init Lean 4.36.0 transition system); no live GPU silicon speedup or NVML energy measurement is claimed; parametric liveness establishes 1-step claim/finish enabledness and bounded existential EF epoch drain within 3T + 1 steps rather than fair-scheduled per-CTA starvation freedom under an adversarial scheduler; headerless PTX snippets without .version/.entry headers are a documented non-blocking parser edge. No N2 claim is made.

**Key files at the originating commit.**

- [`packages/sm86-workqueue-verifier/LICENSE`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/LICENSE)
- [`packages/sm86-workqueue-verifier/PRIOR_ART.md`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/PRIOR_ART.md)
- [`packages/sm86-workqueue-verifier/PROTOCOL.md`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/PROTOCOL.md)
- [`packages/sm86-workqueue-verifier/README.md`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/README.md)
- [`packages/sm86-workqueue-verifier/STAGE1_REPORT.md`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/STAGE1_REPORT.md)
- [`packages/sm86-workqueue-verifier/STAGE1_VERDICT.json`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/STAGE1_VERDICT.json)
- [`packages/sm86-workqueue-verifier/lean/S262WorkQueue.lean`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/S262WorkQueue.lean)
- [`packages/sm86-workqueue-verifier/lean/S262WorkQueue/FiniteExhaustive.lean`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/S262WorkQueue/FiniteExhaustive.lean)
- [`packages/sm86-workqueue-verifier/lean/S262WorkQueue/Invariants.lean`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/S262WorkQueue/Invariants.lean)
- [`packages/sm86-workqueue-verifier/lean/S262WorkQueue/Model.lean`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/S262WorkQueue/Model.lean)
- [`packages/sm86-workqueue-verifier/lean/S262WorkQueue/Mutations.lean`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/S262WorkQueue/Mutations.lean)
- [`packages/sm86-workqueue-verifier/lean/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/VerifyAxioms.lean)
- [`packages/sm86-workqueue-verifier/lean/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/lake-manifest.json)
- [`packages/sm86-workqueue-verifier/lean/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/lakefile.toml)
- [`packages/sm86-workqueue-verifier/lean/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/lean/lean-toolchain)
- [`packages/sm86-workqueue-verifier/sm_86_sass_audit.py`](https://github.com/Foundation-0/continuum/blob/e3486ec1455e4f202a0cbda199dd8d47241e261a/packages/sm86-workqueue-verifier/sm_86_sass_audit.py)

---

<a id="cross-arch-gauge-intertwiner"></a>
## Exact gauge and rotary intertwiners

- **Slug:** `cross-arch-gauge-intertwiner`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-16T00:06:18Z`
- **Author date (UTC):** `2026-12-16T00:06:18Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-16T00:06:18Z`
- **Originating commit:** [`fc90dfcade494c94a0f0e2301bb11f20d4207d47`](https://github.com/Foundation-0/continuum/commit/fc90dfcade494c94a0f0e2301bb11f20d4207d47)
- **Preservation tag:** [`preserve/ground0/cross-arch-gauge-intertwiner`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/cross-arch-gauge-intertwiner) (not yet created)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4`

**Discovery.** Positive diagonal rescaling cancels across a ReLU layer when the next matrix applies the inverse scale. Rational planar rotations preserve dot products. The proof also identifies the gain that restores a normalized residual branch.

**Verification.** All 136 public theorems have empty axiom sets (`[]`). Lean 4.36.0 imports only Init. Fresh kernel replay covers the proof module and VerifyAxioms. [Hosted package](../packages/cross-arch-gauge-intertwiner-lean/README.md).

**Law-4 novelty and scope.** The identities use exact arithmetic. The soft-cap bounds concern rational functions before rounding. Tier N1 records the formal result without a priority claim.

**Key files at the originating commit.**

- [`LICENSE`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/LICENSE)
- [`studies/cross-arch-gauge-intertwiner/README.md`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/README.md)
- [`studies/cross-arch-gauge-intertwiner/lean/CrossArchGaugeIntertwiner.lean`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/lean/CrossArchGaugeIntertwiner.lean)
- [`studies/cross-arch-gauge-intertwiner/lean/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/lean/VerifyAxioms.lean)
- [`studies/cross-arch-gauge-intertwiner/lean/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/lean/lake-manifest.json)
- [`studies/cross-arch-gauge-intertwiner/lean/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/lean/lakefile.toml)
- [`studies/cross-arch-gauge-intertwiner/lean/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/fc90dfcade494c94a0f0e2301bb11f20d4207d47/studies/cross-arch-gauge-intertwiner/lean/lean-toolchain)

---

Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
