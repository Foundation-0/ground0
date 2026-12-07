<!-- SPDX-License-Identifier: Apache-2.0 -->
# Pure-`Init` Lean `4.36.0` Theorem Packages

Nineteen standalone Lean `4.36.0` packages (`25` proof modules, `4,273` public theorems plus `30` `private` internal helper theorems in `BF16BitPack`, `packages = []`, zero Mathlib, zero `Classical.choice`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) verified inside `Foundation-0/ground0` with isolated `lake build`, live `VerifyAxioms.lean` manifests, and `leanchecker --fresh` kernel replay (`44/44` compiled modules passing with exit status `0`).

Across all `4,273` public theorems, `3,489` depend on no axioms at all (`[]`), `212` depend only on `[propext]`, `5` depend only on `[Quot.sound]`, and `567` depend on `[propext, Quot.sound]`, with `0` disallowed axioms. Every package directory carries its own `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `VerifyAxioms.lean`, `axioms_manifest.txt`, `LICENSE`, and `README.md` stating exact scope boundaries and linking upstream pull requests where the same package also lives in a sibling public repository.

## Package Inventory

| Package | Modules | Public Theorems | Axioms (`<= [propext, Quot.sound]`) | Focus & Scope | Upstream Cross-Link |
|---|---|---:|---|---|---|
| [`sum-or-gap-148-q149-lean`](sum-or-gap-148-q149-lean/README.md) | `SumOrGap154Tighten` | `306` | `306 []` | `N1` `|P| + |Q| = 148 < 154 < 157` 24-rectangle partition of $B \otimes B$, $\mathrm{rank}_{\mathrm{SUM}}(B) = 5$, and `SumCircuit` separation at $q = 149$ ($N = 22{,}351$) | [`Foundation-0/math0#80`](https://github.com/Foundation-0/math0/pull/80) |
| [`sum-or-gap-ulas18-lean`](sum-or-gap-ulas18-lean/README.md) | `SumOrGap`, `UlasStern18` | `331` | `27 []`, `118 [propext]`, `186 [propext, Quot.sound]` | `|P| + |Q| = 154 < 157` fourfold $q = 157$ separation (`204`) and unconditional `k = 18` Stern sequence monotonicity refutation for $n \ge 4$ (`127`) | [`Foundation-0/math0#79`](https://github.com/Foundation-0/math0/pull/79) |
| [`alkashi-iterative-cert-lean`](alkashi-iterative-cert-lean/README.md) | `AlKashiIterativeCert` | `295` | `295 []` | al-Kāshī cubic contraction (`D = 45`, $R = 60$, $D = 3/4$), $60\times$ conjugacy catch, rational $\sin(3^\circ)$ enclosure, and depth-$L$ telescopic bounds | [`Foundation-0/bayt-al-hikma#28`](https://github.com/Foundation-0/bayt-al-hikma/pull/28) |
| [`incentre-cwc-bridge-lean`](incentre-cwc-bridge-lean/README.md) | `IncentreCWCBridge` | `243` | `243 []` | Ordered $\mathbb{Z}[\sqrt{2}]$ shell clearance, sharp $A(23, 8, 5) = 23$, and cyclic `{0, 1, 3, 8, 14} mod 23` closure $|C_0| \le 59 \implies |C| \le 82 \le 88$ | [`Foundation-0/incentre-lattices#115`](https://github.com/Foundation-0/incentre-lattices/pull/115) |
| [`open-math-probformer-holonomy-lean`](open-math-probformer-holonomy-lean/README.md) | `OpenMathLifts`, `ProbFormerShift`, `WeightSpaceHolonomy` | `703` | `703 []` | Noncommutative/Hirzebruch/circulant/tournament lifts (`277`), centred attention shift invariance (`259`), and depth-$L$ weight-space holonomy (`167`) | [`Foundation-0/math0#79`](https://github.com/Foundation-0/math0/pull/79), [`Moissanite-Labs/silitrain#3`](https://github.com/Moissanite-Labs/silitrain/pull/3) |
| [`ws-compiler-cert-lean`](ws-compiler-cert-lean/README.md) | `WSCompilerCert` | `119` | `119 []` | Reflective ring normaliser, dyadic 2b/4b packing, universal `toggleFn` parity, PTQ drift, and unconditional `CSR.WellFormed` iterated splices | — |
| [`cwc-siliquant-cert-lean`](cwc-siliquant-cert-lean/README.md) | `CWCSiliQuantCert` | `162` | `162 []` | Even-parity `32`-sign lift ($2{,}432$ directions, $\min d_E^2 = 8$), optimal `Int^6` decoder, Parseval ceiling, and conditional clique-cover bounds | — |
| [`f4-octonion-cert-lean`](f4-octonion-cert-lean/README.md) | `F4OctonionCert` | `168` | `168 []` | Octonion alternativity, Jacobi defect, $J_3(\mathbb{O})$ vs. $J_4(\mathbb{O})$ Jordanator split, and $W(F_4)$ / $W(B_4)$ / $J_3(\mathbb{O})_0$ invariants | [`Foundation-0/math0#79`](https://github.com/Foundation-0/math0/pull/79) |
| [`ssm-lambda0-cert-lean`](ssm-lambda0-cert-lean/README.md) | `SSMLambda0Cert` | `101` | `101 []` | Reset state-space affine monoid ($\lambda = 0$), exponential leakage separation, permutation invariance, and two-hop summary bridge restoration | — |
| [`bf16-bitpack-feistel-lean`](bf16-bitpack-feistel-lean/README.md) | `BF16BitPack` | `47` *(+30 priv)* | `8 []`, `7 [propext]`, `32 [propext, Quot.sound]` | `BitVec 32` Feistel bijectivity, SWAR `[0, 109]` tightness, BF16/FP16 rounding bounds, and Sloane `Had.16.3` Trellis orthogonality | [`Moissanite-Labs/siliquant#141`](https://github.com/Moissanite-Labs/siliquant/pull/141) |
| [`chantless-feistel-cert-lean`](chantless-feistel-cert-lean/README.md) | `ChantlessFeistelCert` | `142` | `42 []`, `35 [propext]`, `2 [Quot.sound]`, `63 [propext, Quot.sound]` | MoE prune-vs-Feistel crossover ($\rho^*$), switch erasure, dead-tail converse, bit-budget packing, and switched `Had.16.3` / `BitVec 32` bijections | [`Moissanite-Labs/siliquant#141`](https://github.com/Moissanite-Labs/siliquant/pull/141) |
| [`orth-gate-white-cert-lean`](orth-gate-white-cert-lean/README.md) | `OrthGateWhiteCert` | `148` | `12 []`, `21 [propext]`, `2 [Quot.sound]`, `113 [propext, Quot.sound]` | Gate-braid commutation obstruction, repaired bracketing, `< 0.05%` element mask budget, and `W_white` participation-ratio recovery | [`Moissanite-Labs/silitrain#3`](https://github.com/Moissanite-Labs/silitrain/pull/3) |
| [`mla-spec-obstruction-cert-lean`](mla-spec-obstruction-cert-lean/README.md) | `MLASpecObstructionCert` | `190` | `175 []`, `5 [propext]`, `10 [propext, Quot.sound]` | Speculative decoding unbiasedness, clamped `tok-0` sampling, EOS trimming, MLA prefix rollback, and recurrent SSM collision impossibility | — |
| [`pr-collapse-whitening-cert-lean`](pr-collapse-whitening-cert-lean/README.md) | `PRCollapseWhiteningCert` | `264` | `122 []`, `11 [propext]`, `131 [propext, Quot.sound]` | Participation-ratio bounds, $k$-spike collapse, 8D `W_white` cosine-margin restoration, and indefinite Krein-space SPD whitening impossibility | [`Moissanite-Labs/silitrain#3`](https://github.com/Moissanite-Labs/silitrain/pull/3) |
| [`dag-guard-cert-lean`](dag-guard-cert-lean/README.md) | `DAGGuardCert` | `118` | `118 []` | Sequential frame commutation, prefix-glob overlap, clean-room `PlanNode` validator failure, DAG acyclicity, CAS epoch guards, and $O(n\log n)$ scaling | — |
| [`swa-yarn-qknorm-cert-lean`](swa-yarn-qknorm-cert-lean/README.md) | `SWAYaRNQKNormCert` | `180` | `132 []`, `15 [propext]`, `1 [Quot.sound]`, `32 [propext, Quot.sound]` | QK-RMSNorm logit ceilings, midrise quantizer blowup, exact hybrid SWA/YaRN bit-budget $L = 3W$ crossover, and asymmetric dominance | — |
| [`ground0-para-polytr-lean`](ground0-para-polytr-lean/README.md) | `Ground0ParaOptic`, `Ground0PolyTr`, `Ground0PCWSCFunctor` | `335` | `335 []` | Parameterized optics/lenses `Para(Optic)`, Nash laxator (`S_M ⊠`), `PolyTr` coproducts/finite-product obstruction/all-depth monoidal closure (`UTree k`), traced `OrgTr` coalitions, and sequential compiler functor with constructive `N_cal < K` vs. full-rank obstruction duality | — |
| [`pc-wsc-seq-lean`](pc-wsc-seq-lean/README.md) | `PCWSCSeqDepthCert`, `SmolLM2SeqDepthCert` | `266` | `266 []` | Multi-layer sequential proof-carrying weight-space compilation telescopic depth-$L$ bounds (`237`) and deterministically emitted depth-24 `SmolLM2-360M` calibration-only certificates including negative-control rejections and `OVERFIT_OBSTRUCTION` witnesses (`29`) | — |
| [`braid-sw-plato-lean`](braid-sw-plato-lean/README.md) | `SafetyWireConeCert` | `155` | `155 []` | Universal sparse-mask (`|S| < d`) safety-wire cone-bypass obstruction with $m = 8$ orthogonal bypass witness, Dual-Gram Lagrange spectral cone certificates, benign-only blind-spot obstruction, and Sloane `Had.16.3` orthogonality & 1-sparse spike dispersion | — |

## Verification

```bash
# Static Pure-Init audit and 3-mode isolated parity (zero .lake/ created):
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags scripts/verify_lean_packages.py
done

# Full isolated lake build + VerifyAxioms + leanchecker --fresh across all 19 packages:
PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_lean_packages.py --build --jobs 2
```
