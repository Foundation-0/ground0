<!-- SPDX-License-Identifier: Apache-2.0 -->
# Hessian-Weighted GGUF Compilation (`PC-WSC-W`) and Joint Centered 2-Bit KV Braid

Weight quantization and KV-cache compression interact through mean drift, cross-head variance imbalance, and Hessian conditioning; coupling them cleanly requires exact wire-rate accounting and explicit falsification of components that fail on real model geometry.

**Originating Public Studies (under open review):**
- [`Moissanite-Labs/siliquant#153`](https://github.com/Moissanite-Labs/siliquant/pull/153) at commit [`1670cef91071e547660f021a45b0669437ee4e1f`](https://github.com/Moissanite-Labs/siliquant/commit/1670cef91071e547660f021a45b0669437ee4e1f) ([`docs/gguf.md`](https://github.com/Moissanite-Labs/siliquant/blob/1670cef91071e547660f021a45b0669437ee4e1f/docs/gguf.md)) — matched-byte `PC-WSC-W` vs. `llama.cpp + imatrix` across all `210` projections of `HuggingFaceTB/SmolLM2-135M`.
- [`Moissanite-Labs/siliquant#154`](https://github.com/Moissanite-Labs/siliquant/pull/154) at commit [`2484cce724e19e7a8afee2fd6d8144a936101041`](https://github.com/Moissanite-Labs/siliquant/commit/2484cce724e19e7a8afee2fd6d8144a936101041) ([`docs/core_braid.md`](https://github.com/Moissanite-Labs/siliquant/blob/2484cce724e19e7a8afee2fd6d8144a936101041/docs/core_braid.md)) — joint `PC-WSC-W` + centered 2-bit KV + `GT-Thorp-192` cross-head mixing + `Z10` symmetric whitening audit.

**Verification & Provenance Scope:** `verify_braid_oracles.py` locally establishes only the exact rational algebraic identities and wire-budget arithmetic in Section 1 (`Z2` alternant, $H_3$ involution and variance redistribution, `GT-Thorp-192` exact orthogonality and one-/two-sweep basis bounds, SPD whitening oracle with indefinite and zero-Gram negative controls, and byte-rate/ridge arithmetic). All `SmolLM2-135M` model scores, block-refinement counts, and Hessian timing numbers in Sections 2 and 3 are **provisional upstream summaries not re-established by this dossier's verifier**: `#153` still carries an open model-equivalence review blocker and `#154` depends on it.

## 1. Exact Algebraic and Rate Invariants (Verified Locally)

- **Regularized block Hessian & monotone causal feedback (`siliquant#153`):** Let $H = X^\top X / N \in \mathbb{R}^{K \times K}$ be the full-width positive semidefinite Gram matrix ($K$ input channels) and let $H_B \in \mathbb{R}^{B \times B}$ be a principal block being regularized ($B = 256$ for `Q4_K`, $B = 32$ for `Q4_0`). Under the explicit hypotheses **$a > 0$** and **$\operatorname{tr}(H) > 0$** (the trace of the full $K \times K$ Gram matrix, distinct from $\operatorname{tr}(H_B)$ of the principal block), the shifted principal block $H_{B,a} = H_B + a\frac{\operatorname{tr}(H)}{K}I_B$ is strictly positive definite with $\lambda_{\min}(H_{B,a}) \ge a\frac{\operatorname{tr}(H)}{K}$ and $\lambda_{\max}(H_{B,a}) \le \operatorname{tr}(H_B) + a\frac{\operatorname{tr}(H)}{K} \le \operatorname{tr}(H)\bigl(1 + \frac{a}{K}\bigr)$, yielding $\kappa(H_{B,a}) \le 1 + K/a$ (`30,721` for $K=1536, a=0.05$). If $X = 0$, then $\operatorname{tr}(H) = 0$ and $H_{B,a} = 0$, so neither the condition-number bound nor inverse Cholesky ($H_{B,a} = RR^\top$, $U = R^{-1}$) applies. (The provisional `#153` upstream report records `0` regressions and `102,805` strict improvements across `103,680` down-projection blocks under `binary64` $e^\top H_{B,a} e$ acceptance.)
- **Exact cross-head Householder reflection & `GT-Thorp-192` (`siliquant#154`):** On `3` KV heads (`3 × 64 = 192`), $H_3 = I_3 - \frac{2}{3}\mathbf{1}\mathbf{1}^\top$ satisfies $H_3^\top = H_3$, $H_3^2 = I_3$, $\det H_3 = -1$, exact rational off-diagonal coherence `2/3`, and uncorrelated head variance redistribution $(v_i + 4v_j + 4v_k)/9$. Composed with six-stage normalized signed-butterfly sweeps (`1/8` per sweep), `GT-Thorp-192` is an exact rational orthogonal and invertible operator on $\mathbb{Q}^{192}$ for both `1` and `2` sweeps; its max basis entry is **`1/12` (`0.08333...`) for one sweep (`sweeps = 1`)**, whereas after **two sweeps (`sweeps = 2`)** applying the exact transform to $e_0$ produces a largest absolute entry of **`7/24` (`0.29166...`)** (consistent with `#154`).
- **Exact sealed-prefix KV & GGUF byte budgets:** Each `64 × 64` KV head/plane record occupies `8 + 64 + 120 + 1008 + 12 = 1,212 B`; across `45` records per plane (`960 × 192 × 2` elements) this totals `109,080 B = 303/128 = 2.3671875 bpe` (including `540 B` K-plane metadata reserve), and `8641/2048 = 4.21923828125 bpe` including the `64`-row FP32 active window. `Q4_K` (`144 B / 256`) and `Q4_0` (`18 B / 32`) both cost exactly `9/2 = 4.50 bpw`; the full `SmolLM2-135M` mixed GGUF is `91,726,208 B` (`5.455225 bpw` over `134,515,008` parameters).

## 2. Provisional Upstream Summary: Matched-Byte `PC-WSC-W` vs. `llama.cpp + imatrix` (`siliquant#153`, Pending Review)

Reported in `#153` (provisional, pending resolution of `#153`'s open model-equivalence blocker; not re-run by `verify_braid_oracles.py`; stock `llama.cpp b13171`, `512` *Frankenstein* calibration tokens, `4,080` scored *Alice* predictions, KL in nats vs. F16):

| Scope | Export | Bytes | PPL | KL (nats) | Top-1 % |
| --- | --- | ---: | ---: | ---: | ---: |
| All 210 projections | Mixed RTN | 91,726,208 | 15.370147 | 0.241378 | 70.270 |
| All 210 projections | Weighted grid only | 91,726,208 | 13.586978 | 0.109118 | 81.176 |
| All 210 projections | `PC-WSC-W` (`0` passes) | 91,726,208 | 13.189927 | 0.097478 | 82.181 |
| All 210 projections | `PC-WSC-W` (`1` pass, text) | 91,726,208 | 13.209830 | 0.093099 | 81.691 |
| All 210 projections | Stock mixed `+ imatrix` | 91,726,400 | 13.557780 | 0.117733 | 80.098 |
| All 210 projections | Stock `Q4_0 + imatrix` | 91,892,288 | 13.720861 | 0.134411 | 79.191 |
| All 210 projections | Stock `Q4_K_S + imatrix` (`+10.3 MB`) | 102,039,104 | 12.725016 | 0.043779 | 86.985 |

- **Matched-byte WIN (210 projections):** Both `0`-pass and `1`-pass text `PC-WSC-W` beat stock matched `+ imatrix` (`-0.347950` PPL and `-0.024634` nats KL [`-20.9%`] at `1` pass; `192 B` smaller) and beat stock `Q4_0 + imatrix`.
- **Honest boundaries:** On the 30 down-projection subset alone, `0` passes beats matched `imatrix` (`12.337035` vs. `12.345360` PPL; `0.016965` vs. `0.018522` KL), whereas `1` pass lowers KL (`0.017148`) while raising PPL by `+0.043497` (`12.388857`). Stock `Q4_K_S + imatrix` outperforms the mixed export at `+10,312,896` extra bytes.

## 3. Provisional Upstream Summary: Joint Weights + Centered 2-Bit KV Braid and Honest Obstructions (`siliquant#154`, Pending Review)

Reported in `#154` (provisional, dependent on `#153` and not re-established by `verify_braid_oracles.py`; full factorial CPU replay on `SmolLM2-135M`, `2 × 1,024` *Alice* predictions, FP32 PPL `13.059006`, sealed KV `2.3671875 bpe`, weights `5.455225 bpw` matched GGUF or `3.953509 bpw` Compact):

- **Joint WIN (matched bytes):** `PC1/own Balanced 1` achieves `16.831006` PPL and `0.217787` KL vs. `21.421388` PPL and `0.461425` KL for `RTN + Stock KIVI` (`-21.43%` PPL, `-52.80%` KL, interaction ratio $\eta = 1.0121 \le 1.05$). All `28` centered PC variants beat the matched control on both metrics. Key-mean drift across 90 heads averaged `3.5446%` (max `8.4623%`) for `PC0` and `2.7433%` (max `5.4328%`) for `PC1`; recalibrating `PC1 Balanced 1` improved PPL by `-0.207815` and KL by `-0.004719`.
- **Cross-head `GT-Thorp` WIN with `PC1` weights, OBSTRUCTION with `FP32` weights:** With one-pass `PC1` weights, `Balanced 1` beats both Centered Hadamard and Centered KIVI using either FP32 or recalibrated means. With `FP32` weights, `Thorp 1` reduces KL (`0.107411` vs. `0.121262` Hadamard) but raises PPL (`14.922518` vs. `14.851514`); no `FP32`-weight Thorp variant beats Hadamard on both metrics.
- **`Z10` symmetric whitening speed OBSTRUCTION on real Hessians:** Across `9,480` real `SmolLM2-135M` Hessian tiles (`n ∈ {32, 64, 128, 192, 256}`, $\kappa \in [1.06, 26729.29]$), two `Z10` steps pass accuracy on every tile (`worst rel-F = 1.35e-12`), yet LAPACK `dsyevd` (`eigh`) is faster at every gate width (`eigh/Z10 = 0.5774` at `n=128`, `0.4824` at `n=192`, `0.4392` at `n=256`). Replacing triangular reverse Cholesky (`sq_factor_n`) is also an **OBSTRUCTION** (`Z10` is `5.54×` slower at `n=32` and `2.32×` slower at `n=256`, and symmetric roots lose causal triangular feedback).
- **Compact (`3.953509` bpw, `66,475,782 B`) quality OBSTRUCTION:** Even with FP32 KV, the sub-4-bit Compact checkpoint degrades to `33.738585` PPL / `0.910369` KL, and `Compact + Stock KIVI` is the lone destructive interaction in the factorial (`η = 1.2706 > 1.25`).

## Verification

Standard-library Python only, zero floating-point arithmetic:

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags theorems/siliquant-pcwsc-braid-joint-kv/verify_braid_oracles.py
done
```
