<!-- SPDX-License-Identifier: Apache-2.0 -->
# Robust Cut-Rank Bounds and Modular-Wrap Quantization Thresholds

Modular wrapping folds rare large coordinates into a coarse even lattice $G \in 2^q\mathbb{Z}$ so the remaining fine codes $Z \in 2^{-b}\mathbb{Z}$ occupy a narrower radius. Evaluating that decomposition against exact arithmetic tensor geometry clarifies both what a cut-rank inequality certifies and why no scalar moment threshold governs when folding beats round-to-nearest.

**Mathematical Reference:** OpenAI, *Arithmetic tensor geometry* (December 11, 2026), Theorem 2.1 (`thm:robust-cut-rank`), and *Adelic comparison for tensors and Hodge filtrations* (December 11, 2026), Proposition A.12 (`prop:Abridge`).

**Verification Scope:** This dossier ships and locally verifies only the standard-library exact-$\mathbb{Q}$ Python checks in `verify_robust_cut_rank.py` (`audit.py` cut-rank certification on the $I_{12}$ family and negative controls, `sweep.py` exact $\kappa^*$ thresholds and iso-moment regrouping counterexamples, and `oracle.py` Python-only codec/matvec consistency comparing `oracle.matvec` against the exact dot product of `oracle.decode`). No C implementation, native-vs-Python parity test, or full-model benchmark receipt ships here; the `SmolLM2-135M` readout in the final section is a **provisional unpinned empirical summary not verified by this dossier**.

## Theorem Statement and Exact Arithmetic Oracle (Verified Locally)

For a product of shared indices $Y = Z + G + E$ with $Z \in 2^{-b}\mathbb{Z}$ entrywise, $G \in 2^q\mathbb{Z}$ entrywise, $\|E\|_F \le \epsilon \|Y\|_F$, integers $b \ge 0$, $q \ge 1$, and $0 \le \epsilon < 1$, the flattening ranks $r = \operatorname{rank}(Y)$ and $R = \operatorname{rank}(Z)$ satisfy

$$R \ge (1 - \epsilon^2)\,r\,\frac{q - \log_2\!\bigl(1 + \epsilon/\sqrt{1-\epsilon^2}\bigr)}{q + b}.$$

The standard-library verifier [`audit.py`](audit.py) computes exact lattice membership, exact squared relative Frobenius error $\epsilon^2 \in \mathbb{Q}$, exact fraction-free Bareiss rank, and outward-rounded rational interval enclosures of $\log_2(1 + \sqrt{t})$ until both endpoints imply the same integer ceiling.

- **Constructive $I_{12}$ extremal family (`0` violations, `20/24` exact ceiling hits):** Tiling $Y = I_{12}$ with diagonal blocks of order $d \mid 12$ ($Z_{ij} = 2^{q(j-i)}$, $G=-Z$ strictly above diagonal, $E=-Z$ strictly below) across $q \in \{1,2,4,8\}$ yields `0` violations across all `24` configurations, `20/24` exact hits on the integer rank floor, and `18/18` exact hits for $q \ge 2$.
- **Shared-index hypothesis necessity:** The counterexample $Y = G = 2I$, $Z = E = 0$ ($q=1, b=0$) violates the formula whenever the shared-index product hypothesis is dropped; [`audit.py`](audit.py) explicitly rejects non-shared targets from certification.

## Exact Modular-Wrap $\kappa^*$ Thresholds and Non-Universality

Comparing 64-element group affine RTN against 3-slot modular wrap at equal wire budget $w + 0.5$ bpw on the exact dyadic grid $x_j = (2j-31)/64$ with $k$ trailing coordinates replaced by $t/64$ ($96 \le t \le 256$) yields exact rational Pearson population kurtosis thresholds $\kappa^*$ at the first strict wrap SSE win:

| Spikes / 64 | 2 bits (amplitude, $\kappa^*$) | 3 bits (amplitude, $\kappa^*$) | 4 bits (amplitude, $\kappa^*$) |
| --- | --- | --- | --- |
| 1 | `105/64`, `25316629439/13707252075` | `71/32`, `4273749976073/1777262281725` | `73/32`, `649401044255/258650445387` |
| 3 | `105/64`, `4316524513/2227588789` | `145/64`, `10584519073/3415712629` | `37/16`, `2919838228273/905588715589` |
| 4 | No win (`0/161`) | No win (`0/161`) | No win (`0/161`) |

- **Non-monotonicity:** At `3` spikes and `4` bits, wrap wins at `37/16`, loses again at `39/16`, and resumes winning at `157/64`.
- **No universal $\kappa^*$ or sparsity threshold (exact iso-moment counterexample):** Regrouping the same 128 rational values with four spikes at `4` ($\kappa = 158629373203/16423250959$, identical histogram and all population moments) as `2+2` versus `4+0` across two 64-element groups reverses the winner at every width (`2`, `3`, and `4` bits). At 2 bits, wrap vs. RTN SSE flips from `5371/1024 < 179539/9216` (`2+2`) to `27963/1024 > 26449/2304` (`4+0`).

## Provisional Unpinned Empirical Summary: `SmolLM2-135M` Readout (Not Verified Here)

The following offline CPU `HuggingFaceTB/SmolLM2-135M` numbers (`2,048` shifted targets, FP32 PPL `16.485325`, sealed KV at `2.3671875` / `3.3515625` bpe, all `210` projections at `2.5` / `3.5` / `4.5` bpw) are recorded as **provisional empirical context only**; this dossier does not ship a C kernel, benchmark runner, run receipt, or native-vs-Python parity evidence for them (only Python-to-Python exact codec/matvec consistency is checked in [`oracle.py`](oracle.py)):

- **2-bit sealed KV WIN (`2.3671875` bpe):** Centered Hadamard + wrap achieves `0.045818` nats KL and `17.113950` PPL (`86.279%` Top-1), cutting KL by `63.8%` vs. Centered KIVI (`0.126559` / `19.132992`) and `65.0%` vs. Centered Hadamard (`0.131073` / `18.744123`), with higher CPU pack/unpack cost.
- **3-bit sealed KV split (`3.3515625` bpe):** Centered Hadamard + wrap achieves the lowest KL (`0.009119` vs. `0.010828` Centered KIVI), but PPL rises by `+0.0273` (`16.646641` vs. `16.619345`). Plain wrap loses to centered controls at both rates.
- **Projection weights (`3.5` and `4.5` bpw WIN; `2.5` bpw OBSTRUCTION):** Activation-weighted wrap wins at `3.5` bpw (`1.226264` KL / `62.332` PPL vs. `1.689793` / `93.469` Hadamard) and `4.5` bpw (`0.189405` KL / `20.252` PPL vs. `0.317783` / `23.097` RTN). At `2.5` bpw every tested arm collapses (`KL >= 9.02`, `PPL >= 143,192`); wrap lowers relative Frobenius error (`0.296` vs. `0.449` Hadamard) while raising KL (`11.22` vs. `9.02`). Spending an exception slot on a rank-two correction loses to plain wrap at all three rates.
- **Witness scope boundary:** Across `567` sampled live 16-row tiles, `513` yield valid $I_{16}$ identity witnesses (`0` violations) and all `75/75` four-row $q=1$ integer contractions certify gaps of `2` or `3`. Because dense weights and centered activations are not shared-index products, `thm:robust-cut-rank` provides conditional identity-witness rank floors rather than a direct general-tensor bpw bound.

## Verification

Standard-library Python only, zero floating-point arithmetic:

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags theorems/robust-cut-rank-modular-wrap/verify_robust_cut_rank.py
done
```
