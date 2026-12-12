<!-- SPDX-License-Identifier: Apache-2.0 -->
# Classical Rational Operators: Zolotarev Whitening, Gauss Addition Logarithms, and Collapsed Continued Fractions

Historical operator constructions from rational approximation and logarithmic tables survive modern CPU comparison only where their algebraic structure removes a real bottleneck—an ill-conditioned matrix spectrum, a floating-point underflow wall, or a division chain—and fail honestly everywhere else.

**Originating Public Study (under open review):** `Foundation-0/hist0ria#6` at commit `1baa646c6a93734420ef6eb13a73a97872a53742` (`benchmarks_wave3/RESULTS.md`, `matrix.md`, `lns.md`, `activations.md`). Cross-linked against provisional real-Hessian measurements in [`Moissanite-Labs/siliquant#154`](https://github.com/Moissanite-Labs/siliquant/pull/154) (also under open review).

**Verification & Provenance Scope:** `verify_classical_oracles.py` locally establishes only the exact rational algebraic identities (the $d = 2$ Zolotarev alternant, Gauss 1812 five-place table enclosures, and Lambert/Padé continuant identities). All CPU timing, ULP, and real-Hessian measurements below are **provisional upstream empirical summaries from `hist0ria#6` and `siliquant#154` (under open review) and are not re-established by this dossier's verifier**.

## 1. 1877 Zolotarev Rational Sign and Whitening Maps

E. I. Zolotarev (*Zapiski Imperatorskoi Akademii Nauk* **30**, 1877, no. 5, Problem IV, §26, pp. 45, 56, 58) constructed the optimal rational sign approximant on $[\ell, 1]$ via Jacobi elliptic functions (`tn = sn/cn`), yielding interlaced poles $p_j = c_{2j-1}$ and positive residues $w_j$ from the arithmetic-geometric mean (AGM) descent (modern matrix formulation: Nakatsukasa & Freund; Gawlik 2018; compared against cubic Newton–Schulz, Polar Express arXiv:2505.16932, and LAPACK `SVD`/`eigh`).

- **Exact rational control ($d=2, \ell=1/4$):** The centered map $F(x) = \frac{10}{9}\frac{x}{x^2 + 1/4}$ attains exact equioscillating extrema $(8/9, 10/9, 8/9)$ at $(1/4, 1/2, 1)$; shifting the pole to $5/4$ breaks endpoint equality.
- **Synthetic whitening WIN (`32/72` cells beat NS, `eigh`, and Polar Express by $\ge 5\%$):** At $n=128$, $\kappa=10^4$, $\varepsilon=10^{-3}$, one `Z10` step takes `1.116 ms` versus `3.518 ms` for Newton–Schulz (`3.15x`), `1.687 ms` for `eigh` (`1.51x`), and `1.599 ms` for Polar Express (`1.43x`). Across $n \in \{64, 128, 256\}$ and $\kappa \in \{10^1,\dots,10^6\}$, Zolotarev wins `32/72` whitening cells and only `5/72` polar-factor cells.
- **Cross-study real-Hessian OBSTRUCTION:** Evaluated on `9,480` real `SmolLM2-135M` calibration Hessian tiles ($\kappa \in [1.06, 26729.29]$) in [`siliquant-pcwsc-braid-joint-kv`](../siliquant-pcwsc-braid-joint-kv/README.md), two `Z10` steps clear accuracy (`worst rel-F <= 1.35e-12`), yet hit a CPU speed **OBSTRUCTION** against LAPACK `dsyevd` at every tested width (`32..256`) and against single-shot reverse Cholesky (`sq_factor_n`).

## 2. 1812 Gauss Addition Logarithms (LNS32)

C. F. Gauss (*Monatliche Correspondenz* **26**, November 1812, pp. 498–528, citing Leonelli) tabulated $A=\log m$, $B=\log(1+1/m)$, $C=A+B=\log(1+m)$ to five decimal places; binary log-number-system reduction uses $\Phi(d) = \log_2(1 + 2^{-d})$ with chord error bounded by $(32/N)^2 \ln(2)/32$ because $0 \le \Phi'' \le \ln(2)/4$.

- **Exact primary-source verification:** Rational `atanh` Taylor enclosures (`odd k <= 31`, exact geometric tail $2z^{33}/(33(1-z^2))$) with $\ln 10 = 3\ln 2 + \ln(5/4)$ certify Gauss's printed five-place entries at $A \in \{0, 3, 4, 5\}$ (`0.30103`, `0.00043`, `0.00004`, `0.00000`) and $C=A+B$, while rejecting a 1-ULP perturbation.
- **Viterbi WIN (zero LUT, zero underflow):** On `64` two-state `128`-step chains whose path weights fall below $e^{-691.2} < 10^{-300}$, all `64/64` unscaled FP32 chains underflow to zero, whereas `LNS32` runs at `0.544 ns/edge` vs. `0.697 ns/edge` for log-domain FP32 (`max 4.62e-6` nats error, zero table lookups).
- **Softmax, GEMV, and Forward OBSTRUCTIONS:** On 16 KiB `LNS32`, `2,048`-way softmax reaches `2.11e-14` nats max KL but takes `9.822` vs. `3.728 ns/element` FP32; signed GEMV takes `6.673` vs. `0.732 ns/term` FP32 FMA; Forward takes `2.213 ns/edge` (beating log-FP32 `10.015`, but losing to rescaled linear FP32 `0.768`).

## 3. Continued Fractions vs. Collapsed Padé Activations

Exact bottom-up rational polynomial continuants $(P, Q) \leftarrow (bP + cQ, P)$ collapse J. H. Lambert's 1761/1768 `tanh` continued fraction, C. F. Gauss's 1812 hypergeometric `erf` fraction (paired with Laplace's tail), and T. N. Thiele's 1909 reciprocal-difference `GELU` interpolant into single-division rational ratios before coefficient rounding (e.g., three Lambert denominators yield $x(15+x^2)/(15+6x^2)$). Measured over $[-8, 8]$ against 128-bit MPFR (`ns/element`, nested / Padé / Horner / Estrin / libm; all meeting $10^{-6}$ FP32 and $10^{-12}$ FP64 absolute error gates):

- **`tanh` WIN (collapsed Padé):** FP32 `2.243 / 0.595 / 5.004 / 4.470 / 6.942`; FP64 `10.245 / 1.762 / 8.025 / 6.675 / 13.502`. Tail verdicts agree.
- **`erf` OBSTRUCTION:** FP32 `16.996 / 11.107 / 5.904 / 5.668 / 7.545`; FP64 `57.572 / 18.995 / 8.300 / 6.683 / 28.523`. Division-free Estrin piecewise minimax polynomials win.
- **`GELU` OBSTRUCTION:** FP32 `14.647 / 7.484 / 5.744 / 5.332 / 14.120`; FP64 `39.462 / 16.691 / 10.886 / 7.857 / 70.502`. Estrin wins on throughput, though its absolute-error gate hides large relative/ULP error in the tiny negative tail (`2,581` ULP FP32, `47,283,542` ULP FP64 vs. `18` / `59` ULP for collapsed Thiele Padé).

## Verification

Standard-library Python only, zero floating-point arithmetic:

```bash
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  PYTHONDONTWRITEBYTECODE=1 python3 $flags theorems/zolotarev-lns-pade-classical-operators/verify_classical_oracles.py
done
```
