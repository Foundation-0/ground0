# Delsarte–Gegenbauer Kissing Atlas (`d = 17..23`) and Popper-to-Lean Escalation

An empirical survivor is not a theorem, and a floating-point linear-programming bound is not a proof; both sit in an intermediate state where structure and sampling coincidence look identical until an exact algebraic oracle separates them. This study resolves two halves of that boundary inside Pure-`Init` Lean `4.36.0` (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `Quot.sound`, zero `native_decide`, zero custom axioms), pairing `81` kernel-checked theorems with independent zero-float Python replay and `21` non-vacuous mutation checks.

## Part A: Machine-Checked Delsarte–Gegenbauer Kissing Bounds (`d = 17..23`)

Together with the `d = 3..16, 24` certificates in this repository, `lean/KissingD17To23.lean` (`25` public theorems) closes all `22` dimensions `d = 3..24` of the Delsarte–Gegenbauer kissing-number linear-programming atlas without floating-point arithmetic. Every dimension carries an exact rational polynomial `f_d(t) = ∑ c_k G_k^(d)(t)` cleared into `ℤ[t]` with `c_0 = 1`, `c_k ≥ 0`, exact remainder `R(t) = 0`, and a factored sum-of-squares representation proving `f_d(p/q) ≤ 0` for all rational `p/q ∈ [-1, 1/2]` and `M ≤ ub_d` for any spherical code satisfying the Schoenberg PSD sum inequality.

| Dimension `d` | Degree | Exact Delsarte Bound `ub_d` | Certificate Remainder `R` | Kernel Theorems (`KissingD17To23`) |
|---:|---:|---:|---:|---|
| 17 | 13 | 12218 | 0 | `delsarte_cert_valid_d17`, `delsarte_nonpos_on_interval_d17`, `delsarte_kissing_bound_d17` |
| 18 | 13 | 17877 | 0 | `delsarte_cert_valid_d18`, `delsarte_nonpos_on_interval_d18`, `delsarte_kissing_bound_d18` |
| 19 | 13 | 25900 | 0 | `delsarte_cert_valid_d19`, `delsarte_nonpos_on_interval_d19`, `delsarte_kissing_bound_d19` |
| 20 | 13 | 37974 | 0 | `delsarte_cert_valid_d20`, `delsarte_nonpos_on_interval_d20`, `delsarte_kissing_bound_d20` |
| 21 | 13 | 56851 | 0 | `delsarte_cert_valid_d21`, `delsarte_nonpos_on_interval_d21`, `delsarte_kissing_bound_d21` |
| 22 | 14 | 86537 | 0 | `delsarte_cert_valid_d22`, `delsarte_nonpos_on_interval_d22`, `delsarte_kissing_bound_d22` |
| 23 | 14 | 128095 | 0 | `delsarte_cert_valid_d23`, `delsarte_nonpos_on_interval_d23`, `delsarte_kissing_bound_d23` |

In `d = 23`, the degree-14 exact certificate machine-checks the classical Odlyzko–Sloane sharpening from `128096` down to `128095` directly inside Lean's kernel (`f_23(1) = 128095.947555...`, verified in exact integer arithmetic).

## Part B: Popper Machine Escalation (`PopperSurvivors.lean`)

The Popper Machine falsifier in [Foundation-0/f0](https://github.com/Foundation-0/f0) (`studies/popper-machine/results/survivors_queue.json`) retained `382` Pareto-sharp conjectures across four mathematical families after `6,000` finite-box probes per domain. Escalating those survivors to universal Pure-`Init` proof splits them cleanly into two classes: universal structural laws that hold for arbitrary integer, natural, or binary parameters, and finite-box artefacts that survive `6,000` probes yet collapse on either an adversarial inside-box corner or a larger scale.

### Universal Structural Theorems (`46` Universal Theorems in `PopperSurvivors.lean`)

- **Spectral, Schur-Complement, M-Matrix, and Kuramoto 3-Cycle Inequalities (Family A):** Complete `2×2` and `3×3` symmetric positive-definite hierarchies (`tr^2 ≥ 4 det`, `tr^2 ≥ 3 e_2`, Hadamard `det ≤ abc`, `tr^3 ≥ 27 det`, Sylvester–Jacobi identity, adjugate pullback `e_2^2 ≥ 3 tr·det`, `tr·e_2 ≥ 9 det`, `e_2^3 ≥ 27 det^2`, strict Gershgorin `2 gersh_max < 3 tr`), exact `8`-term nonnegative Ostrowski decomposition for strictly diagonally dominant `3×3` M-matrices (`schur_1 ≥ r`, `det ≥ r^3`, `A^{-1} ≥ 0`), and `3`-cycle Kuramoto Laplacian / Kron-reduction bounds (`2 kron_num ≤ 3 kron_den·w_max`, `w_min + 2 w_max > 0`).
- **General-`n` Q4 Quantization, Mean-Centered Crest, and Exact `H_4` Parseval Bounds (Family B):** General-`n` integer Cauchy–Schwarz (`l_1^2 ≤ n·l_2^2`, `(l_2^2)^2 ≤ n·l_4`), sharp mean-centered crest bound `crest^2 ≤ n - 1`, exact `H_4` Parseval and sharp `crest_x^2 + crest_y^2 ≤ 6`, plus two universal general-`n` Q4 quantization master theorems under exact half-up integer rounding (`mag = (14|v| + L) // (2L)`):
  - For every nonzero `x ∈ ℤ^n`: `196 · q4_rel_mse(x) ≤ ((n - 1)/n) · crest(x)^2` and `q4_rel_mse(x) ≤ (n - 1)/(195 + n)`.
  - Whenever a coordinate vanishes (automatic for `y = H_n(x)` of every mean-centered vector `x`, because `y_0 = ∑ x_i = 0`): `196 · q4_rel_mse(y) ≤ ((n - 2)/n) · crest(y)^2` and `q4_rel_mse(y) ≤ (n - 2)/(194 + n)`. At `n = 16`, those ceilings are exactly `7/8` and `1/15`.
- **Number Theory and Sidon Sets (Family C):** Erdős–Straus necessary lower bound `4x > n` together with a constructive `3`-unit-fraction existence theorem for all `n ≥ 2` with `n ≢ 1 (mod 4)`, multiplicative prime-power theorems `φ(n)σ(n) < n^2` and `φ(n) + σ(n) ≥ 2n` for arbitrary nonempty prime factorisations, and universal Erdős–Turán Sidon bounds (`k(k - 1) ≤ 2·span`, `k^2 ≤ 4·span`, `2·sumset ≤ 3(span + 1)`).
- **Binary Linear and Quantum CSS Codes (Family D):** Exact general-`n` Plotkin column-parity identity `2·sum_wt = nz_cols · 2^k` over `F_2^n`, repaired linear-code Singleton corollaries (`2(k + d) ≤ 3n` and `2kd ≤ n^2` for all `n ≥ 2`), CSS Singleton / non-degeneracy / product corollaries (`k + 2 min(d_X, d_Z) ≤ n + 2`, `4 d_X d_Z ≤ n^2`), and the rank-`1` kernels of the **Binary CSS Strict Singleton Obstruction**: over `F_2`, requiring every pair `e_i + e_j` to be orthogonal to a nonzero parity-check vector forces the all-ones vector `11…1` (`css_all_pairs_orth_implies_const_bits`), and at `r_X = r_Z = k = 1` forces `n = 3` where `111 · 111 ≡ 1 ≠ 0 (mod 2)` (`css_strict_singleton_k1_obstruction`).

### Honest Escalation Refutations (`23` Distinct Empirical Survivors Refuted)

Ten refutation theorems are checked directly inside Lean's kernel in `PopperSurvivors.lean`, and all `13` refutation clusters (`23` distinct Popper survivor IDs: `11` inside-original-box adversarial corners and `12` late-scale escapes) are replayed in exact integer and rational arithmetic by `python/verify_all.py`:

| Cluster | Refuted Popper IDs | Escape Class | Exact Witness & Repair |
|---|---|---|---|
| `ref_fwht_spike_q4` | `sym_2150`, `sym_0888`, `external_llm_a_033` | Inside original box (`n = 16`) | `x = [14, -7, 6, -7, …, 6, -7]` (`∑ x_i = 0`) gives `y = [0, 112, 8, …, 8]` with `q4_rel_mse(y) = 1/15 > 1/16 > 1/25` and `196·q4_rel_mse(y)/crest_y^2 = 7/8 > 3/4`. Repaired sharply by `q4_zero_dc_sharp_master`. |
| `ref_fwht_selfdual_crest` | `sym_0819`, `sym_0827`, `sym_1611` | Inside original box (`n = 16`) | Flat mean-centered ternary eigenstate drops `crest_x^2·crest_y^2` and `kurt_x·kurt_y` to `16/9 < 2`, and `crest_x^2 + crest_y^2` to `8/3 < 3`. |
| `ref_nat_primorial_phi` | `sym_0971` | Late scale (`N > 10^5`) | Primorial `23# = 223092870` has `6 φ(n) = 218972160 < n` (Mertens `liminf φ(n)/n = 0`). |
| `ref_nat_abundant_sigma_4_2` | `sym_2369` | Late scale (`N > 10^5`) | `720720` has `5 σ(n) = 16248960 > 15135120 = 21n` (Gronwall unboundedness). |
| `ref_nat_superabundant_sigma_5` | `sym_0951`, `sym_0940` | Late scale (`N > 10^5`) | `4658179125600` has `σ(n) = 27214258176000 > 5n`, breaking both `σ ≤ 5n` and `φ + σ ≤ 5n`. |
| `ref_nat_erdos_straus_526681` | `sym_2328`, `sym_1053` | Late scale (`N > 10^5`) | Prime `p = 526681 ≡ 1 (mod 840)` has no `3`-unit-fraction decomposition for `x ∈ [131671..131681]` (verified by exhaustive divisor enumeration of `(px)^2`); minimal `x = 131682` gives `4x - p = 47 > 40 > 31`. |
| `ref_coprime_tau_1260` | `sym_1130` | Inside original box (`N ≤ 10^5`) | `(1, 1259, 1260)` gives `τ(1260) = 36 > 16·1·2 = 32`. |
| `ref_coprime_sigma_55440` | `sym_1120` | Inside original box (`N ≤ 10^5`) | `(1, 55439, 55440)` gives `σ(55440) = 232128 > 4(1 + 55440) = 221764`. |
| `ref_coprime_abc_reyssat` | `sym_1087` | Late scale (`N > 10^5`) | Reyssat ABC triple `(2, 3^{10}·109, 23^5)` achieves `c = 6436343 > 50·15042 = 752100`. |
| `ref_sidon_shifted_3_4` | `sym_1190` | Inside original box | Shifted Sidon set `[3, 4]` has `sum_elems = 7 > 4 = 2·k·span`; translation invariance breaks unnormalised sum bounds unless pinned at `a_0 = 0`. |
| `ref_f2_linear_n1` | `sym_1264`, `sym_2565` | Inside original box (`n = 1`) | The `[1, 1, 1]` binary linear code gives `2kd = 2 > 1 = n^2` and `10(k + d) = 20 > 15n`. Repaired universally for `n ≥ 2` by `f2_singleton_repaired_n_ge_2`. |
| `ref_css_hamming_31_21_3` | `sym_1374`, `sym_2597`, `sym_1446` | Late scale (`n = 31 > 16`) | Quantum Hamming `[[31, 21, 3]]` (verified inside Lean's kernel) achieves `k d^2 = 189 > 186 = 6n` and `2kd = 126 > 93 = 3n`. |
| `ref_css_surface_25_1_5` | `sym_1379`, `sym_1385` | Late scale (`n = 25 > 16`) | Rotated surface code `[[25, 1, 5]]` keeps `w_max = 4` and `d_X^{\mathrm{stab}} = 2` while exact distance reaches `d = 5 > 4`. |

## Scope and Limitations

- **Kissing bounds (`d = 17..23`):** `delsarte_kissing_bound_d17` through `delsarte_kissing_bound_d23` prove the full exact Delsarte LP upper-bound implication from the Schoenberg PSD finite-sum inequality and rational interval nonpositivity `[-1, 1/2]`. Re-deriving Schoenberg's spherical-harmonic positive-definiteness theorem over real inner-product spaces sits outside Pure-`Init` `ℤ` arithmetic and is taken as the theorem's explicit hypothesis `hpsd`.
- **Erdős–Straus non-existence (`p = 526681`):** `erdos_straus_witness_526681` checks the exact minimal solution `(131682, 1475760162, 16194254137707)` and `4x - p = 47 > 40` inside Lean's kernel, while the exhaustive non-existence proof over `x ∈ [131671..131681]` (exact divisor enumeration of `(px)^2`) and the `[[25, 1, 5]]` exact distance enumeration (`2^{13} = 8192` kernel vectors) run in zero-float exact integer arithmetic in `python/verify_all.py`.
- **Binary linear and CSS Singleton hypotheses (`PopperSurvivors.lean:2959-3003`):** `f2_singleton_repaired_n_ge_2` and `css_singleton_and_degen_corollaries` take the Singleton inequalities (`k + d ≤ n + 1`, `k + d_X + d_Z ≤ n + 2`, and `d_X + d_Z ≤ n`) as explicit hypotheses rather than re-deriving them from parity-check matrices inside Lean. Likewise, `css_all_pairs_orth_implies_const_bits` and `css_strict_singleton_k1_obstruction` machine-check the constant-bit and `n = 3` odd-weight contradiction kernels for the rank-`1` case; the matrix rank-reduction step ruling out `r_X ≥ 2` or `r_Z ≥ 2` sits outside the Lean proof term.

## Verification and Reproduction

```bash
bash studies/popper-to-lean-and-kissing-d17-23/check.sh
```

`check.sh` runs `python/verify_all.py` and `tests/test_mutations.py` (`21/21` mutations killed) under `-I -B`, `-I -O -B`, and `-I -B -W error` (requiring byte-identical stdout), validates `SHA256SUMS`, and—when Lean `4.36.0` is on `PATH`—compiles all three modules in an isolated temporary directory, diffs live `VerifyAxioms.lean` output against `lean/axioms_manifest.txt`, and replays `leanchecker --fresh` on `KissingD17To23`, `PopperSurvivors`, and `VerifyAxioms`.
