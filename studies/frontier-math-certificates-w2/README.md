# Exact Zero-Float Certificates: Full `d = 3..24` Kissing-Number Atlas, De Groote Gauge-Fixed Bilinear Lifts, and Erdős–Straus to 10¹⁰

This study packages three standalone, zero-float mathematical certificate suites under a single five-way verification harness: strict C11 compiled under `-O2 -Wall -Wextra -Werror`, C11 compiled under AddressSanitizer and UndefinedBehaviorSanitizer (`-fsanitize=address,undefined`), and three isolated Python modes (`-I -B`, `-I -O -B`, and `-I -B -W error`) checked for byte-identical verdicts plus an 18-case adversarial mutation suite. Every rational check runs in exact integer or arbitrary-precision rational arithmetic with no floating-point operations in any mathematical or verification path (the C11 flip-graph and Erdős–Straus drivers use `double` strictly for wall-clock timing and throughput display).

1. **Complete `d = 3..24` Delsarte–Gegenbauer Kissing-Number Atlas (`22/22` dimensions):** Exact rational linear-programming certificates closing the seven intermediate dimensions (`d = 17..23`) alongside `d = 3..16` and `d = 24`, verified independently by a 512-limb C11 exact `BigInt`/`BigRat` verifier and by exact rational Sturm sign-variation plus factored sum-of-squares checks in Python. Twenty-one of the twenty-two dimensions close with identically zero residual (`R = 0`), with `d = 3` certified by an exact diagonally dominant degree-6 even rational residual polynomial (`R_0 ≥ ∑_{k≥1} |R_k|`).
2. **Bilinear Matrix-Multiplication Atlas, De Groote Gauge-Fixed `ℤ`-Lifts, and Mod-4 Farkas Dual Obstructions:** Six exact `{-1, 0, +1}` integer schemes over `ℤ` (`20,580` checked tensor entries), nine verified `𝔽₂` schemes (`33,380` checked tensor entries; `53,960` total), and five exact machine-checked mod-4 Farkas dual obstruction certificates (`43`-triple, `33`-triple, and `237`-triple dual witnesses). The structural observation driving the lifting results is that unrestricted mod-4 Hensel liftability is invariant under the de Groote symmetry group `GL_m(𝔽₂) × GL_n(𝔽₂) × GL_p(𝔽₂)`, whereas support-preserving `{-1, 0, +1}` sign-liftability is not: applying exact de Groote basis descent removes sign obstructions on `<2,4,5>` (`R = 33`) and `<3,4,4>` (`R = 39`), unlocking exact integer schemes on the first mod-4 linear solve while leaving `<4,4,4>` (`R = 47`) and `<4,4,5>` (`R = 63`) obstructed across their entire orbits by a `237`-triple unrestricted dual witness.
3. **Erdős–Straus Exact Verification to `10¹⁰`:** A mod-840 symbolic screen covering `834` of `840` residue classes unconditionally, coupled with a strictly segmented odd-only C11 sieve (`128 KiB` segment buffer, `< 12 MiB` peak RSS) verifying all `455,052,511` primes up to `10¹⁰` (`14,215,707` hard primes across the six open residue classes, `0` failures, `max_x_offset = 77`, deterministic witness digest `0x3f74560d6738247f` in `19.915 s` on a single CPU core) and re-checking the five hardest witnesses—reaching denominators `z > 2⁸⁴`—in exact 256-bit C11 arithmetic and arbitrary-precision Python with deterministic Miller–Rabin primality.

---

## 1. Complete `d = 3..24` Exact Zero-Float Kissing-Number Atlas

For unit vectors on `S^{d-1}` with pairwise inner products in `[-1, 1/2]`, Delsarte's theorem bounds the kissing number `τ_d` by `⌊f(1)⌋` for any polynomial `f(t) = ∑_{k=0}^{N} c_k P_k^{(d)}(t)` normalised to `P_k^{(d)}(1) = 1` with `c_0 = 1`, `c_k ≥ 0` for all `k ≥ 1`, and `f(t) ≤ 0` for every `t ∈ [-1, 1/2]`.

Every certificate in `certificates/kissing_atlas_d3_24.json` encodes `c_k`, `f(1)`, and the exact factorisation
```text
f(t) = -C · ∏_i (a_i - t) · ∏_j (t - b_j) · ∏_m ((t - u_m)² + v_m²) + R(t)
```
as reduced `[num, den]` integer pairs with `C > 0`, `a_i ≥ 1/2`, `b_j ≤ -1`, and `v_m ≥ 0`. Both verifiers independently reconstruct the unit-normalized Gegenbauer polynomials `P_k^{(d)}(t)` from the exact rational three-term recurrence, verify coefficient-by-coefficient polynomial identity in the monomial basis, check `c_0 = 1`, `c_k ≥ 0`, and `⌊f(1)⌋ = upper_bound`, and certify nonpositivity on `[-1, 1/2]` by two independent routes: direct factorisation sign proof (`R = 0` for `21/22` dimensions; exact diagonally dominant degree-6 even rational residual polynomial `R_0 ≥ ∑_{k≥1} |R_k|` for `d = 3`) and exact rational Sturm sign-variation counting in Python. In C11, `src/kissing_exact_check_w2.c` executes the entire `22`-dimension check with fixed-width 512-limb (`16,384`-bit) exact `BigInt`/`BigRat` arithmetic—needed for the large exact denominators that arise in degrees `13` and `14` across `d = 17..23`—with zero floating-point types.

### Complete 22-Dimension Comparison (`d = 3..24`)

The 2-point Delsarte LP bound is exact in dimensions `8` and `24` (the `E_8` and Leech lattices). Across `d ∈ {5..7, 9..23}`, 3-point semidefinite programming (Bachoc–Vallentin, Mittelmann–Vallentin, Machado–Oliveira Filho) produces strictly tighter upper bounds, while `τ_3 = 12` (Schütte–van der Waerden, 1953) and `τ_4 = 24` (Musin, 2008) are exact by non-LP geometric and extended Delsarte arguments. Here our contribution is a complete, uniform, zero-float certificate atlas for all twenty-two dimensions `d = 3..24` matching the Odlyzko–Sloane (1979) Delsarte LP floor—and sharpening the classical `d = 23` LP rounding (`128,096` to `128,095`, with exact `f(1) ≈ 128,095.9476`).

| `d` | Deg | Exact `⌊f(1)⌋` (This Atlas) | Approx. `f(1)` | Residual `R` | Odlyzko–Sloane LP (1979) | Best Known UB (Exact / SDP) | Best Known LB |
| --: | --: | --: | --: | :---: | --: | --: | --: |
| 3 | 9 | 13 | 13.3107 | Diag-dom | 13 | 12 (exact) | 12 |
| 4 | 9 | 25 | 25.5803 | `0` | 25 | 24 (exact) | 24 |
| 5 | 10 | 46 | 46.6260 | `0` | 46 | 43 | 40 |
| 6 | 10 | 82 | 82.7848 | `0` | 82 | 76 | 72 |
| 7 | 10 | 140 | 140.4112 | `0` | 140 | 132 | 126 |
| **8** | **6** | **240** | **240.0000** | **`0`** | **240** | **240 (exact)** | **240** |
| 9 | 11 | 380 | 380.1868 | `0` | 380 | 363 | 306 |
| 10 | 11 | 595 | 595.8638 | `0` | 595 | 553 | 510 |
| 11 | 11 | 915 | 915.5903 | `0` | 915 | 868 | 593 |
| 12 | 11 | 1,416 | 1,416.5192 | `0` | 1,416 | 1,355 | 840 |
| 13 | 12 | 2,233 | 2,233.7205 | `0` | 2,233 | 2,064 | 1,154 |
| 14 | 12 | 3,492 | 3,492.3365 | `0` | 3,492 | 3,174 | 1,932 |
| 15 | 12 | 5,431 | 5,431.0996 | `0` | 5,431 | 4,853 | 2,564 |
| 16 | 13 | 8,313 | 8,313.8633 | `0` | 8,313 | 7,320 | 4,320 |
| **17** | **13** | **12,218** | **12,218.8061** | **`0`** | **12,218** | **10,978** | **5,730** |
| **18** | **13** | **17,877** | **17,877.6721** | **`0`** | **17,877** | **16,406** | **7,654** |
| **19** | **13** | **25,900** | **25,900.7843** | **`0`** | **25,900 / 25,901** | **24,417** | **11,692** |
| **20** | **13** | **37,974** | **37,974.4869** | **`0`** | **37,974** | **36,195** | **19,448** |
| **21** | **13** | **56,851** | **56,851.9621** | **`0`** | **56,851 / 56,852** | **53,524** | **29,768** |
| **22** | **14** | **86,537** | **86,537.5709** | **`0`** | **86,537** | **80,810** | **49,896** |
| **23** | **14** | **128,095** | **128,095.9476** | **`0`** | **128,096** | **122,351** | **93,150** |
| **24** | **10** | **196,560** | **196,560.0000** | **`0`** | **196,560** | **196,560 (exact)** | **196,560** |

*Literature reference column reflects Henry Cohn's kissing-number compilation (incorporating Bachoc–Vallentin, Mittelmann–Vallentin, Machado–Oliveira Filho, and updated constructions; note that recent lower-bound constructions slightly raise several lower bounds in `d = 18..21` without altering the gap to the 2-point LP).*

---

## 2. Bitwise `𝔽₂` Flip-Graph Search, De Groote Gauge-Fixed `ℤ`-Lifts, and Mod-4 Farkas Dual Obstructions

Matrix multiplication of an `m × n` matrix by an `n × p` matrix is encoded by the bilinear tensor `⟨m, n, p⟩` of dimension `(mn) × (np) × (mp)`. Over `𝔽₂`, a rank-`R` decomposition packs each rank-1 term `(u_r, v_r, w_r)` into three `uint32_t` bitmasks (supporting up to `32` entries per matrix), allowing the C11 engine `src/flip_graph_w2.c` to execute flip-graph walks, plus-bridge transitions, exact `GL_m(𝔽₂) × GL_n(𝔽₂) × GL_p(𝔽₂)` de Groote sparsification, and exact mod-4 linear obstruction diagnostics in `< 16 MiB` of RAM.

### Why De Groote Basis Descent Unlocks `{-1, 0, +1}` Integer Lifts

Given a verified `𝔽₂` scheme `∑_{r=1}^R u_r ⊗ v_r ⊗ w_r ≡ T_{⟨m,n,p⟩} (mod 2)`, lifting to `ℤ / 4ℤ` takes two distinct forms:

- **Support-preserving sign lift (`{-1, 0, +1}`):** Replace each `1` entry in `(u_r, v_r, w_r)` by `(-1)^{s}` with `s ∈ 𝔽₂` while leaving every `0` entry fixed at `0`. Modulo `4`, the resulting tensor discrepancy `(∑ u_r ⊗ v_r ⊗ w_r - T) / 2 (mod 2)` is an affine linear system over `𝔽₂` in the sign bits.
- **Unrestricted mod-4 Hensel lift (`ℤ / 4ℤ`):** Perturb every entry—including zero entries—by `2 δ` with `δ ∈ 𝔽₂`. Because any invertible matrix in `GL_d(𝔽₂)` lifts to a unimodular matrix in `GL_d(ℤ)`, unrestricted mod-4 liftability is a genuine invariant of the de Groote orbit `GL_m(𝔽₂) × GL_n(𝔽₂) × GL_p(𝔽₂)`.

Support-preserving sign-liftability is **not** a de Groote invariant: changing bases mixes zero and nonzero entries, changing the support constraint set even while preserving rank and orbit equivalence. That asymmetry showed up directly in our atlas. Before de Groote sparsification, our `<2,4,5>` (`R = 33`, `330` NNZ) and `<3,4,4>` (`R = 39`, progressing from a `600`-NNZ initial raw seed through the archived `486`-NNZ pre-gauge representative) `𝔽₂` schemes were strictly sign-lift obstructed mod `4`—we preserve the `486`-NNZ pre-de-Groote `<3,4,4>` representative in `certificates/bilinear_atlas_w2.json` alongside its machine-checked `43`-triple Farkas dual vector `y` satisfying `yᵀ A = 0` and `yᵀ b = 1 (mod 2)`. Applying exact de Groote descent brought `<3,4,4>` from the `600`-NNZ initial seed (through `486` pre-gauge) down to `297` NNZ (`-50.5%` relative to seed) and `<2,4,5>` from `330 → 254` NNZ, eliminating the support-preserving obstruction and producing exact `{-1, 0, +1}` integer schemes over `ℤ` on the first linear solve across all six non-`<4,4,4>` formats.

By contrast, `<4,4,4>` at rank `47` (sparsified `728 → 480` NNZ, `-34.1%`) and its block extension `<4,4,5>` at rank `63` (`528` NNZ, matching AlphaTensor's `𝔽₂` rank `63`) both carry exact `33`-triple sign-lift AND `237`-triple unrestricted mod-4 Farkas dual certificates: no representative anywhere in their de Groote orbits lifts to `ℤ / 4ℤ`, `ℤ₂`, or `ℤ`. We also probed `<4,4,4>` over `𝔽₂` for `R ≤ 46` across `52.3M` flips and `16.78M` plus-bridges starting from our rank-`47` witness (which is an isolated vertex in the 0-plus flip graph); `47` held as the search floor throughout, consistent with the literature where `47` remains the best known `𝔽₂` rank (AlphaTensor, 2022) and `48` over `ℂ` (AlphaEvolve, 2025).

### Complete Bilinear Atlas (`certificates/bilinear_atlas_w2.json`)

Every scheme below is verified on `100%` of its `(mnp)²` tensor entries in both C11 (`-O2` and ASan/UBSan) and Python (`-I -B`, `-I -O -B`, `-I -B -W error`), and every Farkas dual certificate is independently checked for `yᵀ A ≡ 0 (mod 2)` and `yᵀ b ≡ 1 (mod 2)`.

| Format `⟨m,n,p⟩` | Witness Name | Ring | Rank `R` | NNZ | Entries Verified | Mod-4 Sign Status | Mod-4 Hensel Status | Prior-Art Reference (`𝔽₂` / `ℤ` or `ℂ`) |
| :---: | :--- | :---: | --: | --: | --: | :---: | :---: | :--- |
| `⟨2,3,4⟩` | `z_234_r20` / `f2_234_r20_sparse` | `ℤ` & `𝔽₂` | **20** | 130 | 576 | `liftable_exact_z` | `liftable_mod4` | Optimal known `20` (Hopcroft–Kerr / Smirnov) |
| `⟨2,4,5⟩` | `z_245_r33` / `f2_245_r33_sparse` | `ℤ` & `𝔽₂` | **33** | 254 | 1,600 | `liftable_exact_z` | `liftable_mod4` | Optimal known `33` (`330 → 254` NNZ) |
| `⟨2,5,5⟩` | `z_255_r40` / `f2_255_r40_sparse` | `ℤ` & `𝔽₂` | **40** | 360 | 2,500 | `liftable_exact_z` | `liftable_mod4` | Optimal known `40` (`42 → 40` in `0.82 s`, `515 → 360` NNZ) |
| `⟨3,4,4⟩` | `f2_344_r39_pre_degroote` | `𝔽₂` | 39 | 486 | 2,304 | **Obstructed (`43`-triple)** | `liftable_mod4` | Archived pre-gauge representative (from `600`-NNZ initial seed; proves non-invariance) |
| `⟨3,4,4⟩` | `z_344_r39` / `f2_344_r39_sparse` | `ℤ` & `𝔽₂` | **39** | 297 | 2,304 | `liftable_exact_z` | `liftable_mod4` | Kauers–Moosbauer (2023) record `38`; `600 → 486 → 297` NNZ (`-50.5%` from seed) |
| `⟨3,4,5⟩` | `z_345_r48` / `f2_345_r48_sparse` | `ℤ` & `𝔽₂` | **48** | 350 | 3,600 | `liftable_exact_z` | `liftable_mod4` | Smirnov (2013) `48` upgraded to `{-1,0,+1}`; KM/AlphaTensor `47` |
| `⟨4,4,4⟩` | `f2_444_r47_sparse` | `𝔽₂` | **47** | 480 | 4,096 | **Obstructed (`33`-triple)** | **Obstructed (`237`-triple)** | Matches AlphaTensor `47` (`𝔽₂`); `728 → 480` NNZ; no `ℤ` lift |
| `⟨4,4,5⟩` | `f2_445_r63_sparse` | `𝔽₂` | **63** | 528 | 6,400 | **Obstructed (`33`-triple)** | **Obstructed (`237`-triple)** | Matches AlphaTensor `63` (`𝔽₂`); KM `62`; inherits `237`-triple cert |
| `⟨4,5,5⟩` | `z_455_r80` / `f2_455_r80_sparse` | `ℤ` & `𝔽₂` | **80** | 720 | 10,000 | `liftable_exact_z` | `liftable_mod4` | `-20%` vs naive `100`; AlphaTensor `76`, AIH (2024) `73` |

---

## 3. Erdős–Straus Exact Verification to `10¹⁰`

The Erdős–Straus conjecture asks whether `4 / n = 1 / x + 1 / y + 1 / z` has positive integer solutions `(x, y, z)` for every integer `n ≥ 2`. It suffices to verify prime `p`, because any solution for a divisor `d | n` scales by `n / d`. Elementary modular identities eliminate every residue class modulo `840` except the six Mordell quadratic-residue classes:
```text
p ≡ 1, 121, 169, 289, 361, 529   (mod 840)
```
Python (`python/verify_frontier_w2.py`) algebraically verifies that all `834` remaining residue classes modulo `840` are covered unconditionally, leaving exactly these six classes.

`src/erdos_straus_10e10.c` scans all odd integers up to `N = 10¹⁰` using a strictly segmented odd-only sieve whose active bitset is fixed at `131,072` bytes (`128 KiB`, storing `1,048,576` odd integers and spanning `2,097,152` consecutive integers per segment using `9,591` odd base primes up to `10⁵`). Peak resident memory stays below `12 MiB` throughout the entire `10¹⁰` run. For every prime in the six open classes, the solver finds the smallest integer offset `k = x - ⌈p / 4⌉ ≥ 0` admitting an exact Egyptian split of `(4x - p) / (px) = 1 / y + 1 / z` and checks the exact Diophantine identity
```text
4 · x · y · z = p · (y · z + x · z + x · y)
```
in exact `__uint128_t` (with a `u256` four-limb C11 cross-checker for witnesses whose `4xyz` exceeds `2¹²⁸`), accumulating a deterministic XOR digest over every verified hard prime.

### Full `10¹⁰` Run Receipt (`certificates/erdos_straus_10e10_receipt.json`)

| Metric | Verified Value |
| :--- | :--- |
| Limit `N` | `10,000,000,000` (`10¹⁰`) |
| Total primes `π(10¹⁰)` | `455,052,511` (exact match to known `π(10¹⁰)`) |
| Hard primes verified (`6` open classes mod `840`) | `14,215,707` |
| Residue counts mod `840` (`1 / 121 / 169 / 289 / 361 / 529`) | `2,369,556` / `2,368,934` / `2,368,249` / `2,370,404` / `2,369,291` / `2,369,273` |
| Failures | `0` |
| Maximum `x` offset (`x - ⌈p/4⌉`) | `77` |
| Witness XOR digest | `0x3f74560d6738247f` |
| Segment buffer / Base primes / Single-core wall time | `131,072 B` (`128 KiB`) / `9,591` / `19.915 s` (`502.12M int/s`) |

#### Five Hardest Primes `≤ 10¹⁰` (Exact `u256` C11 + Python + Deterministic Miller–Rabin Verified)

| Prime `p` | `p mod 840` | `x` Offset | `x` | `y` | `z` |
| --: | --: | --: | --: | --: | --: |
| `2,188,191,769` | `169` | `77` | `547,048,020` | `3,849,070,897,314,611` | `305,650,546,264,418,821,980` |
| `9,018,577,681` | `1` | `76` | `2,254,644,497` | `66,233,516,718,585,720` | `435,373,276,928,620,382,567,880` |
| `8,289,804,121` | `361` | `71` | `2,072,451,102` | `59,861,371,901,287,164` | `20,676,627,694,009,069,708,375,788` |
| `3,342,343,489` | `289` | `62` | `835,585,935` | `11,126,755,060,498,692` | `99,971,613,233,793,345,388,140` |
| `6,841,196,041` | `1` | `59` | `1,710,299,070` | `48,956,036,705,942,624` | `370,484,354,199,378,465,931,680` |

*Scope note: Salez (2014) verified the Erdős–Straus conjecture up to `10¹⁷` using modular sieving at scale; this study's `10¹⁰` run is a compact, self-contained, single-core exact verification (`< 20 s`, `< 12 MiB` RAM) with zero-float `u256` witness auditing and an adversarial mutation suite.*

---

## 4. Verification, Mutation Suite, and Reproduction

Run the entire five-way verification harness (C11 `-O2`, C11 ASan/UBSan, live segmented Erdős–Straus scans up to `10⁷` under `-O2` and `10⁶` under ASan/UBSan plus `u256` top-5 witness parity, three isolated Python modes checked for byte-identical JSON verdicts, and the 18-case mutation kill suite covering tampered kissing coefficients/residuals/bounds, tampered bilinear tensors/dual certificates, and tampered Erdős–Straus witnesses):

```bash
bash studies/frontier-math-certificates-w2/check.sh
```

To replay the full `10¹⁰` Erdős–Straus scan directly (~20 seconds on a single CPU core, `< 12 MiB` RAM):

```bash
gcc -std=c11 -O2 -Wall -Wextra -Werror \
  studies/frontier-math-certificates-w2/src/erdos_straus_10e10.c -o /tmp/erdos_straus_10e10
/tmp/erdos_straus_10e10 --limit 10000000000
```

### Honest Scope & Novelty Summary

- **Known mathematical foundations (`N0`):** Delsarte's LP bound and Odlyzko–Sloane (1979) numerical kissing-number bounds; tighter SDP kissing-number upper bounds (Bachoc–Vallentin, Mittelmann–Vallentin, Machado–Oliveira Filho); existing matrix-multiplication rank records (Hopcroft–Kerr, Strassen, Smirnov, AlphaTensor, Kauers–Moosbauer, Arai–Ichikawa–Hukushima, AlphaEvolve); Salez's `10¹⁷` Erdős–Straus computational verification.
- **Verified engineering & structural contributions (`N1`):** First standalone, uniform zero-float exact rational certificate atlas covering all twenty-two dimensions `d = 3..24` verified by a 512-limb C11 engine and 3-mode Python Sturm/SOS checker (sharpening the classical `d = 23` LP rounding to `128,095`); exact de Groote gauge-fixing lifting six bilinear formats directly to `{-1, 0, +1}` integer schemes alongside machine-checked `43`-/`33`-/`237`-triple mod-4 Farkas dual obstruction certificates cleanly separating gauge-variant sign obstructions from orbit-invariant Hensel obstructions; and a sub-12 MiB segmented C11 `10¹⁰` Erdős–Straus verifier with exact `u256` witness cross-checking and 18/18 mutation kills.
