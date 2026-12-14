<!-- SPDX-License-Identifier: Apache-2.0 -->
# Frontier Exact-Certificate Atlas: Delsarte Kissing Bounds, Bilinear Matrix Multiplication, Farkas Subtree Pruning, and Erdős–Straus Reduction

Floating-point LP duals, heuristic tensor factorisations, and ad-hoc integer scans share one quiet failure mode: a rounding residual or an unchecked bit flip turns an apparent proof into an unverifiable number. This directory packages three exact, zero-float mathematical certificate families — paired with self-contained C11 verifiers (`-std=c11 -O2 -Wall -Wextra -Werror`), isolated standard-library Python exact-$\mathbb{Q}$ checkers, a `14/14` adversarial mutation kill suite, a dry-run sharded scale-out specification, and a companion Pure-`Init` Lean `4.36.0` package ([`packages/frontier-math-certificates-lean/`](../../packages/frontier-math-certificates-lean/README.md), `130` public theorems, zero `Classical.choice`, zero `sorryAx`, `5/5` `leanchecker --fresh` replays).

## Contents

| Path | Role |
| --- | --- |
| [`certificates/kissing_atlas_d3_16_24.json`](certificates/kissing_atlas_d3_16_24.json) | Exact rational Delsarte–Gegenbauer certificates for all `15` dimensions $d \in \{3..16, 24\}$ (`C > 0`, factored right/left linear terms, quadratic SOS factors, diagonally-dominant residuals) |
| [`certificates/bilinear_atlas.json`](certificates/bilinear_atlas.json) | Exact bilinear matrix-multiplication witnesses for `6` formats (`9,513` total 6-index Brent tensor entries across $\mathbb{Z}$ and $\mathbb{F}_2$, SHA-256 prefix `fa9fcb94160c339e`) |
| [`certificates/farkas_bnb_receipt.json`](certificates/farkas_bnb_receipt.json) | `28` denominator-cleared integer Farkas subtree certificates across `12` packing B&B instances (`8` root-LP-feasible / 0–1-infeasible + `4` root-LP-infeasible) and a `1,000`-feasible-LP matched-null receipt |
| [`certificates/erdos_straus_scan_receipt.json`](certificates/erdos_straus_scan_receipt.json) | Exhaustive prime scan receipt up to $10^8$ (`5,761,455` primes, `179,468` open mod-840 primes, `0` failures, witness XOR digest `886c66e1936ee1b9`) |
| [`src/kissing_exact_check.c`](src/kissing_exact_check.c) | Self-contained C11 arbitrary-precision (`256`-limb BigInt/BigRat) verifier checking Gegenbauer recurrence, normalisation $G_k^{(d)}(1) = 1$, coefficient non-negativity, diagonal dominance, and exact polynomial identity $-f_d(t) = C F(t) + R(t)$ across all `15` dimensions |
| [`src/flip_graph_f2.c`](src/flip_graph_f2.c) | Bitwise `uint64_t` flip-graph search engine over $\mathbb{F}_2$ (Kauers–Moosbauer reductions and rank-preserving flips, `~2.26M` flips/sec) plus exact verifier for all `6` integer and $\mathbb{F}_2$ schemes |
| [`src/farkas_cert_check.c`](src/farkas_cert_check.c) | Exact `__int128` Farkas infeasibility checker (`28/28` PASS; `~10.8–11.3M` certificates/sec on local throughput benchmark) |
| [`src/erdos_straus_scan.c`](src/erdos_straus_scan.c) | Overflow-proof `__uint128_t` prime sieve and modular Erdős–Straus scanner (`10^8` in `~0.31s`, `0` failures) |
| [`python/verify_frontier_certificates.py`](python/verify_frontier_certificates.py) | Zero-float, zero-bare-`assert` stdlib Python verifier re-checking Pillar A via both exact rational Sturm sign-variation chains and factored-SOS identities, Pillar B across all `9,513` tensor entries + `28` Farkas certificates + `1,000`-LP matched null, and Pillar C across all `840` residue classes + top-5 hardest prime witnesses |
| [`python/mutation_suite.py`](python/mutation_suite.py) | `14`-mutation adversarial suite injecting single-coefficient, root-bound, residual, Sturm, bit-flip, integer-entry, Farkas-dual, and Egyptian-fraction corruptions (`14/14` killed, `0` escapes) |
| [`wave2_scale_spec/`](wave2_scale_spec/wave2_manifest.json) | Dry-run-validated `41`-shard, `4`-campaign scaling manifest (`dry_run_shard_runner.py --dry-run`, `$0` Wave-1 cloud burn, deterministic plan SHA-256 `2032cd5ff53c22ec72475b551468ec340e0d2bfb5c5206f64e3fc9e355f02d95`) |
| [`check.sh`](check.sh) | Single-command end-to-end replay compiling all four C11 sources with `-Werror`, running all exact verifiers, checking `3`-mode isolated Python parity, and auditing Lean static purity |

---

## Pillar A — Exact Rational Delsarte–Gegenbauer Kissing-Number Atlas ($d \in \{3..16, 24\}$)

For every dimension $d \in \{3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24\}$, we construct a rational Gegenbauer expansion $f_d(t) = 1 + \sum_{k=1}^{m} c_k G_k^{(d)}(t)$ with $c_k \in \mathbb{Q}_{\ge 0}$ and $G_k^{(d)}(1) = 1$, and certify without floating-point arithmetic that:

1. $c_0 = 1$, $c_k \ge 0$ for all $1 \le k \le m$, and $f_d(1) = \sum_{k=0}^{m} c_k < \lfloor f_d(1) \rfloor + 1$;
2. $f_d(t) \le 0$ for all $t \in [-1, 1/2]$, verified independently on two bases:
   - **Exact rational Sturm chain** on $[-1, 1/2]$ (Python `fractions.Fraction`), confirming zero odd-multiplicity interior roots and negative interior sign;
   - **Exact algebraic factored-SOS identity** $-f_d(t) = C \cdot \prod_i (a_i - t)\prod_j (t - b_j)\prod_\ell ((t - r_\ell)^2 + s_\ell^2) + R(t)$ with $C > 0$, $a_i \ge 1/2$, $b_j \le -1$, and $R_0 \ge \sum_{k \ge 1} |R_k|$, checked identically in C11 BigInt/BigRat, Python `Fraction`, and Pure-`Init` Lean `4.36.0` (`KissingDelsarteCert.lean`). Across `14` of the `15` dimensions ($d \in \{4..16, 24\}$), the residual vanishes identically ($R(t) \equiv 0$); only $d = 3$ uses a non-zero diagonally-dominant rational residual.

### Prior-Art & Scope Comparison (Pillar A)

Numerical LP bounds are classical (`N0`: Delsarte–Goethals–Seidel 1977; Odlyzko–Sloane 1979; Levenshtein 1979), and modern semidefinite programming bounds (Musin 2008; Bachoc–Vallentin 2008; Mittelmann–Vallentin 2010; Machado–de Oliveira Filho 2018; Cohn–Kumar 2004) tighten dimensions outside $d \in \{8, 24\}$. The contribution here (`N1`) is a unified zero-float rational certificate atlas verified simultaneously by exact Sturm sequences, exact C11 arbitrary-precision arithmetic, and Pure-`Init` Lean `4.36.0` (`leanchecker --fresh`, zero `Classical.choice`). Schoenberg's spherical positivity theorem $\sum_{i,j} G_k^{(d)}(\langle x_i, x_j\rangle) \ge 0$ is classical harmonic analysis outside the Pure-`Init` kernel.

| $d$ | Degree $m$ | Certified Delsarte LP Bound (`exact-Q` / C11 / Lean) | Odlyzko–Sloane (1979) Delsarte LP (`N0`) | Best-Known Lower Bound | Best-Known Published Upper Bound (Exact / SDP) | Status & Residual |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `3` | `9` | `13` | `13` | `12` ($A_3 / D_3$) | `12` (exact) | Tight Delsarte LP; diag.-dom. residual |
| `4` | `9` | `25` | `25` | `24` ($D_4$) | `24` (exact, Musin 2008) | Tight Delsarte LP; $R \equiv 0$ |
| `5` | `10` | `46` | `46` | `40` | `43` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `6` | `10` | `82` | `82` | `72` ($E_6$) | `76` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `7` | `10` | `140` | `140` | `126` ($E_7$) | `132` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `8` | `6` | `240` | `240` | `240` ($E_8$) | `240` (**exact**) | **Sharp $E_8$ optimum**; $R \equiv 0$ |
| `9` | `11` | `380` | `380` | `306` | `363` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `10` | `11` | `595` | `595` | `510` | `552` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `11` | `11` | `915` | `915` | `604` | `867` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `12` | `11` | `1,416` | `1,416` | `841` | `1,354` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `13` | `12` | `2,233` | `2,233` | `1,154` | `2,063` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `14` | `12` | `3,492` | `3,492` | `1,932` | `3,172` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `15` | `12` | `5,431` | `5,431` | `2,564` | `4,851` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `16` | `13` | `8,313` | `8,313` | `4,320` ($\Lambda_{16}$) | `7,314` (SDP) | Tight Delsarte LP; $R \equiv 0$ |
| `24` | `10` | `196,560` | `196,560` | `196,560` (Leech $\Lambda_{24}$) | `196,560` (**exact**) | **Sharp Leech optimum**; $R \equiv 0$ |

---

## Pillar B — Bilinear Matrix-Multiplication Atlas & Exact Rational Farkas Subtree Pruner

### Bilinear Matrix-Multiplication Schemes (`9,513` Kernel-Checked Entries)

Starting from Strassen's $49$-term $\langle 4,4,4\rangle$ scheme over $\mathbb{F}_2$, the bitwise `uint64_t` C11 flip-graph engine (`src/flip_graph_f2.c`) performs Kauers–Moosbauer random rank-preserving flips and exact reductions at `~2.26M` flips/sec, discovering from scratch an explicit rank-`47` $\langle 4,4,4\rangle$ bilinear scheme over $\mathbb{F}_2$ (discovered live in `36.379s`), together with rank-`26` $\langle 2,4,4\rangle$, rank-`29` $\langle 3,3,4\rangle$, and rank-`39` $\langle 3,4,4\rangle$ schemes over $\mathbb{F}_2$. Together with integer witnesses for Strassen $\langle 2,2,2\rangle = 7$ and Laderman $\langle 3,3,3\rangle \le 23$, all `9,513` 6-index Brent tensor entries are independently verified in C11, Python, and Pure-`Init` Lean `4.36.0` (via proved carry-free radix-64 packed evaluation for `terms.length < 64`).

| Scheme | Format | Field | Certified Rank | Tensor Entries Checked | Prior-Art Reference (`N0`) | Scope & Novelty Note |
| --- | --- | --- | ---: | ---: | --- | --- |
| `strassen_2x2x2` | $\langle 2,2,2\rangle$ | $\mathbb{Z}$ | `7` | `64` | Strassen (1969); optimal (Winograd 1971) | `N0` rank; Lean + C11 + Python checked |
| `laderman_3x3x3` | $\langle 3,3,3\rangle$ | $\mathbb{Z}$ | `23` | `729` | Laderman (1976); best known over $\mathbb{Z}, \mathbb{F}_2$ | `N0` rank; Lean + C11 + Python checked |
| `flipgraph_2x4x4_r26` | $\langle 2,4,4\rangle$ | $\mathbb{F}_2$ | `26` | `1,024` | Best known over $\mathbb{F}_2$ (`26`, Kauers–Moosbauer 2023) | `N0` rank; live C11 discovery + Lean kernel proof |
| `flipgraph_3x3x4_r29` | $\langle 3,3,4\rangle$ | $\mathbb{F}_2$ | `29` | `1,296` | Best known over $\mathbb{F}_2$ (`29`, Smirnov / Kauers–Moosbauer) | `N0` rank; live C11 discovery + Lean kernel proof |
| `flipgraph_3x4x4_r39` | $\langle 3,4,4\rangle$ | $\mathbb{F}_2$ | `39` | `2,304` | Known best over $\mathbb{F}_2$ is `38` (Kauers–Moosbauer 2023) | `N0` rank (`+1` above best known); Lean kernel proof |
| `flipgraph_4x4x4_r47` | $\langle 4,4,4\rangle$ | $\mathbb{F}_2$ | `47` | `4,096` | Best known over $\mathbb{F}_2$ (`47`, Fawzi et al. 2022; Kauers–Moosbauer 2023) | `N0` rank; live `36.379s` C11 discovery + all `4,096` entries Lean kernel-checked (`N1` end-to-end formalisation) |

### Exact Rational Farkas Subtree Pruner

To prune branch-and-bound subtrees without trusting floating-point simplex statuses, every pruned node emits an exact denominator-cleared integer dual certificate $y \in \mathbb{Z}_{\ge 0}^m$ satisfying $y^\top A \ge 0$ and $y^\top b < 0$:

- **Matched null control (`1,000` feasible LPs):** `0/1,000` false prunes and `0/1,000` forged duals accepted (primal witness SHA-256 `646d11f859fb03d22d8f7c1cd8398b4378e4c5050c30b9608ed28c25d4c1e32e`).
- **Packing B&B suite (`12` instances):** `8` genuinely root-LP-feasible / 0–1-infeasible multi-depth instances plus `4` root-LP-infeasible instances; Farkas pruning cuts explored nodes from `22,014` to `92` (`239.3x` reduction) across `28` exact certificates spanning depths `0..3`.
- **Verifier throughput & formal soundness:** `src/farkas_cert_check.c` validates `28/28` certificates at `~10.8–11.3M` certificates/sec (`1,400,000` checks in `~0.124s`), backed by universal non-negative and mixed-constraint soundness theorems in `FarkasPrunerCert.lean`.

---

## Pillar C — Erdős–Straus Universal Mod-840 Reduction & Exhaustive $10^8$ Prime Scan

The Erdős–Straus conjecture asserts that $4/n = 1/x + 1/y + 1/z$ has a positive integer solution for every $n \ge 2$. Mordell (1967) established the classical modular sieve modulo `840` leaving six quadratic-residue classes, and Salez (2014) verified the conjecture numerically up to $10^{17}$ (`N0` prior art).

Here we package a clean zero-float formal-plus-computational baseline (`N1` formal/exact bundle, explicitly scoped below the $10^{17}$ numerical record):

- **Universal Lean reduction (`ErdosStrausReductionCert.lean`):** Proves multiplicative closure and `12` explicit parametric polynomial identities that unconditionally eliminate `834/840` (`99.286%`) of all residue classes modulo `840` for all $n \ge 2$, leaving only $r \in \{1, 121, 169, 289, 361, 529\} \pmod{840}$, and kernel-checks the five hardest prime witnesses below $10^8$.
- **Overflow-proof `__uint128_t` C11 scan (`src/erdos_straus_scan.c`):** Exhaustively checks all `5,761,455` primes up to `100,000,000` (`179,468` primes in the six open mod-840 classes) in `~0.31s` with `0` failures and deterministic witness XOR digest `886c66e1936ee1b9`.

---

## Five-Way Verification, Mutation Kill Suite & Wave-2 Readiness

Every artifact is independently cross-checked across five bases:

1. **Pure-`Init` Lean `4.36.0` + `leanchecker --fresh`:** `130` public theorems (`0` private), `0` disallowed axioms (`10` zero-axiom, `45` `[propext]`, `75` `[propext, Quot.sound]`; zero `Classical.choice`, zero `sorryAx`), `5/5` modules replayed (`axioms_manifest.txt` SHA-256 `af9a4b607bc1cd881bb55e54877a2846e9e35f4da9494970f885c772bd357a1c`).
2. **C11 (`-std=c11 -O2 -Wall -Wextra -Werror`):** Zero warnings, zero floats across all four sources (`kissing_exact_check.c`, `flip_graph_f2.c`, `farkas_cert_check.c`, `erdos_straus_scan.c`).
3. **Python exact-$\mathbb{Q}$ (`-I -B`, `-I -O -B`, `-I -B -W error`):** Byte-identical stdout across all three isolated modes, zero bare `assert`s, zero floats.
4. **Adversarial mutation suite (`python/mutation_suite.py`):** `14/14` injected corruptions detected and rejected (`0` escapes, byte-identical across all three isolated modes).
5. **Wave-2 scaling specification (`wave2_scale_spec/`):** Dry-run validated (`4` campaigns, `41` disjoint/contiguous shards covering $d = 17..23$ higher-degree kissing LPs, $\langle 4,4,4\rangle / \langle 4,5,5\rangle$ flip-graph seed sweeps, depth-4 Farkas B&B prefixes, and Erdős–Straus $[10^8, 10^{10}]$ prime ranges) at `$0` Wave-1 cloud burn.

### Reproduce Locally

```bash
bash theorems/frontier-math-certificates/check.sh
python3 -I -B scripts/verify_lean_packages.py --package frontier-math-certificates-lean --build
```
