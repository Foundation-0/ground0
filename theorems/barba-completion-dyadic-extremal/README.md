# Barba Completion, Rigidity, and the Dyadic Extremal Law `M(2^t) = 2^t`

Take an $m \times n$ sign matrix $X \in \{-1, +1\}^{m \times n}$ whose distinct rows satisfy $|\langle x_i, x_k \rangle| \le 2$, or equivalently $\langle x_i, x_k \rangle^2 \le 4$. Let $M(n)$ be the largest row count $m$ achievable in dimension $n$.

This package (`theorems/barba-completion-dyadic-extremal/` in `Foundation-0/ground0`) is a self-contained Lean 4 (`v4.36.0`, `Init` only, zero external dependencies, zero axioms — not even `propext`, `Quot.sound`, or `Classical.choice`) formalisation of the structural theory of these packed sign frames for $n \ge 8$ divisible by $4$: the universal bound $M(n) \le n + 1$, canonical row-switched Barba completion with exact two-sign uniqueness, the odd-square obstruction $2n + 1 = r^2$, the dyadic extremal law $M(2^t) = 2^t$ for all $t \ge 3$, exact boundary sharpness at $n = 4$, and a constructive conference-matrix / affine-plane realisation family certifying $M(n) = n + 1$ at $n \in \{12, 24, 112, 264, 760\}$.

## How the Proof Forces Rigidity

The whole hierarchy comes from one integer double count.

When $4 \mid n$, distinct rows of a packed sign frame have even inner products, so $|\langle x_i, x_k \rangle| \le 2$ restricts every off-diagonal Gram entry to $\{-2, 0, +2\}$. Comparing the Frobenius norm $\operatorname{tr}((X X^\top)^2)$ with $\operatorname{tr}((X^\top X)^2)$ gives two competing bounds on the same integer sum: each off-diagonal row inner product contributes at most $4$, while the column parity vector $v_j = \prod_{i < m} X_{i,j}$ forces a congruence lower bound on the column Gram matrix $X^\top X$. For $n \ge 8$ and $m = n + 2$, the resulting gap is the positive quadratic $2(n - 8)^2 + 24(n - 8) + 56 > 0$, closing out $m \ge n + 2$ (`BarbaDyadic.upper`).

At the extremal count $m = n + 1$, the slack disappears completely. Every inequality in the double count saturates simultaneously:

1. **Parity and Gram rigidity (`BarbaDyadic.rigidity`).** Let $p_i = \prod_{j < n} X_{i,j}$ be the row parities, $r = \sum_{i < n+1} p_i$ their imbalance, and $s_i = \langle v, x_i \rangle$ the score of row $i$ against the column parity vector $v$. Saturation forces:
   - $r^2 = 2n + 1$,
   - $X^\top X = n I + v v^\top$,
   - $s_i^2 = 2(n + 1) - 2 p_i r$ for every $i < n + 1$.
2. **Canonical Barba completion and exact uniqueness (`BarbaDyadic.completion`, `BarbaDyadic.unique_completion`).** Because $s_i^2 > 0$, each row has a well-defined intrinsic orientation $\sigma_i = \operatorname{orientation}(s_i) \in \{-1, +1\}$. Switching rows by $\sigma$ and appending the row-parity column $p$ produces an $(n + 1) \times (n + 1)$ Barba matrix $Y = [\operatorname{diag}(\sigma) X \mid p]$ satisfying $Y Y^\top = n I + J$. Conversely, any row switching $u$ and extra sign column $e$ that completes $X$ to a Barba matrix must take the form $(u, e) = (s_1 \sigma, s_2 p)$ on $\{0, \dots, n\}$ for two independent global signs $s_1, s_2 \in \{-1, +1\}$.
3. **Odd-square obstruction and dyadic collapse (`BarbaDyadic.necessary_square`, `BarbaDyadic.sharp_iff_barba`, `BarbaDyadic.nonsquare_upper`, `BarbaDyadic.dyadic_nonsquare`, `BarbaDyadic.sharp_dyadic`).** Since $r^2 = 2n + 1$ forces $r = \pm(2q + 1)$, an $(n + 1)$-row frame can exist only when $n = 2q(q + 1)$, and $M(n) = n + 1$ holds if and only if a Barba matrix of order $n + 1$ exists. Whenever $2n + 1$ is not a square, the upper bound drops to $M(n) \le n$. For dyadic dimensions $n = 2^t$ with $t \ge 3$, $2 \cdot 2^t + 1 = r^2$ would give $q(q + 1) = 2^{t-1}$ with $t - 1 \ge 2$, which is impossible because consecutive natural numbers have opposite parity and the odd factor would exceed $1$. Pairing this drop with Sylvester's recursive Hadamard construction gives $M(2^t) = 2^t$ for every $t \ge 3$.
4. **Sharpness of $n \ge 8$ and $t \ge 3$ at $n = 4$ (`BarbaDyadic.sharp_four`, `BarbaDyadic.boundary_obstruction`).** At $n = 4 = 2^2$, the eight sign vectors with fixed last entry $+1$ form an $8 \times 4$ packed frame, and a constructive pigeonhole argument over the eight antipodal octants shows no nine-row frame exists, so $M(4) = 8 > 5$. Even at five rows, `boundaryMatrix` is a $5 \times 4$ packed frame that cannot be completed to a Barba matrix by any row switching, even though a Barba matrix of order $5$ exists ($J_5 - 2 I_5$, giving `HasBarba 4`).
5. **Conference-matrix / affine-plane realisations: Brouwer's construction (`BarbaDyadic.design_realizes`, `BarbaDyadic.sharp_24` .. `BarbaDyadic.sharp_760`).** This item formalises a classical construction rather than a new one. A. E. Brouwer (1983) built symmetric designs, equivalently Barba matrices, of order $2q^2 + 2q + 1$ from a conference matrix of order $q + 1$ and an affine plane of order $q$; deleting one column of such a Barba matrix gives a $(2q(q + 1) + 1) \times 2q(q + 1)$ packed frame, which is exactly what `design_realizes` outputs. Its hypotheses are Brouwer's inputs written as integer identities: `hc_sign`, `hc_diag`, `hc_orth` make $C$ a conference matrix of order $q + 1$; `hw_sign`, `hw_gram`, `hw_sum` ask for a $(q + 1) \times q$ sign core $W$ whose distinct rows have inner product $-1$ (the conference matrix with its infinity column removed and the diagonal filled with $+1$, as in the witnesses); and `hl_val`, `hl_one` say that $L$ labels the $q^2$ points by their lines in $q + 1$ parallel classes, any two distinct points sharing exactly one class. The theorem then holds whenever those hypotheses hold, and sharpness for $q \ge 2$ is inherited from `upper`, not from the construction. Brouwer is therefore the substantive source for this realisation; the contributions of this package are items 1–4 (the upper bound, canonical completion, rigidity, exact uniqueness, the odd-square and dyadic laws, and the $n = 4$ boundary), which apply to every extremal frame whatever its origin. `sharp_24`, `sharp_112`, `sharp_264`, `sharp_760` ($q \in \{3, 7, 11, 19\}$) instantiate `design_realizes` with quadratic-residue conference matrices and the affine plane over $\mathbb{Z}/q$, every hypothesis checked by kernel evaluation.
6. **The dimension-12 witness is separate (`BarbaDyadic.sharp_12`).** `sharp_12` is not an instance of `design_realizes`. At $q = 2$ the hypothesis `hw_gram` asks two sign rows of length $2$ to have inner product $-1$, but every such inner product is $-2$, $0$ or $2$, so no admissible $W$ exists (a conference matrix of order $3$ fails for the same reason). `sharp_12` instead proves $M(12) = 13$ directly: the $13$ translates of the difference set $\{0, 1, 3, 9\} \bmod 13$ (the cyclic projective plane of order $3$) give a $\pm 1$ matrix whose rows meet pairwise in inner product $1$, one column is deleted, the resulting $13 \times 12$ frame is checked by kernel evaluation, and `upper` supplies the matching bound.

## Public Specification (`Challenge.lean` / `Solution.lean`)

`Challenge.lean` is self-contained (216 lines, zero imports, proof-free definitions token-identical to `BarbaDyadic/Defs.lean`) and uses only `Nat`, `Int`, finite range sums/products, and elementary matrix predicates. `Solution.lean` proves all 17 theorems with zero `sorry`, zero `native_decide`, and literal `[]` axioms across every exported theorem and every internal declaration in the repository (530 local declarations checked on Lean `v4.36.0`). Note on `comparator.json`: `permitted_axioms` is set to `["propext"]` solely because Lean `v4.36.0`'s comparator `primitiveTargets` unconditionally exports `Nat.land`, `Nat.lor`, and `Nat.xor` (which depend on `propext` inside Lean `Init`), causing external export checkers to fail if `propext` is omitted from the allowlist; none of the 17 theorems or any local module uses `propext`.

| # | Declaration (`BarbaDyadic.*`) | Statement |
|---|---|---|
| 1 | `upper` | $n \ge 8,\ 4 \mid n \implies M(n) \le n + 1$ |
| 2 | `completion` | $[\operatorname{diag}(\sigma) X \mid p]$ is a Barba matrix for every $(n+1) \times n$ packed frame |
| 3 | `rigidity` | $r^2 = 2n + 1$, $X^\top X = n I + v v^\top$, and $s_i^2 = 2(n+1) - 2 p_i r$ |
| 4 | `unique_completion` | Exact $\iff$ characterisation of all completions $(u, e)$ as $(s_1 \sigma, s_2 p)$ |
| 5 | `necessary_square` | `Realizes n (n + 1)` $\implies (\exists r,\ r^2 = 2n + 1) \land (\exists q,\ n = 2q(q + 1))$ |
| 6 | `sharp_iff_barba` | `Sharp n (n + 1) ↔ HasBarba n` ($n \ge 8,\ 4 \mid n$) |
| 7 | `nonsquare_upper` | $(\forall r,\ r^2 \ne 2n + 1) \implies M(n) \le n$ |
| 8 | `dyadic_nonsquare` | $t \ge 3 \implies r^2 \ne 2 \cdot 2^t + 1$ |
| 9 | `sharp_dyadic` | $t \ge 3 \implies M(2^t) = 2^t$ |
| 10 | `sharp_four` | $M(4) = 8$ (sharpness of both $n \ge 8$ and $t \ge 3$) |
| 11 | `boundary_obstruction` | Explicit $5 \times 4$ packed frame with no row-switched Barba completion despite `HasBarba 4` |
| 12 | `design_realizes` | Brouwer's conference-matrix / affine-plane realisation at $n = 2q(q + 1)$ (formalised, not new), sharp for $q \ge 2$ whenever its hypotheses hold |
| 13 | `sharp_12` | Separate certified witness $M(12) = 13$ from the cyclic projective plane of order $3$; not an instance of `design_realizes` |
| 14–17 | `sharp_24`, `sharp_112`, `sharp_264`, `sharp_760` | Witnesses $M(n) = n + 1$ via `design_realizes` at $q \in \{3, 7, 11, 19\}$ |

## What Is Formalised vs. What Sits Outside Lean

Everything inside `Challenge.lean` and `Solution.lean` is proved in exact integer arithmetic with zero axioms. Four surrounding bridges are intentionally kept outside the Lean proofs and stated explicitly here:

- **Self-complementary binary codes.** Closing an $m \times n$ packed sign frame under negation yields $2m$ codewords in $\{0, 1\}^n$ with minimum Hamming distance $n/2 - 1$ (since $d_H(x, y) = (n - \langle x, y \rangle)/2$). Thus $2 M(n)$ matches the maximum size of a self-complementary binary code of length $n$ and minimum distance $n/2 - 1$ (context in Best–Brouwer–MacWilliams–Odlyzko–Sloane 1978). This coding-theoretic translation is not formalised as a separate Lean theorem.
- **Barba's real determinant inequality.** Barba (1933) introduced matrices satisfying $B B^\top = n I + J$ as maximisers of $|\det B|$ over $\{-1, +1\}^{(n+1) \times (n+1)}$ when $n \equiv 0 \pmod 4$. Here `IsBarbaMatrix` is defined directly by the integer Gram equation; the real determinant bound over $\mathbb{R}$ is not formalised.
- **Rational Krawtchouk LP and small-dimension censuses.** `verification/rigidity_tests.py` independently checks the two-point binary Krawtchouk linear program (in exact `fractions.Fraction` arithmetic across 14 widths up to $n = 1984$), the exhaustive $n = 4$ census (56 normalised codes, 48 unswitchable), the anchored $n = 8$ clique census (`[1, 91, 2835, 38745, 248850, 749070, 982170, 444630, 0]`, confirming no $9$-row frame), $n = 12$ separate row/column switching masks, and 11 adversarial mutations.
- **Extended Paley certificates ($q \le 127$).** Lean formally proves the five witnesses $q \in \{2, 3, 7, 11, 19\}$ ($n \in \{12, 24, 112, 264, 760\}$). Outside Lean, `verification/verify.py` replays exact integer certificates for all 16 primes $q \equiv 3 \pmod 4$ up to $127$ (through $n = 32512$, verifying all 2,909,868 row pairs explicitly through $q = 31$ and character/block/projective-difference invariants through $q = 127$) together with 389 mutation tests.

## Repository Layout

```text
Challenge.lean              Self-contained pure-Init specification (216 lines, 17 theorems)
Solution.lean               Public proof module exporting all 17 zero-axiom theorems
BarbaDyadic.lean            Root library re-exporting Defs, Bridge, CoreInit, and BarbaFrame
BarbaDyadic/
  Defs.lean                 Proof-free public definitions (token-identical to Challenge.lean)
  Bridge.lean               Constructive zero-axiom bridge to BarbaFrame + Sharp 4 8
  CoreInit/                 Zero-axiom Nat/Int arithmetic and normalised polynomial ring solver
  BarbaFrame/               19 modular proof files (Bound .. Results, Design, Examples)
verification/
  verify.py                 Independent stdlib exact-integer certificate replay & 389 mutations
  rigidity_tests.py         Exact-rational Krawtchouk LP, n=4/8 censuses, and 11 mutations
  certificate.json          Exact integer certificates for 16 primes q ≡ 3 (mod 4), q ≤ 127
scripts/check.sh            One-command end-to-end verification script
comparator.json             Palomar comparator configuration (0 axioms used; ["propext"] allowlist for Init bitwise primitives)
formalization.yaml          Palomar v0.4 metadata manifest
```

## Reproducing All Checks

Needs only `elan` (the toolchain is pinned to `leanprover/lean4:v4.36.0` by `lean-toolchain`) and `python3` (standard library only). No Mathlib or network download beyond Lean itself is required.

```bash
./scripts/check.sh
```

On memory-constrained hosts, run modules sequentially:

```bash
LAKE_SERIAL=1 ./scripts/check.sh
```

`scripts/check.sh` runs six stages: (1) `lake build` of `Challenge`, `Solution`, and `BarbaDyadic`; (2) source hygiene (no `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, or linter suppressions; every file begins with `module`; zero `set_option` in `Challenge.lean` and `Solution.lean`); (3) exact `Challenge.lean`/`Defs.lean` identity and exact kernel-level `Expr` + `levelParams` parity across every theorem in `comparator.json` and its transitive local definitions; (4) full-repository zero-axiom audit verifying literal `[]` axioms across every exported theorem and every internal declaration; (5) from-scratch kernel replay via `lake env leanchecker --fresh Solution`; and (6) both stdlib Python verification suites (`verification/verify.py` and `verification/rigidity_tests.py`).

## Automation and AI Disclosure

**Ahraz Arifuddin** chose the problem, directed the research and its scope, and reviewed the statements and results, and is the sole human author and maintainer. The original development, the mathematical arguments together with their Lean proofs, was produced in OpenAI Codex sessions (model `gpt-6.3-astra`) under his direction; we do not claim those arguments were supplied to Codex in finished form, and the logs do not separate discovery from formalisation more finely than that. Mistral Vibe ported the development to Lean v4.36.0 modules and built the Palomar package (`Challenge.lean`, the bridge layer, the strengthened `sharp_four` and `boundary_obstruction`, and the verification scripts). Gemini, through the Antigravity CLI, drafted repository descriptions and ran pre-submission audits. Claude Opus 5.5 drafted this revision's README and metadata text in response to the Palomar editorial review. Correctness rests on the Lean kernel and the independent checkers listed above, not on any of these systems.

## References & Provenance

- Guido Barba, *Intorno al teorema di Hadamard sui determinanti a valore massimo*, Giornale di Matematiche di Battaglini **71** (1933), 70–86.
- J. J. Sylvester, *Thoughts on inverse orthogonal matrices, simultaneous sign-successions, and tessellated pavements in two or more colours*, Philosophical Magazine (4) **34** (1867), 461–475.
- M. R. Best, A. E. Brouwer, F. J. MacWilliams, A. M. Odlyzko, and N. J. A. Sloane, *Bounds for binary codes of length less than 25*, IEEE Trans. Inform. Theory **24** (1978), no. 1, 81–93.
- A. E. Brouwer, *An infinite series of symmetric designs*, Mathematisch Centrum, Amsterdam, Report ZW 202/83 (1983).
- Development history in [`Foundation-0/ground0`](https://github.com/Foundation-0/ground0/tree/5c05b8c839034ac8ac48c2843845ef046f816356/theorems/barba-completion-dyadic-extremal) (initial commit `3c9ba35`, 2026-12-11; this branch preserves full git history in place while packaging the submission under `theorems/barba-completion-dyadic-extremal/`).

Released under the [Apache 2.0 License](LICENSE).
