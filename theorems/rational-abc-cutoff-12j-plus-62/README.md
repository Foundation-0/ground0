<!-- SPDX-License-Identifier: Apache-2.0 -->
# The Rational abc Cutoff at $12j+62$: `LogGap 12 75` and $T_3(12n+87)$

The standalone `RationalAbc` library in the reading edition `1337isnot1337/alpoge-lean-deobfuscated` (commit `047631f8`) proves, for every $j\ge2$, a cutoff $B_j\le T_2(12j+65)$ above which $(1-1/j)\log c<\log\operatorname{rad}(abc)$, and its `Cutoff.lean` records that the calculation reaches $12j+64$. Keeping the two heavy inputs `height_bound` and `instanceSize_bound` exactly as they are, the same cutoff satisfies

$$B_j\le T_2(12j+62)\qquad\text{for every } j\ge2,$$

so wherever this cutoff family is used the two results it serves become $c\le T_3(12n+87)\operatorname{rad}(abc)^{1+1/(n+1)}$ and `LogGap 12 75`, against $T_3(12n+90)$ and `LogGap 12 78` in the library. Through the height bound as stated, $12j+61$ is out of reach. The three units are bookkeeping, not new mathematics about abc; they are worth having because the bound is explicit and the library itself records its one unit of slack.

**Originating public study (open):** [`Foundation-0/math0#151`](https://github.com/Foundation-0/math0/pull/151) at [`474a8bd3d6400d4c0beb8e8932888f3eedcc505b`](https://github.com/Foundation-0/math0/commit/474a8bd3d6400d4c0beb8e8932888f3eedcc505b) ([`studies/rational-abc-cutoff-constant/`](https://github.com/Foundation-0/math0/tree/474a8bd3d6400d4c0beb8e8932888f3eedcc505b/studies/rational-abc-cutoff-constant)). This came out of reading `abu-aska`'s commentary in [`Foundation-0/math0#147`](https://github.com/Foundation-0/math0/pull/147), which fixes the single cutoff family first and points straight at the $12j+64$. The sharper three-regime profile at $12j+59$ that supersedes this intercept is in [`rational-abc-cutoff-profile-smith-factors`](../rational-abc-cutoff-profile-smith-factors/README.md).

**Status:** the cutoff bound $B_j\le T_2(12j+62)$ is **PROVED** by a written argument with exact integer checks; `LogGap 12 75` and the $T_3(12n+87)$ abc form are **CONDITIONAL** on exactly the named hypotheses the library already uses for `AbcInequality ∧ LogGap 12 78`. Nothing here is kernel-checked: the Lean change to `Cutoff.lean` was not built.

## Where the three units are

Write $q=\lfloor j/11\rfloor$, $h=4j-q-2$ and $n=2^h+1$. The height bound puts the cutoff below $2^E$ with $E=2^{28}j^2(j+300)n^2K$ for any $K$ with `explicitGrowth n m` $\le m^K$ whenever $m\ge2^{n^2}$. The library takes $K=2^{26}n$ and bounds $j^2(j+300)\le2^{15+3q}$ and $(2^h+1)^3\le2\cdot2^{3h}$ separately.

- **One unit from the cube.** Since $2^h\ge64$, $(2^h+1)^3\le(65/64)^3 2^{3h}$, and $65^3j^2(j+300)\le2^{33+3q}$ still holds. At the worst point of the first block, $j=10$, this reads $8{,}513{,}375{,}000\le8{,}589{,}934{,}592$, and block maxima grow by less than a factor of eight because $8f(q)-f(q+1)$, $f(q)=(11q+10)^2(11q+310)$, has positive coefficients $106439,401247,275517,9317$. With the library's $K$ this gives $12j+63$.
- **Two units from the growth exponent.** The library shows $(100m^3)^{200}3^{100n^2}\le m^{801}$; for $m\ge2^{n^2}$ and $n\ge65$ it is already at most $m^{759}$, and $758$ is not admissible at $n=65$. Taking $K=530\cdot759\cdot g(n)$, with $g$ the library's `growthParameter`, puts $E$ under $2^{12j+62}$ for every $j\ge2$.
- **Why not 61.** Every admissible $K$ satisfies $n^2K\ge530\,g(n)\log_2(100^{200}2^{600n^2}3^{100n^2})$; with $3^{100000}>2^{158496}$ this puts $E$ above $1.9\cdot2^{181}$ at $j=10$. Going lower means reopening `height_bound`.

`logGap_of_bounded_cutoffs` turns a cutoff below $T_2(Aj+C)$ into `LogGap A (A+C+1)`, here $75$, and `abc_of_log_radical_bound` at $j=n+2$ gives $12(n+2)+62+1=12n+87$.

## Two smaller checks

- **`decompose_with_Y` is one unit conservative.** For $(Y(X+Y))^{G'}=h\,q_1+Y^Gq_2$ with $h$ homogeneous of degree $\delta\le G'$, the condition $\delta+G\le2G'+1$ suffices and is sharp: for $h=X^\delta$ the monomial $X^{\delta-1}Y^{2G'-\delta+1}$ is unreachable at $\delta+G=2G'+2$. Exact linear algebra over $\mathbb Q$ on 560 instances. No downstream constant depends on it.
- **The Witt prime shift, independently.** Building the Witt addition polynomials from ghost components, the identity $D_{i,s}^p\equiv D_{i+1,s}\pmod p$ holds in all 200 cases tried ($p=2,3,5$); over $\mathbb Z$ it fails with a defect of $p$-adic valuation exactly one, and with ordinary addition the $p$-th power vanishes mod $p$. The carries turn a nilpotent power into a shift of level.

## Verification

Standard-library Python, under a second per run. The verifier rewrites `CERT.json` byte for byte: 53 named checks and 7 deliberately broken claims, each rejected (the cutoff at $12j+61$ with the sharper $K$, at $12j+62$ with the library's $K$, growth exponent 758, the binary-form condition at $+2$, a skipped Witt level, a power below $p$, the block bound at $2^{14}$).

```bash
cd theorems/rational-abc-cutoff-12j-plus-62
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_study.py   # all_checks_passed true, 53/53, mutants 7/7, payload_sha256 f3a9b13d...
  sha256sum -c SHA256SUMS
done
```

| Certificate | File SHA-256 | Printed payload SHA-256 |
|---|---|---|
| `CERT.json` | `c63e188d1d1c0aae846896f39eaeabf2bf8b64b8239f06333f9f540e26f0fc33` | `f3a9b13d717297443e80f213e4c336cf7134051d493eaef67082dee2148e6815` |

Both shipped files are byte-identical to the `math0` study head above.
