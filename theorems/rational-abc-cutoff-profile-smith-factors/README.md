<!-- SPDX-License-Identifier: Apache-2.0 -->
# The Rational abc Cutoff at $12j+59$, the Slope $129/11$, and the Smith Factors of a Binary Certificate

Keeping the factors inside the height until the last comparison, instead of treating the output of `HeightBound` as an input, moves the `RationalAbc` cutoff of the reading edition `1337isnot1337/alpoge-lean-deobfuscated` (commit `047631f8`) from $12j+62$ to a three-regime profile: for every integer $j\ge2$,

$$2B_j\le T_2\bigl(F(j)\bigr),\qquad F(j)=\min\Bigl\{12j+59,\ \tfrac{47}{4}j+67,\ \tfrac{129}{11}j+3\log_2j+53\Bigr\}.$$

Each integer intercept is least for its own profile, even without the factor $2$, with lower witnesses $j=10,142,2$ in that order; this time $j=10$ rules out $12j+58$ for the defining expression itself. The same jet that answers the degree budget of the two binary identities also explains which primes drop rank: its largest Smith factor is the exact denominator, and one can lose the rational witness at $2$ and still solve the same identity afresh modulo $8$.

**Originating public study (open):** [`Foundation-0/math0#154`](https://github.com/Foundation-0/math0/pull/154) at [`786f5881e83159d312d633764c6350be2750c538`](https://github.com/Foundation-0/math0/commit/786f5881e83159d312d633764c6350be2750c538) ([`studies/rational_abc_operator_peel/`](https://github.com/Foundation-0/math0/tree/786f5881e83159d312d633764c6350be2750c538/studies/rational_abc_operator_peel)). It follows `abu-aska`'s reading in [`Foundation-0/math0#147`](https://github.com/Foundation-0/math0/pull/147), which suggested checking the degree budget and the primes that cause a rank drop, and supersedes the $12j+62$ intercept preserved in [`rational-abc-cutoff-12j-plus-62`](../rational-abc-cutoff-12j-plus-62/README.md).

**Status:** the cutoff profile, the Smith-factor theorem, the geometric-tail constant and the dyadic-balance threshold are **PROVED** (written arguments, exact integer and rational checks); `LogGap(12,71)`, `LogGap(47/4,315/4)` and $c\le T_3(12n+83)\operatorname{rad}(abc)^{1+1/(n+1)}$ are **CONDITIONAL** on the same threshold implication the reading edition assumes. No compilation or kernel verification is claimed; novelty is relative to the two linked studies.

## The cutoff profile

The finite range $2\le j<704$ is checked by comparing integer cost bounds, raised to powers $1,4,11$, against the three budgets, without constructing a tower. For $j\ge704$ the edition's `height_bound` gives $\log_2B_j\le2^{54}j^2(j+300)n^3$, and $(1+300/j)(65/64)^3<7/4$, $3h\le129j/11-36/11$ and $7^{11}<2^{36}$ fit it under the curved profile, which lies below both lines in that tail. **The slope $129/11$ is sharp for this cutoff:** the lower cost alone gives $\log_2B_j\ge j^32^{129j/11-6}$, so no fixed intercept works at that slope and the coefficient $3$ of $\log_2j$ cannot be lowered. Reading either way, a line $Aj+C$ under $2B_j$ gives `LogGap(A, A+C)` in the convention of `LogGap.lean`, hence `LogGap(12,71)` and `LogGap(47/4,315/4)`, and $j=n+2$ gives the $12n+83$ tower.

## The Smith factors of a binary certificate

Write $F=(Y(X+Y))^g$, take a nonzero integral binary form $h$ of degree $\delta\le g$, $g<G\le2g$, and in the chart $X=1$ put $h(1,z)=z^tH(z)$, $H(0)\ne0$, $J=G-t$, $d=g-t$, $L=G-g$; $T_r$ is multiplication by $H$ on $\mathbb Z[z]/(z^r)$.

> **Theorem.** A rational solution of $F=hq+Y^Gu$ exists iff every coefficient above $2g-\delta$ in $z^d((1+z)^g/H\bmod z^L)$ vanishes, automatically when $\delta+G-t\le2g+1$. When it exists, the least integer clearing both cofactors is **the largest Smith factor of $T_L$**; the involution $(X,Y)\mapsto(-X,X+Y)$ gives the other chart and the joint denominator is the lcm. If $v=v_p(H(0))>0$, $f$ is the first unit coefficient and $p^v$ divides the earlier ones, the positive Smith valuations of $T_r$ are $v(1+\lfloor(r-1-i)/f\rfloor)$, $0\le i<\min(f,r)$: the denominator has order $v\lceil L/f\rceil$ at $p$, while the largest precision at which **some** solution exists modulo $p^e$ is $v\lfloor d/f\rfloor$.

For $h=2X+Y$, $g=3$, $G=5$ the chart denominators are $4$ and $1$, and the $Y$-chart identity is solvable modulo $8$ but not modulo $16$. The divisibility hypothesis matters: $H=4+2z+z^2$ has Smith factors $(2,8)$ at length two where the formula without it would give $(4,4)$.

## Three further exact constants

- **Roth and subspace intermediate cutoffs.** The same substitution in `EffectiveRoth/ExplicitCutoff.lean` and `EffectiveSubspace/BranchA1Helpers.lean` lowers the dyadic exponents from $2^{51}$ to $2^{49}$ and from $2^{85}$ to $2^{77}$; lower substitutions exceeding $2^{48}$ and $2^{76}$ show both are least on the stated domains.
- **Geometric tail in `Weights/Tail.lean`.** $\Pr(S>g)\le y^bC$ with $C=\prod_{k=2}^m\frac{1-y^{kp^k}}{1-y^{(k-1)p^k}}\le m$, and $C$ is the least uniform constant for fixed $m,p,y$.
- **Dyadic balance in `RationalAbc/Harmonic.lean`.** The hypothesis $t\ge1000$ can be replaced by $t\ge10$ in the balance itself, which fails at $t=9$, $h=10$; and $b=77$ is the least uniform integer coefficient (upper bound $76.993512$ at $t=10$, lower bound $77.021560$ at $t=9,h=10$). This says nothing about other uses of $t$.

## Verification

Python 3.11 or later, integers and rationals only, about a second. The verifier prints the canonical certificate to standard output. It records 35 named checks, nine of them rejections of corrupted certificates, wrong budgets or smaller constants, built on 1,772 chart instances, independent minors, 186 modular lattice comparisons and 588 tail thresholds.

```bash
cd theorems/rational-abc-cutoff-profile-smith-factors
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `CERT.json` | `62e82b37bd4afa7a7ee51e0034b90eecb1d6ed786c6ce96d46830b320d8b0912` |

Both shipped files are byte-identical to the `math0` study head above.
