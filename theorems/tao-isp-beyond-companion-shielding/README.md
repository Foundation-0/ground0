<!-- SPDX-License-Identifier: Apache-2.0 -->
# Beyond Companion Blocks in Tao's Finite Shielding Problem, and the $d=9$ Bracket

Which constraint does an optimal finite extension of Tao's cyclic chain actually spend dimension on? With arbitrary nonzero links the sharp leading constant is $2/4^M$, not $2$. Fixing every link still beats $2$. At $d=6$, $\varepsilon=1/2$ with exact anchors, the algebraic core needs $8$ slots, Tao's strong pair $11$ and the whole-row test of §15 needs $13$, while the closed scalar disk still costs $38$. At $d=9$ we bracket $554\le D^*(9)\le558$, the sequence of disk optima does not continue geometrically, and at fixed radius the scalar disk mass obeys $\varepsilon^{2M}W^*(M,\varepsilon)\to2/(1-\varepsilon^4)$.

**Originating public study (merged):** [`Foundation-0/math0#135`](https://github.com/Foundation-0/math0/pull/135), merged as [`6624e10a62a8ce61e1ad130e016aadf1047effa8`](https://github.com/Foundation-0/math0/commit/6624e10a62a8ce61e1ad130e016aadf1047effa8) ([`studies/tao-isp-fejer-riesz-companion/`](https://github.com/Foundation-0/math0/tree/6624e10a62a8ce61e1ad130e016aadf1047effa8/studies/tao-isp-fejer-riesz-companion), with the targets below in `beyond-companion/` and the fixed-radius limit in `DISK_LIMIT.md`). The source is §§14–15 of Terence Tao, *A motivated explanation of the negative solution to the invariant subspace problem* ([arXiv:2612.21477v1](https://arxiv.org/abs/2612.21477v1)).

Write $d$ for the truncation, $n$ for the number of middle slots, $D=n+2$, $M=\lfloor(d-1)/2\rfloor$, $B=2\varepsilon$ and $r=\varepsilon^{-2}$. The scope is uniform nilpotent contractions with a commuting cyclic $Y$.

## Target 1 · The sharp leading constant

With variable nonzero links,

$$\lim_{r\to\infty}\frac{D_{\min}-2}{r^M}=\frac{2}{4^M}.$$

The lower bound holds for arbitrary architectures through the trace column $2(q/2)^{2M}$, and balanced packets attain it. No smaller exponent than $M$ is possible. With every link fixed at $\varepsilon$, every constant $c>2/(3M)$ is attainable asymptotically through a shear determinant $(4-\alpha^2)^2-4h^2$; the best fixed-link constant is open. The certificate runs exact Gram tests on $20$ $(M,q)$ pairs with three rational constructions each.

## Target 2 · What is minimal at $d=6$, $\varepsilon=1/2$

With strict norm and exact first-row and last-column actions:

| Requirement | Minimum $D$ |
|---|---:|
| Simultaneous endpoint powers of §15 (whole rows) | **13** |
| Strong left/right pair, Definition 14.3 | **11** |
| Algebraic core only | **8** |
| Closed scalar disk | **38** |

At $D=12$ the uniquely forced pair $2/9,\ 424/567$ fails with Gram pivot $-34903/555660$. With approximate corners the minima drop to $5$, $4$ and $3$, but that is a different target.

**Correction carried in the study.** Tao's strong pair needs a chain gap of two, not three. Under exact anchors the gap is $R_+-L=d(D-2d+2)-1\equiv-1\pmod d$, so for $d\ge4$ both readings give $D\ge2d-1$ and no number moves; they would part only at $d=3$, where nothing is claimed. On the right shift for $d_0=2,\ldots,9$, a gap of three wrongly rejects exactly the $28$ pairs with $j=i+2$. After the flag was corrected the original certificate regenerated bit for bit.

## Target 3 · Odd $d$ in the closed disk

| $d$ | at $\varepsilon=1/2$ | just below $1/2$ |
|---|---:|---:|
| 3 | 10 | 12 |
| 5 | 38 | 38 |
| 7 | 146 | 146 |

At $d=7$ the $146$-point witness is rebuilt from moments and from the product polynomial, $144$ middle slots are verified, and $141$–$143$ are excluded by an integer cover that the cross-check re-ran but did not re-derive.

## The $d=9$ bracket

At $\varepsilon=1/2$ in the closed disk,

$$554\le D^*(9)\le558.$$

The lower end is the harmonic Toeplitz mass $W^*(4,1/2)=551.797866\ldots$, which forces $n\ge552$ and holds for complex nonsymmetric entries. The upper end is an exact $278$-node witness, $74+63$ circle pairs and four Schur–Cohn interior nodes. Whether $554$ through $557$ are attained is open; only search evidence exists and no integer cover was attempted. The same bracket holds strictly inside the disk: recomputing the four residual roots at $r=40001/10000$, radius $100/\sqrt{40001}$, keeps the upper witness. The middle counts $n^*=8,36,144$ followed by $[552,556]$ are not geometric: $4\times144=576$ and $9\cdot4^{M-1}$ both exceed the $556$-slot witness, and $W^*/4^M$ decreases while staying above $32/15$ through $M=10$.

## Holding the radius fixed

Let $M$ grow with $\varepsilon$ fixed. Multiplying the off-diagonal Kac–Murdock–Szegő matrix by $t^M$ leaves two geometric vectors, one from each end, and a remainder bounded in norm by $2t^M/(1-t)$. This gives

$$\lim_{M\to\infty}\varepsilon^{2M}W^*(M,\varepsilon)=\frac{2}{1-\varepsilon^4},\qquad0<\varepsilon<1,$$

with explicit bounds for each $M$, so $W^*(M,\varepsilon)\sim2r^M\cdot r^2/(r^2-1)$ at fixed $r>1$. The extra $16/15$ at $\varepsilon=1/2$ is the Perron vector's geometric tails, $\sum_i16^{-i}$. At $1/2$ the ratio $W^*/4^M$ rises from $2$ at $M=1$ and then decreases strictly from $M=2$ towards $32/15$; at $2/3$ it peaks one order later. The certificate holds $60$ exact brackets of width at most $2\cdot10^{-36}$ for $M=1,\ldots,20$ at $\varepsilon=1/3,1/2,2/3$.

## Scope

The general arguments are proofs on paper in the originating study. Exact arithmetic tests the finite witnesses, Gram pivots, Krylov rank tests and the grid. There is no Lean formalisation and no priority claim. The invariant subspace problem itself is untouched.

## Verification

Standard-library Python only. `verify_tao_beyond_companion.py` checks the SHA-256 of `PREREGISTRATION.md`, the test plan fixed before the witness search, and both verifiers rewrite their certificates beside themselves.

```bash
cd theorems/tao-isp-beyond-companion-shielding
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_tao_beyond_companion.py
  python3 $flags verify_tao_autopeel_crossfamily.py   # independent: imports nothing from the first
  python3 $flags verify_disk_limit.py                  # fixed-radius brackets and the d=9 quartic
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `TAO_BEYOND_COMPANION_CERT.json` | `75c4f8ffb2677df6467decd20e6f12a0d4edcfef6814fc9598bc76b891c61855` |
| `TAO_AUTOPEEL_CROSSFAMILY_CERT.json` | `3c2d6753c05c327a0c0afd13512af1ccca148967fe2ec11e15d87243fbaac0fe` |
| `DISK_LIMIT_CERT.json` | `a736219a33bd1cafc0369df0d52d8a827da0be82c41a7ac8880ffc4966e4a7ee` |

All seven files are byte-identical to the merged `math0` study above (its tree equals the reviewed head `d70fe594`), whose review update touched only the study README, a verifier not shipped here and its CI.
