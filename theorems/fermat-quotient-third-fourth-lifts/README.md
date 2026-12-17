<!-- SPDX-License-Identifier: Apache-2.0 -->
# Third and Fourth Fermat-Quotient Lifts for Every Odd Prime, and a Transient Third Factor at 3967

At step $2152$ the second digit of the prime $3967$ is $1409$ and the height-one correction is $2558$; they add to $3967$, so height one gains a factor of the prime that every later height loses. Asking whether such lifts come from the shape of the carries leads to a complete test. With larger steps even the indices that survive the first test can change with height, but **all surviving indices give the same reduced fraction**; once its denominator is fixed only a prefix of its multiples matters, and two more digits reduce to a quadratic congruence.

For an odd prime $p$, integers $s\ge3$, $h\ge1$ and $X=p^h$, the order is $v_p(\Delta(X))$ with

$$\Delta(X)=4-2\binom{X-1+s}s+\sum_{j=0}^p(-4)^{p-j}\binom pj\binom{2j}j\binom{p(X-1)+sj}{sj}.$$

**Originating public study (open):** [`Foundation-0/math0#156`](https://github.com/Foundation-0/math0/pull/156) at [`fa75d6b66a9debcad71a19a085ec4652fbf8e3fe`](https://github.com/Foundation-0/math0/commit/fa75d6b66a9debcad71a19a085ec4652fbf8e3fe) ([`studies/fermat-quotient-order34-lifts/`](https://github.com/Foundation-0/math0/tree/fa75d6b66a9debcad71a19a085ec4652fbf8e3fe/studies/fermat-quotient-order34-lifts)). It adds the two height corrections to the prefix test of `math0#145`, preserved in [`unit-charge-wells-and-disk-dimension-558`](../unit-charge-wells-and-disk-dimension-558/README.md).

**Status: PROVED** for all odd primes, $s\ge3$, $h\ge1$ (written proofs; exhaustive exact sweeps on stated ranges). **OPEN:** any density law in the prime, and whether further stable prefix fourth lifts exist.

## The classification

- **Order three.** $F_h=\Delta(p^h)/p$ reduces modulo $p^3$ to an explicit sum over the first hits, and the order is at least three iff $F_h/p\equiv0\pmod p$ on them.
- **Order four.** On third hits $\Delta/p^2\equiv A+Bz+pCz^2\pmod{p^2}$ with $z=z_0+py$, and the order is at least four iff $(A+Bz_0)/p+Cz_0^2+By\equiv0\pmod p$.
- **First stable height.** At fixed $s$ the height after which the order no longer changes is $h^*=1+\max(\{0\}\cup J)$, where, with $a$ the limiting order and $t$ the largest $p$-adic valuation among the positive digit coefficients $b_j$ of the step, $J$ collects the heights $i\in[1,a-1]\cup[\max(1,t-a+1),t+a-1]$ whose residue of $F_i$ modulo $p^a$ is zero or not divisible by $p^{a-1}$: at most $3a-2$ residues, however long the carry chain. When $s\ge p$ and $p$ does not divide the Fermat quotient $q=(2^{p-1}-1)/p$, $h^*$ is $1$ or $t+1$ according as $F_1\not\equiv0$ or $F_1\equiv0\pmod p$.

## The original range of steps

Among the 1,546,798 pairs with $3\le s\le p$ at the 668 odd primes through 5000, 2,119 pass the first test, and exactly four reach order three at any height.

| $p$ | $s$ | Order at $h=1$ | at $h=2$ | at every $h\ge3$ | First stable height |
|---|---|---|---|---|---|
| 7 | 4 | 3 | 3 | 3 | 1 |
| 17 | 10 | 2 | 3 | 4 | 3 |
| 29 | 8 | 2 | 3 | 3 | 2 |
| 3967 | 2152 | 3 | 2 | 2 | 2 |

So $(17,10)$ is the only prefix order-four hit, at $h\ge3$, and $(3967,2152)$ reaches three at $h=1$ only, its next digit being $493$. The 75,791 pairs through 1000 reproduce the 49 earlier hits, all 36 above 29 missing both second-digit targets.

## All steps, with arbitrarily many carries

For each odd prime through 1000 the study counts distinct step residues modulo $p^{h+1}$, $p^{h+2}$, $p^{h+3}$ and sums across primes; each class contains infinitely many steps.

| Height | Order $\ge2$ | Order $\ge3$ | Order $\ge4$ |
|---|---:|---:|---:|
| 1 | 23,274 | 252,027 | 62,515 |
| 2 | 23,274 | 251,440 | 23,415 |
| each $h\ge3$ | 23,274 | 251,440 | 633 |

For example $p=13$, $h=1$, $s\equiv424\pmod{13^4}$ gives order at least four, with equality at $424$. Restricting to $p\le s<p^2$ gives 47 third-order pairs at height one among 49,269,250, no fourth-order pair, and order one at later heights. No distribution law in the prime follows from these counts.

## Verification

Standard-library Python 3.11 or later, about twenty seconds. Each run recomputes the data and requires byte equality with `CERT.json`; only an explicit `--write` regenerates it. The product expansion is compared with ordinary binomials, stripped factorial tables and a separate interpolation of factorial blocks, 8,459 comparisons in all, with 15 negative controls killed.

```bash
cd theorems/fermat-quotient-third-fourth-lifts
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_fermat_quotient_lifts.py   # PASS 8459 comparisons, 15 mutations, sha256 c163a08b...
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `CERT.json` | `c163a08b35af53c8f2e703d2ea811ea579254b4985429f1cf47a71fd08268f41` |

Both shipped files are byte-identical to the `math0` study head above.
