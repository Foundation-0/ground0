<!-- SPDX-License-Identifier: Apache-2.0 -->
# Which Extra Distance Lowers a Packing? Gap Cutoffs, Permanental Gains and Sharp Grid Covers

A set avoiding the differences $1,3,4$ can occupy two sites in every seven. Forbid $7t$ as well and the best density drops to $2t/(7t+1)$, and moving the new distance two places in either direction gives precisely the same answer, even with all three forbidden at once: one extra unit in the last gap of a periodic packing pays for every restriction. The same consecutive-block count settles the last exceptional winding at every gap, and on the matrix side the second permanental compound gains a variance term with coefficient at least $7/20$.

Joint work by **Cinna Davis and Ahraz Arifuddin**.

**Originating public study (open):** [`Foundation-0/math0#146`](https://github.com/Foundation-0/math0/pull/146) at [`8b03e899436329a439f53b7044d08624fbbccdf6`](https://github.com/Foundation-0/math0/commit/8b03e899436329a439f53b7044d08624fbbccdf6) ([`studies/joint-1337-portfolio-unlocks/`](https://github.com/Foundation-0/math0/tree/8b03e899436329a439f53b7044d08624fbbccdf6/studies/joint-1337-portfolio-unlocks)). It builds on `1337isnot1337/solved-conjectures` at main `dadaaae8c4a91f953740c790566281c5850c27d4` and research `31b04f4f4be3e6b5796200fa24d802bc22fbe113`: the three-difference theorem and gap tables, the nonmixed interval counts, the subpermanent sum and degree-two transfer, and the weighted Saxton–Yu and Boolean cover theorems. N0 marks those inputs, classical bounds and numerical controls; N1 marks deductions relative to them. Priority in the wider literature remains open.

## Three distances with an arbitrary gap

Write $\mu(D)$ for the supremum of upper densities of integer sets avoiding the differences in $D$, and $E=1-2\mu(\{1,k,k+s\})$. Two neighbours of $(k-1)w/(s+2)$ per winding $w$ suffice at every gap: $E=\min_{w\le(s+2)e_{w_0}}e_w$. Call $k$ exceptional when $E<e_{w_0}$. The largest exception is

| Gap | Largest exception $K(s)$ |
|---|---|
| $s=2m$ | $\max(0,\,m(m-(m\bmod2))-2)$ |
| $s=1,3,5$ | $0$ |
| $s=6a+1\ge7$ | $s(a-1)+2$ |
| $s=6a+3$ or $6a+5$, $a\ge1$ | $sa-2$ |

and at gap $2m$ the exceptions are exactly $k=2mj+r$ with $0\le j<\lfloor m/2\rfloor$ and $r=2,4,\ldots,2m-2$, so there are $(m-1)\lfloor m/2\rfloor$ of them. At odd gaps the unique winning winding can be arbitrarily late.

## Forbidding a multiple of an optimal period

If every occupied site starts a $p$-block with at most $h$ sites or a $q$-block with at most $c$, and $c/q<h/p$, then for every $t\ge1$

$$\mu(D\cup\{tp\})\le\max\left\{\frac{th}{tp+1},\ \frac{th+c}{tp+q}\right\}<\frac hp.$$

At $a=3$, $b=k=m=1$ the pairs are $(7,2),(5,1)$, and for every nonempty $H\subseteq\{7t-2,7t,7t+2\}$

$$\mu(\{1,3,4\}\cup H)=\frac{2t}{7t+1},$$

attained by $7j,7j+2$ modulo $7t+1$. This settles every single extra distance for $\{1,3,4\}$: $d=2$ gives $1/5$, and every $d$ outside the three classes keeps $2/7$. With a forced empty successor the finite interval theorem gives

$$\frac{33}{107}\ \le\ \mu(\{1,50,57,58\})\ \le\ \frac{287}{920}.$$

## The second permanental compound

For a doubly stochastic $A$ of order $n\ge3$, $J=\mathbf1\mathbf1^\top/n$, Malek's transform $T=J-(A-J)/(n-1)$, $\ell=1/(n-1)$, $N=\binom n2$, $R=\|A-J\|_F^2$ and $V$ the population variance of the row and column sums of $P(A)$,

$$\|P(A)\|_2-\|P(T)\|_2\ \ge\ \frac{(1-\ell^2)R}{2N}+\Big(\frac12-\frac{\ell^4}{1-1/n-\ell}\Big)V.$$

The coefficient of $R$ is sharp, with equality (variance term omitted) exactly when $AA^\top=J+\lambda(I-J)$. Reflected contractions $T_t=J-t(A-J)$, $0\le t\le1/2$, raise the variance coefficient to **at least $7/20$** throughout, against the former $1/8$ at order three. An order-three directed example has Perron difference at most $3/28$, below the sharp norm term $1/8$.

## Labelled permanents and unequal grids

Under the weighted Saxton–Yu hypothesis with slack $c$, the polynomial $\prod L_i^{a_i}$ keeps degree $D$ after grid reduction, so the Alon–Füredi bound counts the missed points, and the nonzero labelled maximal permanents number at least $\max\{c+1,\lceil\binom Bc/\binom{B-D}c\rceil\}$. For two rows this is sharp:

$$M\ \ge\ \left\lfloor (c+2)^2/4\right\rfloor .$$

A mixed cover needs at least $\max(\lceil B/2\rceil+1,\,1+\max_jb_j)$ members. Affine permutations of $n=2^a$ or $3\cdot2^a$ levels by Boolean bits, combined through one summed residual, attain $\lceil B/2\rceil+1$; one ternary–Boolean factor with $k$ size-two factors gives the sharp cover of size $k+3$ on the $3\times2^{2k+1}$ grid.

## Scope

The general arguments are written proofs in the originating study and take the linked three-distance, nonmixed and weighted nonvanishing results as inputs; the verifiers are finite controls. Optimality questions beyond the stated sharp cases, and simple Perron monotonicity in general, remain open.

## Verification

Standard-library Python only, Python 3.11 or later. The first verifier writes `PORTFOLIO_1337_UNLOCKS_CERT.json` and records its own SHA-256 inside it; its controls include 6,483 rotation comparisons, 199 doubly stochastic matrices, 27,136 coefficient identities and an independent check of 35 facets from public numerical witnesses (`1337isnot1337/solved-conjectures` pull request 2566) under the [upstream licence](UPSTREAM_LICENSE.txt). The second recomputes `GAPS_PERMANENTS_GRIDS_CERT.json`, writing it if absent and requiring byte equality if present: 22,260 even-gap pairs, 1,688 full parity rectangles, 84 forbidden sumsets, 328 matrix and reflection choices and 19,116 column multisets.

```bash
cd theorems/three-distance-gaps-permanental-compounds-grid-covers
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_1337_portfolio_unlocks.py   # PASS c859c21d...
  python3 $flags verify_gaps_permanents_grids.py    # PASS 7e44af4d...
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `PORTFOLIO_1337_UNLOCKS_CERT.json` | `c859c21d290eca6bbd0a5c824af3c59fc546fa6214f5e7f21cb09ba559614329` |
| `GAPS_PERMANENTS_GRIDS_CERT.json` | `7e44af4d45ffedf70158a52eaee4f8a866575c3e4c67d077d4a737ea950f7b5a` |

Both certificates, `verify_1337_portfolio_unlocks.py` and `UPSTREAM_LICENSE.txt` are byte-identical to the `math0` study head above. The second verifier and its certificate carry descriptive file names here; the verifier differs from its upstream copy only in the certificate file name on one line, and the certificate bytes are unchanged.
