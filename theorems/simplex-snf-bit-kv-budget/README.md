<!-- SPDX-License-Identifier: Apache-2.0 -->
# Weighted simplex counts, bit allocation, paged admission and Smith recovery

Requiring a specified number of recoverable bits imposes a lower bound on each independent block. Subtract those lower bounds and the feasible allocations are again the lattice points of a capped simplex.

**Originating public study (open)** [`Foundation-0/f0#97`](https://github.com/Foundation-0/f0/pull/97) at [`027dd5cd6e27057771287642f84b5a5f1ceef33b`](https://github.com/Foundation-0/f0/commit/027dd5cd6e27057771287642f84b5a5f1ceef33b) ([`studies/simplex-snf-bit-kv-budget/`](https://github.com/Foundation-0/f0/tree/027dd5cd6e27057771287642f84b5a5f1ceef33b/studies/simplex-snf-bit-kv-budget)). The arguments are in [`PROOFS.md`](https://github.com/Foundation-0/f0/blob/027dd5cd6e27057771287642f84b5a5f1ceef33b/studies/simplex-snf-bit-kv-budget/PROOFS.md).

## Counting and spending

Let $C_U(T)$ count $0\le a_i\le U_i$ integral with $w\cdot a\le T$, for positive integer weights and integer budget. Put $W=\sum_i w_i$, $d_S=\sum_{i\in S}w_i(U_i+1)$ and sum over subsets of finite caps. Inclusion-exclusion and the disjoint unit cells at feasible corners give

$$
V_U(t)=\frac{\sum_S(-1)^{\lvert S\rvert}(t-d_S)_+^n}{n!\prod_i w_i},
\qquad V_U(T+1)\le C_U(T)\le V_U(T+W).
$$

A strict cut uses $T-1$. At saturation the sharp unit-grid floor loss and ceiling excess are at most $W-1$. With largest adjacent menu gaps $g_i$, the bound becomes $\sum_i w_i g_i-1$ on the variable coordinates. For positive $c_i$ and loss $\sum_i c_i4^{-b_i}$, the discrete optimum divided by the optimum on the relaxed intervals lies in $[1,4^{\max_i g_i})$ with sharp supremum. Keeping the least loss for each attainable spend in a dynamic program respects the holes in a sparse menu.

With prompt length $p_i$, known nonnegative growth $d_i$ per tick, horizon $H$, page length $P$ and page price $s_i$, the binary admission weight is $s_i\lceil(p_i+Hd_i)/P\rceil$ when pages are neither shared nor released. At equal reward the cheapest affordable prefix maximises count. The fractional improvement is its slack divided by the next weight, strictly below one, or zero if all fit.

## Which bits survive?

Given consistent $Mx\bmod 2^L$ on unrestricted integer inputs and a full-column-rank Smith presentation $PMQ=\binom{\operatorname{diag}(s_i)}{0}$, set $r_i=(L-v_2(s_i))_+$. The collision lattice is $Q\operatorname{diag}(2^{r_i})\mathbb Z^n$. Thus the whole input is determined to $\min_i r_i$ bits and $Cx$ to $\min(L,\min_i(r_i+v_2(CQe_i)))$ bits, taking the least component valuation and $v_2(0)=\infty$. For independent blocks, positive targets $t_i$ require widths at least $\ell_i=t_i+v_2(s_{\max}(M_i))$. Ceilings $B$ leave $C_{B-\ell}(T-w\cdot\ell)$ feasible plans, zero if a ceiling is too low.

Forward range needs a separate calculation. For $k$ independent unsigned $b$-bit terms with aligned shifts $d_i\ge0$ and $f=\max_i d_i$, the exact width is the bit length of $(2^b-1)\sum_i2^{d_i}$, hence $b+f+g$ with $0\le g\le\lceil\log_2 k\rceil$. All maxima can occur together. This gives no general floating-point error or latency guarantee.

## Verification

Standard-library Python 3.12. The exact sweep covers 630 open/closed cases, 630 capped cases, 120 sparse menus, 3,000 matrices, 450 output tests, 375 carry tests and 100 joint tests. The certificate lists 19 rejections. The source mutation suite tests 12 substitutions. Allocation and admission measurements are synthetic. The verifier and certificate are byte-identical to the pinned study.

```bash
cd theorems/simplex-snf-bit-kv-budget
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_budget.py | cmp - CERT.json
done
python3 -I -B test_mutations.py
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`CERT.json`](CERT.json) | `24394e8ae51183c76e2c8ee5683a83784eadbef2dd53b54150d8457abc1918d9` |
