<!-- SPDX-License-Identifier: Apache-2.0 -->
# Loop dropout, eigenbasis mismatch and integer water filling

At drop probability $1/2$ a scalar loop can multiply its mean by $-1/2$ and its second moment by $5/2$ at every step. The mean alone would suggest decay.

**Originating public study (open)** [`Foundation-0/f0#101`](https://github.com/Foundation-0/f0/pull/101) at [`829f931dbdff9772e478c37d5fa1d6341e80cd41`](https://github.com/Foundation-0/f0/commit/829f931dbdff9772e478c37d5fa1d6341e80cd41). The [proofs](https://github.com/Foundation-0/f0/blob/829f931dbdff9772e478c37d5fa1d6341e80cd41/experiments/neurips26_exact_operator_audits/PROOFS.md) give the general bounds. The [paired experiment](https://github.com/Foundation-0/f0/tree/829f931dbdff9772e478c37d5fa1d6341e80cd41/experiments/neurips26_exact_operator_audits) uses synthetic inputs.

## How much dropout can a stored loop tolerate?

Fix $X=\alpha(W+\Delta W)$ throughout the loop. With independent Bernoulli masks $\xi_t$ of mean $q=1-p>0$, let $h_{t+1}=(I+\xi_t X/q)h_t$. The mean evolves by $A=I+X$ and $S_t=\mathbb E[h_th_t^\top]$ obeys

$$
S_{t+1}=AS_tA^\top+(p/q)XS_tX^\top .
$$

Triangularising $X$ reduces the spectral radius of this second-moment map to $\max_{z\in\sigma(X)}(1+2\Re z+|z|^2/q)$ because Cauchy–Schwarz bounds every cross moment by the largest diagonal one. For $\rho(A)<1$ there is strict decay for every start iff

$$
p<p_{\max}=1-\max_{z\in\sigma(X)}\frac{|z|^2}{-2\Re z}.
$$

The scalar $X=-3/2$ reaches equality at $p=1/4$. For symmetric $\alpha W$ with eigenvalues $-a_i$ and fixed errors $\|\Delta W\|_2\le\varepsilon$, put $r=|\alpha|\varepsilon$. If $r<\min a_i$ and $\max a_i+r<2$, the robust threshold is $1-(\max a_i+r)/2$.

Given $\|I+X\|_2\le1-\eta$ with $0<\eta<1$, the largest scale up to $1/q$ guaranteed to retain half that margin on execution is $\min(1/q,(2-\eta/2)/(2-\eta))$. The scalar extremum $I+X=-(1-\eta)I$ attains the bound. Clamping changes the mean when active. In the synthetic panel it kept all 540 cases strictly stable, though unscaled skips gave lower average squared error in each of the nine format and drop-rate groups.

## When does rotation introduce a negative direction?

In an eigenbasis, symmetric nearest storage preserves positive semidefiniteness of a covariance. Strict positivity requires every eigenvalue to clear the first midpoint when a tie rounds to zero. For eigenvalues $L>l>0$ rotated by $\delta$, put $u=\sin^2\delta$, $a=L-(L-l)u$, $d=l+(L-l)u$ and $b=(L-l)\sqrt{u(1-u)}$. With common-scale entrywise rounding $R$, strict positivity fails iff $R(b)^2\ge R(a)R(d)$. Strict inequality gives a negative direction.

For peak-scaled INT2 with $(L,l)=(1,1/16)$ the aligned pair is already singular. The off-diagonal rounds up just above $|\tan\delta|=15-\sqrt{209}$, giving a negative determinant. For unit-scale FP4 E2M1 with $(6,1/2)$, the determinant changes from positive to negative just above $(11-\sqrt{21})/10$ on the interval $[3/5,2/3]$.

Across 60 matrices the eigenbasis preserved semidefiniteness in both formats. Only 1 INT2 and 33 FP4 matrices remained positive definite, compared with 40 and 39 under the finite Haar approximation. The sampled frames are exactly orthogonal. For independent coordinate errors of radii $b_{ik}$ the sharp loss of pairwise margin after rotation $U$ is $\sum_k |(Ux)_k|(b_{ik}+b_{jk})$. Seeded signed Walsh reduced the flat channel peak in all 60 trials and enlarged this box relative to identity in 50 positive-channel trials.

## What does the last upgrade displace?

Minimise $F(b)=\sum_i c_i4^{-b_i}$ with $c_i>0$, positive integer weights $w_i$, finite integer menus and budget $T$ between the minimum and maximum spends. Continuous water filling clips $\log_4(c_i/(w_i\mu))$ to the menu endpoints with price $\mu$ chosen to exhaust $T$. For largest adjacent gaps $g_i$ and $g=\max g_i>0$, rounding down leaves at most $\sum_i w_i g_i-1$ unspent. Nearest rounding, when feasible, costs at most $2^g$ times optimal loss.

The exact programme keeps the least loss at each spend, extending a prefix of spend $t-w_i b$ by each allowed width $b$ and taking the best final spend $t\le T$. Starting from the floors and repeatedly choosing the affordable upgrade with the largest gain per unit cost gives a loss ratio strictly below $4^g$. The following family approaches the bound as the menu grows. For $h=kg$, $n=16\cdot4^h+1$, weights $(n,1)$, coefficients $(1,1/16)$, menu $4,4+g,\ldots,4+h+g$ and budget $n(4+g)+4+h$, the ratio is

$$
\frac{(n-1)4^g+1}{n-1+4^g}\longrightarrow4^g.
$$

On the fixed menu $2,3,4,8$ with weights $(17,1)$ and budget 140 the cheaper upgrade leaves $(4,8)$ where $(8,4)$ is optimal, a loss ratio of $4097/272$. Nearest overspent in 198 of 960 ranked trials and 213 of 960 shuffled trials. The programme stayed within budget on all 1,920.

## Verification

The scripts and certificate match the pinned study. The 20 seeds at widths 8, 16 and 32 yield 60 paired records. [The control suite](attack.py) checks 27 invalid inputs, 51 guard sites and 18 source mutations. Use standard-library Python 3.12.

```bash
cd theorems/neurips26-exact-operator-audits
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error" "-I -O -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
  python3 $flags attack.py
  python3 $flags report.py
done
```

| Certificate | SHA-256 |
|---|---|
| [`certificate.json`](certificate.json) | `983d9eee47e5bbceb3826eb7edefbbfbd474ee951f289938edc5abc57def6583` |
