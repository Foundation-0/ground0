<!-- SPDX-License-Identifier: Apache-2.0 -->
# Two Quadratic Filters Give Three $p$-adic Digits per Depth for Bala Differences at $-4$

At step three and prime five with $m=n=1$ and $a=0$, the orders of the twice-filtered differences start $8,11,14,17$ from depth four. Change the step to eight and they become $4,5,6,7$. Both sequences follow from one calculation, once one keeps track of which fractional shifts survive the digit transfer. Write

$$V(N)=\sum_{k=0}^N\binom Nk(-4)^{N-k}\binom{2k}k\binom{mN+sk}{sk},\qquad \Delta_r=V(np^r)-V(np^{r-1}),\quad\Delta_0=0,$$

let $L$ shift back one depth, apply $Q_j=1-ap^jL+p^{2j+1}L^2$ for $j=1$ and then $j=2$, zeroing slots $0$ and $1$ after each, and put $G=Q_2Q_1\Delta$.

**Originating public study (open):** [`Foundation-0/math0#152`](https://github.com/Foundation-0/math0/pull/152) at [`8fd2dd61aaa482ebf8356cc44ce9d1ba8bb4138a`](https://github.com/Foundation-0/math0/commit/8fd2dd61aaa482ebf8356cc44ce9d1ba8bb4138a) ([`studies/q21_all_depth_padic_forcing/`](https://github.com/Foundation-0/math0/tree/8fd2dd61aaa482ebf8356cc44ce9d1ba8bb4138a/studies/q21_all_depth_padic_forcing)). The earlier `math0` study it builds on proved the conditional recurrence and checked finite ranges; the contribution here is the transfer through second order and its all-depth consequences.

**Status: PROVED** for all depths (written proofs); the finite sweeps are checks, never used as induction. No literature priority is claimed.

## The all-depth bound

> **Theorem.** Let $h=r+v_p(n)$. For every prime $p\ge5$, every integer $m$ and every $n\ge1$,
> $$v_p(G_r)\ge3h-4\quad(r\ge5),\qquad v_p(G_r)\ge8\quad(r=4),$$
> under any one of: step $s=3$ with $a=p+1-\#E(\mathbb F_p)$ for $y^2=x^3+1$; step $s=4$ with the trace of $y^2=x^3-x$; any $s\ge3$ dividing $p+1$ with $a=0$.

Both filter stages zero slots $0,1$; $G_2,G_3$ have orders at least $3$ and $5$. At $a=0$, $v_p(F_r)\ge\lfloor5r/2\rfloor-2$ from $r=2$. The uniform floor $3r-4$ is attained at every depth from four.

## Beyond the matched steps

- **Determinant filter.** For $3\le s\le p+1$, $p\ge5$, $p\nmid s$, with $g=\lfloor(s-1)/2\rfloor$ and $P(z)=\det(I-zM)$, the full pair $P(p^2L)P(pL)$ gives order at least $3r-4g$ for $r\ge4g$.
- **Arbitrary step.** For any $s\ge0$, odd $p$ and integer $a$, the raw differences from $r=1$ and $G$ from $r=2$ have sharp uniform floor $h$, decided by a carry-digit iff test; a fixed-parameter Newton test settles every order class. At $(p,s,m,n)=(5,12,1,1)$ **every integer trace fails** at all depths $4j+3$; at $(5,8,1,1)$, $a=0$, $G$ has order $r$ from depth two; at $p=2,3$ with step three, $G_4$ has order $7$.
- **Centre law.** For $m=0$ or $s=0$ and $c=v_p\binom{2n}n$: for $p\ge5$ the order is at least $3h+c$, with equality iff $\sum_{i=1}^{p-1}i^{-2}\not\equiv0\pmod{p^2}$, the Wolstenholme-type condition; for $p=2,3$ it is exactly $3h+c-1$.

## Verification

Standard-library Python, about two seconds. The verifier rewrites `Q21_FORCING_CERT.json` beside itself; the printed hash is the file hash. The certificate records 324 families at varying depths, the two exceptional rational differences, carry cycles and six rejected mutations, checked by direct integer sums, a separate modular ratio evaluation, and equality and strict improvement across a full Newton interpolation period: 5,913 checks.

```bash
cd theorems/bala-differences-all-depth-padic-forcing
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_q21_forcing.py   # PASS checks=5913 families=324 mutations=6, SHA256=0040809e...
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| `Q21_FORCING_CERT.json` | `0040809e2c8fb86c170250158d5aa758b5cf90cff07544e3af142250528d87e2` |

Both shipped files are byte-identical to the `math0` study head above.
