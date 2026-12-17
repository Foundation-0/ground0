<!-- SPDX-License-Identifier: Apache-2.0 -->
# Marked Descents in Self-Avoiding Walks, the First Joint Pair Round on Selector Cycles, and 121 Negative Six-Sets

A self-avoiding walk that keeps a line of equally timed observations does not have to pay for a straight line: once it returns to the right column at the right time modulo $N$ it has kept the mark, and can spend the steps in between elsewhere. That gives a strict improvement for every fixed spacing. On signed selector cycles ordinary joint pair refinement first separates the two signings at round $1+\lceil\log_2G\rceil$, and four coordinates recover the extra round. A five-regular digraph on 16 vertices has at least **121** negative six-sets for the specified score.

**Originating public study (merged):** [`Foundation-0/math0#143`](https://github.com/Foundation-0/math0/pull/143), merged as [`ce94eac9553cc4e7e2f1be41cf1e3f7ae1f45282`](https://github.com/Foundation-0/math0/commit/ce94eac9553cc4e7e2f1be41cf1e3f7ae1f45282) ([`studies/selectors-walks-majority/`](https://github.com/Foundation-0/math0/tree/ce94eac9553cc4e7e2f1be41cf1e3f7ae1f45282/studies/selectors-walks-majority)). It builds on `1337isnot1337/solved-conjectures`: the research snapshot at `46e23f648c7490c3a3cc8195a608437a1a4421e0` supplies the selector construction, the sharp cycle threshold, the shallow obstruction, the marble walk, the switch shapes and the known small-spacing rates, and pull request 2490 there at `6bd2d3e4b0725217198f046975dbc5c631ce8cfb` supplies the score, the marked criterion for ordinary colours and the paired multipliers. The paired data ship unmodified as [`regular-paired.txt`](regular-paired.txt) under their original [MIT licence](PAIRED-LICENSE.txt).

## Which parts of a walk have to be straight?

Let $\mu$ be the square-lattice connective constant, $\lambda=1/(\mu^{2N}-1)$ and $\rho=(1+\sqrt{1+4\lambda})/2$. Mark times $N,2N,\ldots,kN$ on a uniformly chosen completed walk and let $M$ be the largest number of marks on one line. For positive $b,d$,

$$d+Nb\log(\mu/\rho)<1\ \Longrightarrow\ \Pr\big(M\le\lfloor b\log k\rfloor\big)\le\exp(-k^d)\ \text{eventually}.$$

The injection and its inverse use a common length for counting; a fixed number of misses gives a rational series, and the third-moment bound is attained on two consecutive integers. Under the stated window hypotheses the switching constant falls from $1003$ through $17/800$ to $81/4000$: checking $q=20,\ldots,99$ by squaring with positive sides and bounding $q\ge100$ by $a\le(q+17)/(16q)\le1/11$, while at $q=19$ even the packing estimate fails. No pattern frequency is estimated.

## When the signs become visible

On the middle layers with even $h\ge4$, $t=2h$ or $2h+1$ and $g=h+1$, a restricted selector has a depth-two witness of order at most $g(1+h(t-h+1))$ with exactly $g$ deep positions. From $(V,p)$ to $(U,1)$ the unit-cost Bellman solution for $t=2h+s$, any $s\ge0$, is

$$\text{cost}=1-p+\min_{j\ge0}\big(2j+\max(0,a-js)\big),\qquad a=d\ (p=1),\ a=h-d\ (p=0),$$

with $d=h-|U\cap V|$. Ordinary joint pair refinement first distinguishes at round $1+\lceil\log_2G\rceil$, with $G=h$ or $h+1$ according to the layer, and round $\lceil\log_2G\rceil$ still agrees, powers of two included. Joint $k$-tuples give the upper round $2+\max(0,\lceil\log_2(G/k)\rceil)$, so four coordinates already separate at $\lceil\log_2G\rceil$. No general $k$-tuple lower bound follows.

## How many six-sets must be negative?

For degree five and order 16 a good row costs 33, good centres group into blocks with their four overlap-five partners, and three disjoint blocks are impossible, so there are at most ten good centres. Looking at the fifth neighbour of a cheap row raises the remaining row costs to at least 165, so the total cost is at least $1320$ in every case, giving $\sum W\le-1083$ and

$$\#\{\text{negative six-sets}\}\ \ge\ \lceil1083/9\rceil=121,$$

up from 117. In the conditional paired estimate at threshold 39 the rescue ratio is strictly decreasing for $1\le t\le41$, taking the values $26/15$, $\mathbf{1579/925}$, $311/185$ at $39,40,41$; the resulting factor $g_3\ge1+H(40)(g_1-1)$ is sharp given only monotonicity and the 40-rescuer cap. For $R=(10263,10264,10268)/10000$ the paired ceilings in trillionths are $2294283941812$, $2296174966058$ and $2303743113843$, computed from the pinned dual.

## Scope

These are written arguments and exact finite checks. The checks exercise the formulas on specified ranges and replay the paired coefficients; they do not exhaust all host graphs, construct the general walk automaton, verify the limiting estimates by computation, settle the optimality of 121 or of the paired prices, or establish priority.

## Verification

Standard-library Python only, Python 3.11 or later, no download. The verifier prints the certificate on standard output and records its own SHA-256 inside it. It enumerates all 20,034 short rectangle words in its stated loops, reconstructs 343 simultaneous edits, and checks the paired dual data by digest before using them.

```bash
cd theorems/marked-walks-joint-pair-rounds-negative-six-sets
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
sha256sum -c SHA256SUMS
```

`certificate.json` SHA-256: `289e44fef9db7d77535d24800acc7f2c65ad60c01295fe52c5f79e29230918e6`. All four files are byte-identical to the merged `math0` study above (its tree equals the reviewed head `89f06bea`).
