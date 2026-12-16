<!-- SPDX-License-Identifier: Apache-2.0 -->
# Connected Swaps Reset in $n(n+1)/2-2$ Steps, and the Pair-LP Wall for Trifference

On a path of transpositions with one end merge, the reset threshold is exactly $n(n+1)/2-2$ for every $n$: half of Černý's quadratic term, because each round moves one token and merges once instead of turning the whole cycle. For any connected transposition graph with an idempotent merge along an edge, the threshold is $n-2$ plus the transmission of the source vertex. For trifferent codes, the Delsarte LP together with the averaged box constraint admits a feasible point of size $\sim(3/2)^n$, so no certificate built from those constraints alone can do better.

**Originating public study (open):** [`Foundation-0/math0#139`](https://github.com/Foundation-0/math0/pull/139) at [`759b5eae9a22080d752d538b56087e26b9934887`](https://github.com/Foundation-0/math0/commit/759b5eae9a22080d752d538b56087e26b9934887) ([`studies/cerny-connected-swap-and-trifference-lp/`](https://github.com/Foundation-0/math0/tree/759b5eae9a22080d752d538b56087e26b9934887/studies/cerny-connected-swap-and-trifference-lp)). The starting point is two results posted in `1337isnot1337/solved-conjectures` (`results/cerny-two-positions`, the bound $(n-1)^2$ for a minimal connected family of transpositions and directed 3-cycles with one singular letter, and `results/trifference`, fourth-moment constants $9$ and $5$). We found no gap in either proof; the originating study links both at pinned commits. The $28/9$ one-step majorant is certified in [`carry-walls-disphenoid-thresholds-unit-pentagons`](../carry-walls-disphenoid-thresholds-unit-pentagons/README.md).

## Connected swaps

States are $Q=\{0,\ldots,n-1\}$, letters act on the right, and a word resets $S$ when $|S\cdot w|=1$. Let $s_j=(j\ j{+}1)$ and let $c$ be the idempotent $0\mapsto1$.

> **Theorem A.** For nonempty $S\subseteq Q$ put $\Phi(S)=0$ if $|S|=1$ and $\Phi(S)=|S|-2+\sum_{x\in S}x$ otherwise. With letters $s_0,\ldots,s_{n-2},c$ the shortest word resetting $S$ has length exactly $\Phi(S)$, so the reset threshold is $n(n+1)/2-2$ for every $n\ge2$.

Every letter lowers $\Phi$ by at most one, and from any non-singleton some letter lowers it by exactly one. The greedy word $c\cdot\prod_{r=1}^{n-2}(s_0s_rs_{r-1}\cdots s_1c)$ has $n-1$ merges and $n(n-1)/2-1$ swaps. The gap to $(n-1)^2$ is exactly $(n-2)(n-3)/2$.

> **Theorem B.** Let $G$ be connected on $Q$, with letters the transpositions along its edges and an idempotent $c:u\mapsto w$ for one edge $uw$. The reset threshold is exactly $n-2+\sigma(u)$, where $\sigma(u)=\sum_xd_G(x,u)$. Hence it is at most $n(n+1)/2-2$, with equality only when $G$ is a path and $u$ an end.

On trees $\sigma(u)$ is the vertex's share of the Wiener index; a star merged from its centre gives the minimum $2n-3$. The depth-two addendum extends this to any target $w\ne u$: the exact threshold is $n-1+\sigma(u)-d(u,w)$, with an exact distance on every nonempty subset.

| $n$ | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|
| maximum reset threshold over the class | 4 | 8 | 13 | 19 | 26 |
| $n(n+1)/2-2$ | 4 | 8 | 13 | 19 | 26 |
| $(n-1)^2$ | 4 | 9 | 16 | 25 | 36 |
| singular letters searched | all | all | all | rank $n-1$ | rank $n-1$ |

At $n=7$ that is $649{,}369$ labelled families in $210$ orbits, all synchronising, with the $18$ extremal pairs on four families: the path and three that replace part of it with 3-cycles. Every singular letter on the seven-state transposition trees ($9{,}003{,}533$ cases) also gives maximum $26$. The class maximum $n(n+1)/2-2$ in general remains a conjecture. A single directed cycle $(0\,1\,2)$ with the merge $0\mapsto1$ takes four letters where the clique argument predicts three.

**Prior work.** With a letter of rank $n-1$ the transition monoid is the full transformation monoid. For that class Gonze, Gusev, Gerencsér, Jungers and Volkov ([arXiv:1704.04047](https://arxiv.org/abs/1704.04047)) prove $2n^2-6n+5$ and show that $n(n-1)/2$ is attained. Zhu (FSTTCS 2024) and Ananichev, Gusev and Volkov ([arXiv:1302.5793](https://arxiv.org/abs/1302.5793)) treat related classes. A short search found neither theorem stated, but it was not exhaustive and these may be folklore. Novelty is **not certified**.

## Trifference: what the fourth moment can and cannot move

With $\rho=(1-t)/(1+t)$, the row lemma $\sum_{y\ne x}\rho^{d(x,y)}\le2\rho$ is sharp for $\rho\le1/2$. The constants sharpen as follows, all at the same exponential rate.

| Step | Constant | Where |
|---|---|---|
| Upstream fourth moment | $9$ | starting point |
| Row lemma, $n\to\infty$ at $t=1/2$ | $10/3+o(1)$ | this dossier |
| One-step majorant, $2(1+r_4)$ at $\rho=1/3$ | $28/9$ | [carry-walls dossier](../carry-walls-disphenoid-thresholds-unit-pentagons/README.md) |
| Sharp uniform constant at $t=1/2$, attained on the line of length one | $55/18$ | depth-two addendum |
| Asymptotic, scalar recurrence | $3+o(1)$ | carry-walls dossier |
| Asymptotic, projected component sizes | $5/2+o(1)$ (upper estimate) | depth-two addendum |
| Signed triple sums | $5\to219/50$ | this dossier |

**The pair-LP wall.** Put $M=1+(3^n-1)/(2^n-1)$, $A_0=1$ and $A_i=(M-1)\binom ni2^i/(3^n-1)$. Krawtchouk orthogonality $\sum_i\binom ni2^iK_k(i)=3^n[k=0]$ makes every positive-degree Delsarte inequality slack for $n\ge2$, and the averaged box constraint $\sum_{i\ge1}A_i2^{-i}$ equals exactly $1$. The LP optima for $n=3,\ldots,6$ are $6,9,63/5,423/23$ against maximum trifferent sizes $6,9,10,13$. An exponential gain needs an extra constraint. A sixth moment through a Sidon step needs the $B_3$ property, which the maximum length-3 code $\{000,011,102,121,212,220\}$ violates. Stronger asymptotic bounds for trifferent codes exist; this concerns the structure of the fourth-moment argument, not the record.

## Scope

Theorems A and B and the depth-two formulas are proved on paper. Theorem A is checked on every subset for $n\le14$ and by the explicit word for $n\le60$; Theorem B on every labelled tree for $n\le6$ and every labelled connected graph for $n\le5$; the pair-LP wall for $n\le16$. The $n=7$ search (`exhaustive_n7.py`, about eight minutes) stays in the originating study and outside both certificates.

`BellmanCore.lean` is an abstract shortest-word induction (`lower`, `attain`, `shortest`) importing only `Init`; the originating study reports empty axiom lists. **It was not compiled for this dossier** (status `uncompiled_source`) and is not built by the `packages/` Lean CI.

## Verification

Standard-library Python only. Each verifier rewrites its certificate beside itself byte for byte; the printed `CERT_SHA256` is the hash of the canonical payload, and the file hashes are below.

```bash
cd theorems/cerny-connected-swap-and-trifference-lp
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_cerny_trifference.py   # CHECKS 15/15, CERT_SHA256 844d058e...
  python3 $flags verify_depth_two.py           # CERT_SHA256 c0c704f3...
done
sha256sum -c SHA256SUMS
```

| Certificate | File SHA-256 | Printed payload SHA-256 |
|---|---|---|
| `CERT.json` | `93bca7cf8ded90c9d6d4acaaa7fa6cc3467fac3f654625e5fbc3bf2fd9142fce` | `844d058ec182a942e3b8a55eaf315d4e1c416f6992b53f5403994cb3df1c80c7` |
| `DEPTH_TWO_CERT.json` | `c862525e1a95219128254ed48c69f2e8c9e7b0eb39536d6d7f929ab86d442dca` | `c0c704f32a240f18b5719db6bc26b322ea25ed805af3434111890223cafc4fc5` |

All five files are byte-identical to the `math0` study head above, whose review update added path-scoped CI only.
