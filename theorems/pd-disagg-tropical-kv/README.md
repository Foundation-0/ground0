<!-- SPDX-License-Identifier: Apache-2.0 -->
# How many KV pages keep the last decode on time?

Give three requests one page each and let their prefill, transfer and decode times be $(1,1,2),(1,1,1),(1,1,1)$. One page suffices to finish. With two pages the last prefill waits from time 3 to 4, yet its transfer ends at 5 just as the preceding decode finishes. The batch still ends at 6. It takes three pages to remove that wait.

**Originating public study (open)** [`Foundation-0/f0#100`](https://github.com/Foundation-0/f0/pull/100) at [`04853eaf470e952b38aaa916365669378603700b`](https://github.com/Foundation-0/f0/commit/04853eaf470e952b38aaa916365669378603700b). The [derivation](https://github.com/Foundation-0/f0/blob/04853eaf470e952b38aaa916365669378603700b/experiments/pd_disagg_tropical_kv/THEORY.md) and [experiment](https://github.com/Foundation-0/f0/tree/04853eaf470e952b38aaa916365669378603700b/experiments/pd_disagg_tropical_kv) use a fixed permutation on three nonpreemptive servers.

## Which paths can still delay the batch?

All jobs arrive together. Reserve $w_i=s_i\lceil(L_i+Hd_i)/P\rceil$ destination pages for the full growth allowance, transfer the whole reservation and release it on decode completion. Prefill holds its server until it can reserve. With split $0<\theta<1$ and bandwidth $B>0$ the stage times are $x_i=p_i/\theta$, $y_i=w_i/B$, $z_i=q_i/(1-\theta)$ for positive work $p_i,q_i$. Without blocking the finish time is

$$
\max_{1\le a\le b\le n}\left(\sum_{i\le a}x_i+\sum_{a\le i\le b}y_i+\sum_{i\ge b}z_i\right).
$$

Let $K$ be capacity after pins and $W_i=\sum_{k\le i}w_k$. Every request completes iff $K\ge\max_i w_i$. Indeed, after $j$ earlier decodes the required space is $W_i-W_j$ because releases follow the same order. Thus $h_i=\min\{0\le j<i:W_i-W_j\le K\}$ determines the earliest reservation $R_i$, transfer finish $X_i$ and decode finish $D_i$. Start every clock and prefix at zero and release before admitting at a tie.

$$
R_i=\max(R_{i-1}+x_i,D_{h_i}),\quad
X_i=\max(R_i,X_{i-1})+y_i,\quad
D_i=\max(X_i,D_{i-1})+z_i.
$$

In this max-plus recurrence a possible wait $D_j\to R_i$ for $1\le j<i$ survives precisely while $K<W_i-W_{j-1}$. Give a path $r$ the least such threshold $\beta_r$ along it, or infinity if it has no wait. A path of length $\ell_r>m$ must lose at least one wait to meet deadline $m$. Removing all such paths gives the exact usable capacity

$$
K_{\le m}=\max\left(\max_i w_i,\max_{r:\ell_r>m}\beta_r\right),
$$

where the empty maximum is zero. Infinity means the deadline is impossible. Preserving every admission time instead requires the peak page occupancy of the unblocked trace.

## Split and bandwidth

For a surviving path with prefill work $A$, decode work $C$ and page count $Y$, set $S=m-A/\theta-C/(1-\theta)$. The finish beats the deadline iff every path has $S>0$ and $B>\max Y/S$ over those paths. Against serial FIFO with slowdown $\gamma$ and uniformly spaced decode tokens, the token gap improves iff $\theta<1-1/\gamma$.

At fixed order, capacity and bandwidth the makespan is strictly convex in the split. Its minimum occurs exactly where the active values of $C\theta^2-A(1-\theta)^2$ bracket zero. Two copies of $(p,q,w)=(1,4,1)$ with $B=1$ and unlimited space minimise at $1/(1+\sqrt8)$. Minimising the sum of compute loads gives $1/3$ and balancing them gives $1/5$. With unlimited space and $\max y\le\max(\min x,\min z)$, Johnson's rule on $(x+y,z+y)$ gives an optimal order. Using $(x,z)$ alone orders $(3,3,4),(4,1,5)$ to finish at 15 when reversal gives 14.

## Verification

[The verifier](verify.py) checks 1,296 matrix products, 800 deadline cuts and 14,400 continuous split optima. [The independent clock replay](oracle.py) covers 20 synthetic batches of six requests, each with 720 orders and seven worker splits, hence 100,800 schedules. The winning continuous split was irrational in 16 batches. At equal split in FIFO order, 14 batches could preserve the finish with fewer pages than peak occupancy. The best guarded schedule on the worker grid beat mixed FIFO on makespan in 10 batches and on makespan and both token latency measures together in five. The interference factor is an input to this model.

The replay files and certificate match the pinned study. With Python 3.12 and GNU coreutils the script checks four isolated modes, including 14 invalid inputs and 18 source mutations.

```bash
cd theorems/pd-disagg-tropical-kv
bash replay.sh
```

| Certificate | SHA-256 |
|---|---|
| [`certificate.json`](certificate.json) | `4ed0c8cf64c823b43e899c3e03f83ea02b3d294f8111854c010056f30d0f5a98` |
