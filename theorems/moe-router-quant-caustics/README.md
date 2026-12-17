<!-- SPDX-License-Identifier: Apache-2.0 -->
# How far can a router move before the output jumps?

A box of radius $2/5$ preserves the selected experts in the boundary example. Exchange their indices and the same closed box admits a change. At equality the rule for breaking a tie decides which expert contributes.

**Originating public study (open)** [`Foundation-0/f0#104`](https://github.com/Foundation-0/f0/pull/104) at [`2abe99cf129b35720e92aa0f74b38f16cc2e2ec0`](https://github.com/Foundation-0/f0/commit/2abe99cf129b35720e92aa0f74b38f16cc2e2ec0).

## A score margin and an output change

For input $x$ and independent perturbations of router weights bounded by $r c_{im}$, the gap between a selected expert $i$ and an unselected expert $j$ can shrink by at most $r\sum_m |x_m|(c_{im}+c_{jm})$. Choosing opposing signs attains the bound. The strict radius is the minimum of $\mathrm{gap}_{ij}/\sum_m |x_m|(c_{im}+c_{jm})$ over movable pairs.

At a switch with common limiting gate weight $p_k$, the jump has norm $p_k\lVert E_i-E_j\rVert_2$. In the finite example $5(2+t)/(6+4t)$ approaches $5/3$ from below as $t$ decreases to zero. Even a request with margin 4 can lose its place in a queue when a perturbation of $1/512$ redirects an earlier request. If $n$ earlier requests use the expert, displacement at capacity $C$ occurs precisely when $n<C\le n+\mathrm{adds}-\mathrm{removals}$.

## A three-byte allocation

| Input | 8/2 | 4/4 | 2/5 |
|---|---:|---:|---:|
| Split | 0 | 35280000 | 35280000 |
| Aligned | 491401 | 10201 | 1 |

Weight the first row of squared errors by $p$ and the second by $1-p$. The 8/2 allocation beats 4/4 iff $p>401/29801$. This only compares two columns. At the tie the 2/5 column costs less than either. In a separate synthetic comparison at 144 bytes plus two scales, 4/4 beat both alternatives on FIFO mean squared error in all 24 seeds.

## Exact operators (open)

- [`Moissanite-Labs/siliquant#199`](https://github.com/Moissanite-Labs/siliquant/pull/199) at [`af72a358da2d37c822e8e6c849ecade7c73a7d75`](https://github.com/Moissanite-Labs/siliquant/commit/af72a358da2d37c822e8e6c849ecade7c73a7d75). The router guards reproduce the index exchange, jump and allocation boundary. The capacity programme matched 1,536 exhaustive optima with zero overflows. For the FIFO, nearest and dynamic programming assignments the reported regrets are 45, 36 and 1/1024 respectively. The suite passed 41 tests and 148 checks per mode.

## Verification

The [local checker](verify.py) solves the tie from the loss table, prices all three allocations there and checks the finite jump at 13 dyadic arguments.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/moe-router-quant-caustics
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `73adbeb6e4a25fe8652146faa4a9790b3083f9ea69498d24005725b77de068c1` |
| Originating study | `9c3286fb6dfe06d875451fc1bdc915efc6e753e5be9eb13c8e679b4593ad303b` |
