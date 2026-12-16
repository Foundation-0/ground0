<!-- SPDX-License-Identifier: Apache-2.0 -->
# Minimum support for Farkas duals in the 13 × 15 Zarankiewicz system

How few equalities are needed to rule out a degree pair with 115 ones? An empty type class settles 3,785 pairs with one coordinate each. For another 611 pairs, partial primal solutions certify how far a dual can be shortened.

**Originating public study (open)** [`Foundation-0/math0#159`](https://github.com/Foundation-0/math0/pull/159) at [`d98b97e249688d83282e6f537ee9b1968f9c7d56`](https://github.com/Foundation-0/math0/commit/d98b97e249688d83282e6f537ee9b1968f9c7d56) ([`studies/zarankiewicz-13x15-farkas-duals/`](https://github.com/Foundation-0/math0/tree/d98b97e249688d83282e6f537ee9b1968f9c7d56/studies/zarankiewicz-13x15-farkas-duals)). The arguments are in [`THEOREMS.md`](https://github.com/Foundation-0/math0/blob/d98b97e249688d83282e6f537ee9b1968f9c7d56/studies/zarankiewicz-13x15-farkas-duals/THEOREMS.md).

## What the certificates establish

The value $z(13,15;3,4)=114$ is due to Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer (Hexagon 2611.00319v1). Their [original archive](https://github.com/JENW1N/zarankiewicz-13x15-certificates/tree/10385847932cd2b61e25cb4e7d039633d108455b/computational-proof-v1) supplies the type system and all 6,019 duals. [dual_certificates.json](dual_certificates.json) is reproduced unchanged under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The support reduction is a separate calculation.

For each pair write $Ax=b$, $x\ge0$, with columns for admissible types and rows for class sizes and edge balances. The direct inequalities and the free-multiplier test $y^\top A\ge0$, $y^\top b<0$ agree on every supplied dual. A lone balance multiplier has zero objective. A lone class multiplier must be nonnegative if the class has a type. Where a class is empty, putting $-1$ on it works. This proves the support-one criterion in both directions.

If $x\ge0$ solves all equalities outside a dropped set $D$, each dual support must meet $D$. Otherwise $0\le y^\top Ax=y^\top b<0$. The checker validates 6,751 [partial primal witnesses](MIN_SUPPORT_WITNESSES.json) and tests the resulting hitting-set bounds. For support two the empty-class criterion already gives the lower bound.

| Degree pairs | Count | Minimum support |
|---|---:|---|
| Some class empty | 3,785 | One |
| All classes populated, matching lower bound | 611 | Proved over the reals |
| Remaining populated pairs | 1,623 | Open, original dual retained |

Of the 440 strict reductions, 27 come from empty classes and 413 from populated ones. Total support falls from 28,213 to 25,384, saving 2,829 nonzeros. The reduction in total $\ell_1$ norm is 80,943 across the whole archive (462,833 to 381,890). The certificate's `l1_saved` field counts only the 440 strict support reductions, where the difference is 81,722.

## Verification

The standard-library verifier regenerates the degree pairs and admissible types, checks both readings of the duals and the lower bounds, and rejects 12 mutations. Replay uses the archived witnesses and requires no optimiser. The verifier and certificate are byte-identical to the pinned study.

```bash
cd theorems/zarankiewicz-13x15-farkas-duals
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_zarankiewicz_farkas.py
done
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`CERT.json`](CERT.json) | `09069a93cc41af9f11da3aeb8693679c12aedae692271d35f13d51d380dc76b3` |
