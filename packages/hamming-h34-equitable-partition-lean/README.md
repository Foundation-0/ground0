# Two singleton blocks in equitable partitions of H(3,4)

Ahraz Arifuddin

Two singleton blocks force at least 48 of the 64 vertices into blocks of size divisible by three. The standard genetic code has only 24 such vertices, ruling out every equitable partition with its block sizes.

The obstruction depends on the block sizes. A separate construction gives an equitable partition with 21 blocks and four singletons. Tier N1 records the formal result without a priority claim.

All 188 public theorems have empty axiom sets (`[]`). Lean 4.36.0 imports only Init. Fresh kernel replay covers the proof module and VerifyAxioms.

The Lean sources, toolchain pin and dependency manifest match [`Foundation-0/math0`](https://github.com/Foundation-0/math0) at [`1016e868de63e993e8df8ddeacae1fd8064da43a`](https://github.com/Foundation-0/math0/commit/1016e868de63e993e8df8ddeacae1fd8064da43a). The local Lake file adds the `VerifyAxioms` library target for kernel replay. See the [source study](https://github.com/Foundation-0/math0/blob/1016e868de63e993e8df8ddeacae1fd8064da43a/studies/hamming-h34-equitable-partition/README.md) and [ledger entry](../../06-combinatorics-quotient-lp-and-formal-mathematics/README.md#hamming-h34-equitable-partition).

```sh
lake build
lake env lean VerifyAxioms.lean | diff - axioms_manifest.txt
lake env leanchecker --fresh HammingH34Equitable
lake env leanchecker --fresh VerifyAxioms
```
