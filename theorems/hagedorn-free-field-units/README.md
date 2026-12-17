<!-- SPDX-License-Identifier: Apache-2.0 -->
# The one-vector free-field Hagedorn unit theorem

Classify reciprocal free-field Hagedorn polynomials · open on 16 December 2026. [Foundation-0/continuum#85](https://github.com/Foundation-0/continuum/pull/85) · [`df96ae66648bbd38317b7d59885479f68c57d231`](https://github.com/Foundation-0/continuum/commit/df96ae66648bbd38317b7d59885479f68c57d231)

For free fields on the unit three-sphere, $z(y)+z(1/y)=2n_v$ with $y=\sqrt x$. The Hagedorn polynomial satisfies $P^*-P=(2n_v-2)(1-y^2)^3$, so it is palindromic exactly at $n_v=1$, even after cancelling factors of $1+y$. There it is monic with constant term one, and every critical root is an algebraic unit. The thermal branch is the smaller root of $y^2-uy+1=0$, where $u>2$ solves $u^3-(n_s+6)u-4n_f=0$.

The exact census covers 342 nonempty contents with multiplicities from zero through six. The 49 one-vector contents have critical degrees $2,3,4,6$ with multiplicities $5,1,9,34$. The certificate records zero counterexamples to the classification and also records unit roots outside the reciprocal family.

The theorem covers arbitrary nonempty multiplicities. The census has 49 one-vector contents and zero counterexamples.

[`README.md`](https://github.com/Foundation-0/continuum/blob/df96ae66648bbd38317b7d59885479f68c57d231/studies/hagedorn-free-field-units/README.md)

## Verification

2,499 exact checks. Install SymPy 1.14.0 in the Python environment first. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/hagedorn-free-field-units
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/continuum/blob/df96ae66648bbd38317b7d59885479f68c57d231/studies/hagedorn-free-field-units/CERT.json) · [`verify.py`](https://github.com/Foundation-0/continuum/blob/df96ae66648bbd38317b7d59885479f68c57d231/studies/hagedorn-free-field-units/verify.py)
