<!-- SPDX-License-Identifier: Apache-2.0 -->
# Pell score gaps and H-function quadrature defects

Classify the Pell score gaps and derive discrete H-function moment errors · open on 16 December 2026. [Foundation-0/physics0#23](https://github.com/Foundation-0/physics0/pull/23) · [`5ff682eea469690af5b11d76e0f07009ba3bd8e9`](https://github.com/Foundation-0/physics0/commit/5ff682eea469690af5b11d76e0f07009ba3bd8e9)

For rational CHSH directions in the stated family and unit visibility, the Pell denominators $D=5,29,169,985,\ldots$ attain the least squared-score deficit $8-S^2=4/D^2$ up to their denominator. Descent forces consecutive Pythagorean legs at equality. The Gram boundary and score saturation are distinct conditions.

For conservative scattering the full Gauss rule with one positive ordinate already gives $a_1=2/\sqrt3$. For $n$ positive ordinates, the first missed moment combination occurs at order $4n$ for the full rule and $2n$ for the shifted rule. The signed defects are $4^{2n}/[(4n+1)\binom{4n}{2n}^2]$ and $1/[(2n+1)\binom{2n}{n}^2]$. The nonlinear rational-node example is checked in $\mathbb Q(\sqrt3)$. At $0<w<1$ the full-rule first moments decrease strictly to the continuum value.

N0 for priority. The Pell optimality is for the stated rational direction family at unit visibility.

[`ANALYSIS.md`](https://github.com/Foundation-0/physics0/blob/5ff682eea469690af5b11d76e0f07009ba3bd8e9/studies/pell-tsirelson-chandrasekhar/ANALYSIS.md) · [`FUTURE_BACK_UNLOCKS.md`](https://github.com/Foundation-0/physics0/blob/5ff682eea469690af5b11d76e0f07009ba3bd8e9/studies/pell-tsirelson-chandrasekhar/FUTURE_BACK_UNLOCKS.md) · [`README.md`](https://github.com/Foundation-0/physics0/blob/5ff682eea469690af5b11d76e0f07009ba3bd8e9/studies/pell-tsirelson-chandrasekhar/README.md)

## Verification

1,240 exact checks. Standard-library Python. The verifier and certificate are byte-identical to the pinned commit.

```bash
cd theorems/pell-tsirelson-chandrasekhar
set -euo pipefail
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py --emit | cmp - CERT.json
done
sha256sum -c SHA256SUMS
```

[`CERT.json`](https://github.com/Foundation-0/physics0/blob/5ff682eea469690af5b11d76e0f07009ba3bd8e9/studies/pell-tsirelson-chandrasekhar/CERT.json) · [`verify.py`](https://github.com/Foundation-0/physics0/blob/5ff682eea469690af5b11d76e0f07009ba3bd8e9/studies/pell-tsirelson-chandrasekhar/verify.py)
