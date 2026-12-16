<!-- SPDX-License-Identifier: Apache-2.0 -->
# How rounding a lossless two-port can create gain

Let $X$ exchange the two ports and take $Y=3iX/8$. The Cayley transform gives $S=(55I-48iX)/73$. Each column has unit power, yet rounding the coefficients on the INT4 grid gives $5/7$ and $-5/7$, hence power $50/49$.

**Originating public study (open)** [`aska-physical/works#46`](https://github.com/aska-physical/works/pull/46) at [`98b84afc772b4239a9694bceee5c493dd936eea8`](https://github.com/aska-physical/works/commit/98b84afc772b4239a9694bceee5c493dd936eea8).

## Where to round

Since $X^2=I$, for $Y=iyX$ the transform $(I-Y)(I+Y)^{-1}$ has coefficients $((1-y^2)/(1+y^2),-2y/(1+y^2))$ in the basis $I,iX$. Rounding the two coefficients independently also increases the power on the INT8 and binary16 grids, to $16272/16129$ and $2097629/2097152$ respectively. The guarded study recorded zero violations in 2,048 cases.

At $y=16$, clipping the input to one gives $-iX$. Storing the passive output $-I$ instead reduces the squared error per port from $450/257$ to $4/257$. The distinction matters near a pole as well. The active input $-63I/64$ gives $127I$, but rounding that input to $-I$ makes $I+Y$ singular.

## Resolving a branch

For perturbation $e$ the dimer at $\gamma=1-e$ has branch magnitude $\sqrt{2e-e^2}$. The trimer perturbation $A+e(A^2)^*/64$ gives $e^{1/3}$ in the study. At $e=1/4096$ these are $\sqrt{8191}/4096$ and $1/16$ against $1/4096$ in the Hermitian comparison. Across 4,097 settings the number of strict flips in each direction fell from 682 to 170, 42, 10 and 2 as converter precision rose from 4 to 12 bits in steps of two.

## Verification

The [local checker](verify.py) computes the stored powers and both errors. For the binary16 example both magnitudes lie in $[1/2,1)$, so the grid spacing is $1/2048$. It also checks the branch magnitudes at the stated perturbation.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/photonic-passivity-ep-dac
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `d9b461fedb1886fbf106f6f90977c9788904e455db0c4599e4361dbccd929247` |
