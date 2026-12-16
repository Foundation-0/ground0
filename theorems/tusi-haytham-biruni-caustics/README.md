<!-- SPDX-License-Identifier: Apache-2.0 -->
# Al-Ṭūsī’s cubic, Ibn al-Haytham’s mirror and al-Bīrūnī’s horizon

Move the level of a cubic through its maximum and two positive roots coalesce. Move a point in a circular mirror problem and the number of physical solutions can rise from two to four. In both calculations rounding alone can move the input across the boundary.

**Originating public study (open)** [`Foundation-0/bayt-al-hikma#38`](https://github.com/Foundation-0/bayt-al-hikma/pull/38) at [`4af25a45afe836f647571d0aeb34ff77a030b199`](https://github.com/Foundation-0/bayt-al-hikma/commit/4af25a45afe836f647571d0aeb34ff77a030b199).

## Counting roots

For $a>0$ and $x\ge 0$, $x^2(a-x)$ attains its maximum $M=4a^3/27$ at $x_0=2a/3$. For positive $c$ the sign of the reduced discriminant $27(M-c)$ distinguishes two positive solutions, one double and none. At $a=3$ and $c=3,4,5$ the respective values are $27,0,-27$. Since $M-c=a(x-x_0)^2+(x-x_0)^3$, the magnitude of $dx/dc$ grows as $1/\sqrt{4a(M-c)}$ on approach to the fold.

Put $A=(1/2,3/8)$ and $B=(1/9,-2/3+\eta)$ inside the unit circle. Represent the points as complex numbers and write $z=(1+it)/(1-it)$. Reflection about the radius requires $(A-z)(B-z)/z^2$ to be real. Both rays point into the circle, so this selects the physical reflections. Clearing the denominator gives a quartic. At $\eta=-1/900,0,1/900$ the Sturm variations at the two infinities are $(3,1),(3,0),(4,0)$, giving two, three and four distinct solutions. The omitted point $z=-1$ contributes none.

## A small angle at Nandana

At dip angle $\theta$, the ratio of radius to height is $\cos\theta/(1-\cos\theta)$. At 34 arcminutes it lies between 20445.711408039377 and 20445.711408039378. With height $652+1/20$ cubits the implied radius lies between 13331626.123612 and 13331626.123613 cubits.

Direct subtraction loses 15 binary places. In binary16 the denominator rounds to zero in the direct evaluation. Using $2\sin^2(\theta/2)$ gives $205/4194304$. The angular sensitivity remains because $d\log R/d\theta=-(1+\cos\theta)/(\sin\theta\cos\theta)$ at fixed height. At the stated angle this lies between $-202.228640434$ and $-202.228640433$ per radian.

## Verification

The [local checker](verify.py) evaluates the cubic levels, builds the three Sturm chains and encloses the radius ratio using alternating arctangent and cosine sums. It then bounds the radius and the logarithmic slope at 34 arcminutes.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/tusi-haytham-biruni-caustics
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `1c4f423bcb937d3107a3a10ea82b74d99030b427bbc9f064d4289d871e83f2aa` |
