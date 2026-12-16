<!-- SPDX-License-Identifier: Apache-2.0 -->
# Al-Kāshī's sine of one degree and the last sexagesimal place

Halve the chord in Table 1 of the commentary and the last two places are `16,30`. Rounding the tie upwards gives the recorded `17`. Table 2 starts with a different input. Replaying the successive excesses of cubes in the Sine calculation attributed to al-Kāshī reproduces its ending `19,16`. Independently enclosing the unit sine gives `0;01,02,49,43,11,14,44,16,26,18` to ten fractional places by either floor or nearest rounding.

**Originating public study (open)** [`Foundation-0/bayt-al-hikma#37`](https://github.com/Foundation-0/bayt-al-hikma/pull/37) at [`9f0c3f032b9512c8df5e2c774e05e90b7ebe9c49`](https://github.com/Foundation-0/bayt-al-hikma/commit/9f0c3f032b9512c8df5e2c774e05e90b7ebe9c49). The [source discussion and derivations](https://github.com/Foundation-0/bayt-al-hikma/blob/9f0c3f032b9512c8df5e2c774e05e90b7ebe9c49/studies/kashi-radix-contraction/README.md) distinguish the two transmitted calculations from the mathematical target. The working precision of the lost text remains unknown.

## Contraction, folds and fixed digits

At unit radius put $c=\sin(3\theta)$, $F(x)=3x-4x^3$ and $T_c(x)=(c+4x^3)/3$. The derivative $4x^2$ gives sharp contraction factor $4r^2$ on $[-r,r]$ for $0<r<1/2$, with invariance iff $|c|\le F(r)$. At $\sigma=\pm1$ the expansion $F(\sigma/2+t)=\sigma-6\sigma t^2-4t^3$ gives the fold where the attracting root meets the outer root of the same sign.

On a grid of step $u=b^{-k}$, let $Q_\beta(y)=u\lfloor y/u+\beta\rfloor$ with $\beta=0$ for floor or $1/2$ for nearest with ties up. Then

$$
Q_\beta(T_c(iu))=iu\iff F(iu)-3\beta u\le c<F(iu)+3(1-\beta)u.
$$

The update is nondecreasing, so no two-cycle is possible. On a finite invariant chain the iterates reach a fixed point. With one final rounding per update and $u=60^{-10}$, the middle branch has one fixed point under each rule at $1^\circ$. At $29^\circ$ it has 17 under floor and 16 under nearest.

## Guard places and carry width

At the ten corrected prefixes, evaluating $(15c+60x^3)/45$ with the specified intermediate floors needs one extra sexagesimal place to preserve every quotient and three to preserve every intermediate. In the radius-60 computation the final shift absorbs the quotient error even with no extra place. Keeping all intermediates correct there takes one extra place for the transmitted input and three for the corrected input.

For $k$ independent unsigned $d$-digit coefficients in base $b$ with integer shifts from zero to $f=\max s_i$, the greatest sum is $M=(b^d-1)\sum_i b^{s_i}$. Its digit count is $d+f+g$ with $0\le g\le h=\lceil\log_b k\rceil$. Equal shifts maximise the normalised sum, so the upper bound is attainable over shifts iff $k(1-b^{-d})\ge b^{h-1}$. This counts high places needed to avoid overflow. The quotient experiment measures the effect of discarding low places.

## Interpolation and the Ṭūsī couple

For consecutive sine differences $d_-,d_+$ about $y_0$ and fractional step $0\le t\le1$, take $L=y_0+td_+$. The three-node parabola used for the Ibn Yūnus comparison gives $P=L+t(1-t)(d_--d_+)/2$. The reading of al-Bīrūnī's rule gives $B=2P-L$. On ordinates $(1,0,1)$ at the half step these give $1/2,1/4,0$ respectively.

For a step of $m$ arcminutes put $H=22m/75600$, $A=H^2/8$ and $C=17H^3/265$. With ordinate errors at most $\eta$ and exact subsequent arithmetic the absolute error bounds for $L,P,B$ are $A+\eta$, $C+5\eta/4$ and $A+2C+3\eta/2$. The noise factors are the maximum sums of absolute interpolation weights.

For the marked point starting at internal contact, vanishing first and third transverse derivatives force the radius ratio $r/R=1/2$ and angular speed ratios $-2$ relative to the carrier and $-1$ in the fixed frame. These suffice for the path $(R\cos\theta,0)$. Reusing a stored sine with exact sign reversal preserves zero transverse displacement. Separate signed lookups with errors bounded by $\eta$ give displacement at most $R\eta$ in magnitude. Separate floors give exactly $-Ru/2$ off the grid.

## Verification

The pinned [verifier](verify_radix.py) and [13 tests](test_radix.py) replay the witnesses using integers and rationals, including independent series bounds for the sine. The certificate covers bases 2, 10 and 60. Run on Linux with standard-library Python 3.12.

```bash
cd theorems/kashi-radix-contraction
sh check.sh
```

| Certificate | SHA-256 |
|---|---|
| [`certificate.json`](certificate.json) | `65a151336f6c8b6b2e0608cb1837de018aab32bfaa1416149af9f4fcede05180` |
