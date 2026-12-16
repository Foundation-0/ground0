<!-- SPDX-License-Identifier: Apache-2.0 -->
# When should a key take a bit from a value?

At six bits per pair, the splits `(2,4)`, `(3,3)` and `(4,2)` give risks $(1,9,49)/1024$ in the flat example. Merge keys and the risks become $(169,49,25)/9216$. The order reverses while the storage cost stays fixed.

**Originating public study (open)** [`Foundation-0/f0#102`](https://github.com/Foundation-0/f0/pull/102) at [`1696e4ee9fcee26395d271305322782aa8df02db`](https://github.com/Foundation-0/f0/commit/1696e4ee9fcee26395d271305322782aa8df02db).

## What moves when a key moves?

Write $p'_i=p_i r_i/\langle p,r\rangle$ for the attention weights after perturbing the keys, with $r_i$ the multiplicative change in the unnormalised weight. If $e_i$ is the error in the stored value, then

$$
\Delta o=\sum_i(p'_i-p_i)v_i+\sum_i p'_i e_i.
$$

Conditionally centred, uncorrelated value errors of equal energy contribute that energy times $\sum_i (p'_i)^2$. Moving a key can therefore change the cost of rounding a value. For independent centred value noise, key risk $A_u$, expected perturbed concentration $P_u$ and value error energy $C4^{-w}$, moving $r$ bits to the keys improves on $(b,b)$ exactly when

$$
A_b-A_{b+r}>C4^{-b}(4^rP_{b+r}-P_b).
$$

For the sign family $D(u,w)=M4^{-u}+(1+4^{-u})4^{-w}/2$, the mixed term cancels at fixed $u+w$. The strict condition reduces to $2M>4^r$.

In the second quantisation cell of the study, write $p_1$ for the first attention weight and let $f=1/2-p_1$. The value-heavy split beats symmetry for $f<1/16$ and the key-heavy split for $f>5/32$. The two strict inequalities leave an interval in which neither exchange improves the symmetric allocation.

## Whole pages

At a capacity of 448 bytes, shortening a 256-byte reservation to 224 bytes admits a second one. In the four-job example the strict deadline bandwidth threshold falls from 256 to $448/5$ with no change in the fixed-work gap between tokens. Across 270 admission cases the whole-page programme never overflowed. Nearest rounding overflowed in 252 and flooring in 269.

## Exact operators (open)

- [`Moissanite-Labs/siliquant#196`](https://github.com/Moissanite-Labs/siliquant/pull/196) at [`9fa18d04d28ea005601743f3a42e33f9492399d0`](https://github.com/Moissanite-Labs/siliquant/commit/9fa18d04d28ea005601743f3a42e33f9492399d0). The `siliquant/exact_guards.py` suite passed 55 tests and 622 exact checks per mode.
- [`Moissanite-Labs/siliquant#197`](https://github.com/Moissanite-Labs/siliquant/pull/197) at [`e66fd801ef571c8656ff048a49761b6fb61d1276`](https://github.com/Moissanite-Labs/siliquant/commit/e66fd801ef571c8656ff048a49761b6fb61d1276). The serving guards cover whole-page admission, loop dropout and carry width. With scores (4, 4, 3), three bits preserve the tie and two bits leave the third score alone in front. The suite passed 29 tests and 22 checks per mode.
- [`Moissanite-Labs/siliquant#198`](https://github.com/Moissanite-Labs/siliquant/pull/198) at [`1788d3c08899a9035839cdf81e9f2a80b00ba823`](https://github.com/Moissanite-Labs/siliquant/commit/1788d3c08899a9035839cdf81e9f2a80b00ba823). The allocator reproduces the flat and merged risk tables, the page overflows and the coupled stability cut. It passed 38 tests and 118 checks per mode.

## Verification

The [local checker](verify.py) ranks the two risk tables, evaluates 84 exchanges around equality and counts reservations. Two requests for $17/16$ pages apiece at capacity three need four pages if both enter.

Run the independent finite replay with standard-library Python 3.12.

```bash
cd theorems/asym-kv-quant-pd-operator
set -eo pipefail
sha256sum -c SHA256SUMS
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify.py | cmp - certificate.json
done
```

| Certificate | SHA-256 |
|---|---|
| Local [`certificate.json`](certificate.json) | `a9348f21631b0c6f15516f9d338d1999444fcbc6135b45259bfbbeb1f595bb9d` |
| Originating study | `0e506bfda8296ea3e24102a942ed1427ca80b7ff8f1328ce5bbb1180d9beb0f4` |
