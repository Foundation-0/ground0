<!-- SPDX-License-Identifier: Apache-2.0 -->
# When replay risk, stored pivots and protected edits compete

Shrinking the replay range lowers the optimal ridge pressure. If that pressure was keeping a stored pivot positive, the better exact solve can cross the storage boundary. The price of keeping the pivot is then a difference of risks that can be computed mode by mode.

**Originating public study (open)** [`Foundation-0/f0#99`](https://github.com/Foundation-0/f0/pull/99) at [`6eaf4d572cf25e45049e7969042122ac220f5a5d`](https://github.com/Foundation-0/f0/commit/6eaf4d572cf25e45049e7969042122ac220f5a5d) ([`experiments/exact_operator_ml_braids/`](https://github.com/Foundation-0/f0/tree/6eaf4d572cf25e45049e7969042122ac220f5a5d/experiments/exact_operator_ml_braids)). The arguments are in [`PROOFS.md`](https://github.com/Foundation-0/f0/blob/6eaf4d572cf25e45049e7969042122ac220f5a5d/experiments/exact_operator_ml_braids/PROOFS.md).

## Where the optimum crosses the storage boundary

For an exact ridge solve on $Xw+e$, suppose $X^\top X$ has a positive mode, the signal and error second moments are $sI,vI$ with $s>0$, and the cross moment vanishes. Centred uniform marginal error of width $2A2^{-b}$ gives $v=A^2/(3\,4^b)$. The [replay optimum](../schur-spectral-consolidation/README.md) is $a_*=v/s$. For a symmetric storage block with centre $c$, offset $d$ and erosion $\epsilon$, require $Q(c+d+a)>Q(c-d)+\epsilon$. Write $h$ for the infimum of this monotone safe ray.

With finite $h$ the optimum is safe iff $A^2>3s4^b h$, or equality holds and the midpoint is included. The infimal excess is $R(\max(a_*,h))-R(a_*)$. An excluded endpoint can require a further tick, and saturation may preclude any repair. This tests storage separately from the exact solve. In the four-coordinate synthetic comparison a signed Walsh transform reduced the peak 96 times, preserved it 40 times and increased it 184 times.

## The minimum bit budget for a winner

For each finite menu assignment $b$, require every observed winner to beat each rival by more than its [sharp independent box bound](../lowbit-wilkinson-caustic-cliffs/README.md). To keep a line exposed somewhere as well, its slope-intercept box must be disjoint from the convex hull of the rival boxes extended downwards. Keeping the least cost at each identical vector of partial loads gives the exact minimum weighted cost $w\cdot b$ over the assignments passing both tests. Empty feasibility gives infinity. Shared errors can cancel and require their own uncertainty set.

In the study's three-line example $-x,1/8,x$ at $\pm3/8$, with weights $(4,3,2)$, radii $(3/2,1,1)_i2^{-b_i}$ and menu $\{1,2,3,4,6\}$, the minimum cost rises from 36 for the queries to 40 with exposure and to 54 using one common radius. In a separate unsigned accumulation test, the [exact aligned width](../simplex-snf-bit-kv-budget/README.md) $b+f+g$ preserves all 5,760 winner sets. Dropping $g$ changes 3,337 sets, including 153 of 371 top ties.

## What a protected edit gives up

Let $P$ project orthogonally onto the protected inputs. The [right mask](../subspace-shielding-safe-advantage/README.md) enforces $EP=0$. In adapted coordinates take a positive pivot $A$, cross block $B$ and retained edit $y$ in a positive semidefinite quadratic form. The best free continuation is $-A^{-1}By$. Freezing it at zero costs exactly $\lVert A^{-1}By\rVert_A^2$, zero iff $By=0$, universally iff $B=0$. A [ternary probe](../tropical-ternary-cerny-ml-bounds/README.md) can identify a member of a known triple, but its count alone cannot determine this cost.

## Verification

Standard-library Python 3.12. The certificate contains 81,250 checks including 19 negative controls, 2,500 menu comparisons and 11,700 mixed triples. The separate driver rejects 14 source mutations. The measurements use synthetic inputs. The verifier and certificate are byte-identical to the pinned study.

```bash
cd theorems/exact-operator-ml-braids
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_braids.py | cmp - CERT.json
done
python3 -I -B test_mutations.py
sha256sum -c SHA256SUMS
```

| Certificate | SHA-256 |
|---|---|
| [`CERT.json`](CERT.json) | `bd7c122dd9c6d53eb1fa60932996fb15797b41e121c466052044385950c77509` |
