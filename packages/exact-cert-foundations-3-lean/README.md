<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for streaming, coupling, integration, optimisation and coding

This standalone Lean 4.36.0 package imports only `Init` and its own modules.
All 663 public theorems have empty axiom sets. The integer identities keep
the scale factors explicit, including at points where a denominator or a
quadratic form degenerates.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [OnlineSoftmaxMonoidCore](OnlineSoftmaxMonoidCore.lean) | 183 | Block merges, independent products, compensated sums and causal masks |
| [SpeculativeCouplingCore](SpeculativeCouplingCore.lean) | 117 | Lossless resampling, total variation and accepted prefix lengths |
| [SymplecticStiffPadeCore](SymplecticStiffPadeCore.lean) | 120 | Verlet reversibility, shadow energy and stiff decay |
| [TropicalMatroidDualityCore](TropicalMatroidDualityCore.lean) | 109 | Path potentials, duality gaps, forest rank and exchange |
| [MicroscalingCodingCore](MicroscalingCodingCore.lean) | 134 | Shared exponents, sharp sparse projection bounds and syndrome decoding |

The first module includes 60 shared lemmas on arithmetic, polynomial
normalisation, order and finite sums. The proofs adapt the integer
construction in [CayleyOrthogonalityCore](../exact-cert-foundations-2-lean/CayleyOrthogonalityCore.lean).
The five domains contribute 603 results beyond those lemmas.

## Streaming attention

For base $b>0$ and a block with exponents between $l$ and $m$, store
$Z=\sum_i b^{x_i-l}$ and two coordinates of $V=\sum_i b^{x_i-l}v_i$.
The max-normalised partition and moments have denominator $b^{m-l}$.
If the new extrema are $k\le l$ and $t\ge m$, the numerator acquires
a factor $b^{l-k}$. Dividing by the new denominator $b^{t-k}$ therefore
applies precisely the max correction $b^{m-t}$. The theorem
`online_correction` clears these powers.

The empty stream is a separate state. Merging is associative and
commutative, and `partition_independent` handles any list of chunks.
For a Cartesian product of independent blocks the logits and values add.
The partition functions multiply, and the first moment satisfies
$V_{AB}=V_A Z_B+Z_A V_B$. Uniform logit shifts preserve the attention ratios.

TwoSum and FastTwoSum recover a low word for an arbitrary integer high
word. Kahan and Neumaier traces telescope for every sequence of high
words. These statements assume exact recovery arithmetic. They make no
floating-point rounding or overflow claims.

## Lossless decoding

On a common list of token indices write $a_i=\min(p_i,q_i)$ and
$R=Z-\sum_i a_i$. The two excess vectors each sum to $R$ and have
disjoint support. For draft token $i$ and output token $j$, the residual
transport has numerator $(q_i-a_i)(p_j-a_j)$. Adding $R a_i$ on the
diagonal gives row sums $R q_i$ and column sums $R p_j$. The case $R=0$
is covered separately by full acceptance.

In `Chain`, each accepted token selects the next state. If overlap at
every state is at most $c$, survival through $n$ proposals is at most
$(c/Z)^n$. The expected length through a finite horizon is the sum of
the survival probabilities. Top-$k$ and nucleus truncation take weights
in rank order. The nucleus cutoff is the shortest prefix reaching a
feasible threshold.

## Reversibility and stiff decay

Both Verlet orders reverse for arbitrary integer forces. The tangent maps
allow independent kick slopes and preserve the alternating two-form.
For the oscillator the velocity update preserves

$$
4p^2 + (4-h^2\omega^2)\omega^2 q^2.
$$

The update in `velocity4` returns four times the next state, so the
cleared identity carries a factor of 16. At $h\omega=2$ the form loses
its position term. After removing the alternating sign, the position is
$q_0-nhp_0$, giving an unbounded orbit.

For $z=x+iy$ with integer coordinates, the differences between squared
numerator and denominator moduli are $8x$ for Crank–Nicolson and
$24x(12+x^2+y^2)$ for Padé $(2,2)$. Both give the closed left half-plane
test. At $z=-t$ with $t>2$, Crank–Nicolson changes sign and approaches
$-1$. Backward Euler and two-stage Radau IA have explicit bounds for
decay to zero, including complex arguments in the left half-plane.

## Potentials and finite optimisation

Min-plus and max-plus use a separate infinity for an unreachable state.
Matrix associativity is pointwise, with two and three intermediate
indices as concrete cases. Adding $\phi(u)-\phi(v)$ to each edge
telescopes over any walk. A negative cycle rules out a potential that
makes every edge nonnegative.

For list-indexed linear programmes, the primal-dual gap splits into
nonnegative products of multipliers and slacks. Equality holds exactly
when all products vanish. The rank proofs cover uniform and partition
matroids and the edge sets of $K_3$ and $K_4$. On $K_4$ the rank is
attained by a forest and bounds every contained forest. A weight
threshold certifies greedy optimality for fixed quotas. In the
three-element counterexample, taking weight 3 blocks two compatible
elements of weight 2 each.

## Quantisation and coding

On a common binary grid either nearest choice is allowed at a tie.
The error bound $2|x-2^e q|\le 2^e$ extends to weighted sums and block
dot products. The six possible two-of-four masks occur in complementary
pairs. The best retains at least half the energy, with equality on
$(1,1,1,1)$.

Hamming distance charges one for each unmatched position in unequal
lists. The binary $[7,4,3]$ code corrects every single error. Every
double error has a nonzero syndrome shared with a single error, so a
single-error decoder miscorrects it. The extended Reed–Solomon code
evaluates $a+bX$ at $0,1,-1$ over the three-element field and uses $b$
at infinity. Its syndrome table recovers every single-symbol error.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-3-lean --build
```

The verifier builds a temporary copy, compares the live output of
[VerifyAxioms](VerifyAxioms.lean) byte for byte with the
[manifest](axioms_manifest.txt) and replays all six modules with
`leanchecker --fresh`. The build treats warnings as errors.
