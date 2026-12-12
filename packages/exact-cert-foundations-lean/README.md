<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificate foundations

A rational step of velocity Verlet and a tile of attention both carry a
scale that has to survive composition. In two dimensions a step with
numerator matrix $S$ and denominator $d$ preserves area precisely when
$\det S=d^2$. After $n$ steps, the area computed from the integer
numerators is $d^{2n}$ times the initial area.

This standalone Lean 4.36.0 package has five proof modules, no external
dependencies and 400 public theorems. Each has an empty axiom set.
Of those, 82 supply the shared arithmetic and polynomial normaliser.
The other 318 are distributed across the five subjects.

| Module | Public theorems | What the certificate establishes |
| --- | ---: | --- |
| [SymplecticCore](SymplecticCore.lean) | 169 | Integer arithmetic, symplectic matrices in dimensions two and four, exact time stepping |
| [UltrametricCore](UltrametricCore.lean) | 62 | Valuations, balls, contraction uniqueness and modular Newton lifts |
| [TransportCouplingCore](TransportCouplingCore.lean) | 59 | Finite transport duality, maximal coupling and exact residual resampling |
| [ContextualityInfoCore](ContextualityInfoCore.lean) | 47 | Parity obstructions, a sum of squares and contraction of Pearson divergence |
| [AttentionMonoidCore](AttentionMonoidCore.lean) | 63 | Online accumulation, rotary positions and a sharp eviction bound |

## Symplectic maps

`symplectic_iff_det` identifies the two-dimensional matrix equation with
determinant one. In four dimensions, `symplectic4_iff_matrix` and
`symplectic4_iff_bracket` give equivalent tests. The right inverse law
follows from the left inverse law by analysing a self-adjoint projection
of full trace. Symmetric shears, inverse-transpose
scaling and block rotations compose under the same test. In particular,
`rotation4_product` gives the block product law, and `rotation4_symplectic`
reduces preservation to two equations on the real and imaginary blocks.

For the oscillator with stiffness $k$, the Verlet denominator is 4 and
the invariant quadratic form is $k(4-h^2k)q^2+4p^2$. Implicit midpoint
uses $4+h^2k$ and preserves $kq^2+p^2$. The cleared identities hold for
all integer parameters. The rational midpoint interpretation requires
a nonzero denominator, proved positive for $k\ge0$. Both area and energy
are proved by induction for arbitrary step counts. Explicit Euler has
area factor $1+h^2w^2$, strictly above one when $hw\ne0$.

## Valuations and lifting

`padic_level` characterises depth at least $k$ by divisibility by $p^k$,
including infinite depth at zero. Multiplicativity uses primality, with
a concrete proof for 2. The ball results include recentering, nesting or
disjointness, and uniqueness of a fixed point for a strict contraction.
`polynomial_hensel` constructs a modular inverse from the derivative gcd,
then characterises **all** lifts in the input residue class modulo $p^{2k}$.
For $X^2-2$ the class of 3 modulo 7 lifts to 10 modulo 49.

## Transport and decoding

For feasible dual potentials, `duality_gap` sums the nonnegative cell
slacks weighted by transported mass. Tightness wherever mass is positive
certifies optimality against every feasible plan.
`maximal_coupling` constructs an optimal joint law and compares it with
plans on arbitrary positive integer scales.

For masses $p,q$ of total $D$, let $m_i=\min(p_i,q_i)$ and
$\alpha=\sum_i m_i$. The residual $p_i-m_i$ restores the target exactly.
A redraw from the target itself has bias
$(D m_i-\alpha p_i)/D^2$. It can vanish even at intermediate acceptance.
With $p=(2,0)$ and $q=(1,1)$, both routes return the first atom.
`wrong_redraw_exact_iff` gives the precise proportionality condition.

## Contextuality and divergence

The magic square score is at most five out of six and the all-positive
grid attains five. Every local sign assignment gives Mermin and CHSH
values of magnitude two. On the unnormalised GHZ amplitudes the Mermin operator
has eigenvalue four. For commuting integer involutions the exact
$\mathbb Z[\sqrt2]$ identity in `tsirelson_sos` is

$$
\sqrt2(4\sqrt2-2S)=(\sqrt2 a-x-y)^2+(\sqrt2 b-x+y)^2.
$$

This is an algebraic certificate for scalar inputs. The quantum calculation
uses the explicit three-qubit state above.

For finite rational laws, `density_exists_iff` characterises when a scaled
density can represent $p/q-1$. Weighted Cauchy–Schwarz gives
`chi_square_data_processing` for any finite rational stochastic channel,
including output columns with zero mass.

## Attention

The maximum positive weight is the denominator of the shifted sums.
`merge_rescale` proves the rescaling equations, and `shifted_partition`
allows arbitrary tile lists including empty tiles. These statements start
with exact weights and apply to each value coordinate. They make no
floating-point rounding or exponential approximation claims.

Rational circle triples give the rotary product, relative position,
norm and key-bias laws. For eviction of mass $E<D$, the output error
has numerator $D O_S-(D-E)O$ on denominator $D(D-E)$. Its magnitude is
bounded by $E\max_j|O-Dv_j|$ on that same scale, with the maximum taken
over the evicted entries. A singleton eviction attains the bound.

## Replay

From the repository root, the package verifier builds a temporary copy,
compares the live output of [VerifyAxioms](VerifyAxioms.lean) with
[the manifest](axioms_manifest.txt) and replays all six compiled modules.

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-lean --build
```

The integer and polynomial proofs adapt the repository's
[NedoCaelisPrecond](../nedo-caelis-precond-v1-lean/NedoCaelisPrecond.lean)
and [QhwCayleySchurZeroPi](../qhw-cayley-schur-0pi-v1-lean/QhwCayleySchurZeroPi.lean).
