<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for rotations, transforms and obstructions

This standalone Lean 4.36.0 package imports only `Init` and its own
modules. Its 502 public theorems each have an empty axiom set. Integer
numerators and explicit scale factors express the rational identities.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [CayleyOrthogonalityCore](CayleyOrthogonalityCore.lean) | 169 | Plane rotations, Rodrigues formula, holonomy, polar optimality |
| [HadamardKurtosisCore](HadamardKurtosisCore.lean) | 80 | Sylvester transforms, signed moments and sharp kurtosis bounds |
| [MlaRopeAbsorptionCore](MlaRopeAbsorptionCore.lean) | 79 | Latent projections, rotary positions and cache error |
| [NewtonSchulzPolarCore](NewtonSchulzPolarCore.lean) | 91 | Convergence, escape, tensor products and a heavy-ball cycle |
| [NumberHomologyObstructionCore](NumberHomologyObstructionCore.lean) | 83 | Descent, norm forms, parity, chain complexes and lattice differences |

## Rotations

For half-angle tangent $p/q$, the rotation numerator has first column
$(q^2-p^2,2pq)$ and scale $d=q^2+p^2$. The product in `tangent_add`
uses the pair $(ps+qr,qs-pr)$. The cleared statement still makes sense
when the new tangent denominator vanishes. Two independent planes admit
the same merge. In three dimensions, `rod_cayley` clears the inverse
of $sI-[a]_\times$ with scale $d=s^2+\|a\|^2$. The column Gram matrix
is $d^2I$ and the determinant is $d^3$. Quarter turns about the first
two axes have a nonidentity commutator.

In the plane, let $U$ and $V$ have column Gram matrix $d^2I$ and let
$X=UBB^T$. Then `polar_gap` computes twice the trace advantage of $U$
over $V$ as $\|(U-V)B\|_F^2$. This proves the Procrustes trace bound
even for singular Gram factors.

The module includes 80 shared arithmetic and polynomial lemmas.
The underlying proofs adapt the repository's `SymplecticCore`,
`UltrametricCore`, `NedoCaelisPrecond` and `QhwCayleySchurZeroPi`.

## Random signs

A perfect binary tree of depth $k$ encodes $n=2^k$ entries. Splitting
both the transform and the independent sign choices at each node gives
a proof for every depth, with explicit specializations at 2, 4 and 8.
Writing $E=\sum_i x_i^2$ and $F=\sum_i x_i^4$, the sum of fourth powers
of signed projections is $2^n(3E^2-2F)$. Each transformed row has this
same fourth moment. For $E>0$ and $\kappa(x)=nF/E^2$, the resulting bound is

$$
1 \le \mathbb E[\kappa(H D x)] = 3 - 2\kappa(x)/n \le 3 - 2/n < 3.
$$

A spike and a vector of constant magnitude attain opposite endpoints.
The order-eight Paley construction has a separate sign and Gram check.

## Latent attention and rotary positions

The key and value identities work over arbitrary finite index lists,
including a sum over heads. Rotary positions use powers of a rational
circle triple. Both orders of the positions are covered. The key bias
rotates along with the linear term. In `fixed_absorption_iff`, moving
a fixed projection through the rotary channel preserves all scores
exactly when the two maps commute. A stretch and a quarter turn produce
scores 2 and 1 in opposite orders.

For $n$ cache entries with errors $e_t$, `cache_pythagoras` splits
$n^2\sum_t\|e_t\|^2$ into the energy of $ne_t-\sum_s e_s$ and the drift
term $n\|\sum_t e_t\|^2$. A separate proof minimizes the loss over
constant corrections.

## Cubic iteration

For $f(s)=s(3-s^2)/2$, the cleared residual identity is
$4(1-f(s)^2)=(1-s^2)^2(4-s^2)$. On $0<s^2<3$ with $s^2\ne1$ the
squared residual strictly decreases. Every positive start in this
interval enters $(0,1]$ after one step and converges to one.
`orbit_rate` gives a bound for every iterate and `basin_convergence`
handles every reciprocal integer tolerance.

Two distinctions matter for this iteration.

- At $s=5/3$ the distance to one increases from $2/3$ to $22/27$.
- At $s=7/4$ the next value is $-7/128$. All subsequent values lie in
  $[-1,0)$ and converge to $-1$. An unbounded orbit starts at $3$.
  Its squared magnitude at step $n$ is at least $9+n$.

Kronecker multiplication and two-sided inverse laws use paired indices.
The polar cubic has an explicit correction term on tensor products.
For the [Lessard–Recht–Packard heavy-ball example](https://laurentlessard.com/public/siopt16_iqcopt.pdf),
the gradient has slopes 25, 1, 25. With step size $1/9$ and momentum
$4/9$, the repeating numerators are $792,-2208,2592$ over 1225.
The proof checks the recurrence and refutes the Cauchy condition for
every orbit with the specified initial pair.

## Obstructions

Residues and descent exclude rational sums of two squares in the
classes 3 modulo 4 and 6 modulo 8. In particular $x^2+y^2=6z^2$
forces the zero triple. Further results cover Pell composition,
the negative Pell obstruction and divisibility by four for Hadamard
orders above two.

On oriented triangle complexes the edge and face incidences give
$\partial_1\partial_2=0$ and Hodge orthogonality. Euler–Poincaré uses
rank and nullity certificates. Weak duality gives a finite Farkas
infeasibility test. Commuting lattice translations cancel the discrete
divergence of a curl, so a sequence of Yee updates preserves divergence.

## Replay

From the repository root run the package verifier.

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-2-lean --build
```

The verifier builds a temporary copy, compares the output of
[VerifyAxioms](VerifyAxioms.lean) with [the manifest](axioms_manifest.txt)
and runs fresh kernel replay on all six modules.
