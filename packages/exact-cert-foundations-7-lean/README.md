<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for flows, decoding, lattice points, fluids and quantum systems

A cut can certify both an upper bound and the flow that attains it.
The difference between capacity and flow is a sum of unused forward
capacity and backward flow. With nonnegative summands, equality forces
every term to vanish. The same reasoning identifies the prices at
which an assignment is optimal.

This standalone Lean 4.36.0 package imports only `Init` and local modules.
All 1,087 public theorems and 69 private helpers have empty axiom sets.

| Module | Public theorems | Selected results |
| --- | ---: | --- |
| [NetworkFlowMatchingOrderCore](NetworkFlowMatchingOrderCore.lean) | 267 | Flow duality, odd cycles, finite orders, games and assignment |
| [FlashDecodingDeltaNetMoDCore](FlashDecodingDeltaNetMoDCore.lean) | 196 | Split decoding, gated memory, depth routing, rounding and gradient bias |
| [PolytopeEhrhartPartitionFieldsCore](PolytopeEhrhartPartitionFieldsCore.lean) | 228 | Ehrhart coefficients, Ferrers diagrams, congruences and primality |
| [ShallowWaterBoltzmannPhaseCore](ShallowWaterBoltzmannPhaseCore.lean) | 199 | Hydraulic jumps, solitons, lattice velocities and phase stability |
| [QuantumHallHydrogenHarmonicOpticsCore](QuantumHallHydrogenHarmonicOpticsCore.lean) | 197 | Hall tensors, shell counts, trace obstructions, radiation and gratings |

There are 1,025 domain results. The first module also supplies 62
shared results on integer arithmetic, polynomial evaluation and finite
sums adapted from
[LorentzSchwarzschildRelativityCore](../exact-cert-foundations-6-lean/LorentzSchwarzschildRelativityCore.lean).
Rational statements use signed integer numerators and explicit scales.
Interpreting a ratio requires a nonzero denominator.

## Networks, orders and games

`Crossings` classifies incidence columns as outgoing, incoming or
internal to a cut. Summing divergence over the source and conserved
interior rows gives the net flux. `flow_cut_optima` compares a tight pair
against every feasible competitor and every certified cut. In the diamond
the zigzag route exhausts both forward alternatives. Cancelling its cross
edge doubles the attainable value.

On the five-cycle, adding the five adjacent inequalities counts each
coordinate twice. The integral optima are 2 and 3. Assigning one half
everywhere gives a fractional packing and cover of value 5/2. The Hall
bound splits unmatched vertices into deficiency and two nonnegative
slacks.

Chain covers and rank partitions give the Dilworth and Mirsky size
bounds. Pascal's recurrence and a count of maximal-chain incidences give
the middle-layer bound. The five-element tables separate distributivity
from modularity. For a three-player majority game, paying each player
one third leaves each pair short by one third. Half weight on each pair
demands a total of 3/2. The balanced-family inequality works for any
finite incidence matrix.

## Split decoding and recurrent updates

For logits on the log-two grid, each split stores a maximum and two
integer numerators over the common power of two at that maximum.
`online_rescale` changes frames and `merge_offset` transports a common
shift through the merge. The canonical `empty` split is the identity (arbitrary zero-mass states such as `translate 5 empty` shift the common power-of-two frame and alter the displayed numerators). A
fictitious zero logit adds a unit of mass. The least number of splits
for full occupancy is characterized by the ceiling inequalities.

The rank-one update fixes perpendicular vectors and multiplies the key
direction by $1-\beta\lVert k\rVert^2$. Values 1 and 2 of
$\beta\lVert k\rVert^2$ give erasure and reflection. Above 2 the energy
of the key grows geometrically. `wy_chunkwise` proves the gated triangular
correction formula for an arbitrary list of writes.

The dense attention ratio is $C^2/T^2$. Triangular attention has a separate
diagonal correction. Batch ranking can evict a past token, while the causal
stream preserves every prefix. The E2M1 magnitude code checks all seven
midpoint ties. The butterfly proof gives the norm multiplier at every
power of two, including 16. Two microbatches of lengths $n,2n$ and means
$3r,-2r$ reverse the gradient sign for positive $n,r$.

## Geometry, partitions and finite arithmetic

Pick's formula follows from Euler characteristic and side incidence in a
primitive triangulation. Cubic Ehrhart reciprocity separates boundary
and interior terms at scale six. For the prescribed cubic polynomial in `reeve`, `reeve_hstar` rewrites the
shifted coefficients as $(1,0,r-1,0)$ and the linear coefficient as $(12-r)/6$
(determinant $r$), while the separate slice lemmas check that the unit Reeve
tetrahedron contains no lattice point at any intermediate integer height.

The Ferrers algorithm scans a bounded decreasing row profile and
recovers it after two transpositions. The partition product computes the
Ramanujan congruences directly for $5n+4$ with $n<5$, $7n+5$ with $n<4$
and $11n+6$ with $n<3$. The all-index implications state the required
coefficient identities as hypotheses. The residue calculations and
triangular cancellation work at arbitrary indices.

The binomial proof of the Frobenius identity uses the prime-element
property in the integers. Modulo four the middle coefficient survives.
Modulo six two nonzero residues multiply to zero. The Pocklington proof
uses local period and exclusion certificates with $F^2>N$. Squarefree
lifting gives Korselt sufficiency given the local Fermat congruences.
The prime factors and Korselt conditions are checked for 561 and 1729.

## Water, lattice velocities and phase stability

Momentum balance yields the Bélanger relation for unequal depths. The
cleared head loss has the sign of the depth change. The soliton
calculation bounds the interaction factor for distinct positive wave
numbers. Projected moments give the D2Q9 weight ratios and expose the
missing fourth-order term in D2Q5. The viscosity threshold and Prandtl
number discrepancy are separate BGK checks.

The critical equations give $Z_c=3/8$. The reduced pressure secant
locates the spinodal, including $t=27/32$ at $v=2/3$. The two hard-sphere
routes combine in proportions 2 to 1. A finite expansion with an
explicit remainder verifies the virial coefficients $(n-1)(n+2)$ for
$n\ge 2$.

## Hall transport, bound states and optics

An invertible Hall tensor with nonzero transverse component has zero
longitudinal conductivity exactly when longitudinal resistivity vanishes.
Centered gap labels are unique given a Bézout witness. Particle-hole
symmetry negates the label, and the band differences telescope. At even
denominator the two half-filling signs lie on the boundary of the
centering interval.

Vector identities give Runge–Lenz orthogonality and the energy relation.
Shell sums distinguish the hydrogen and oscillator multiplicities.
Cyclicity of the finite matrix trace rules out an identity commutator
in positive dimension. The quadrupole is traceless and is invariant
under shifts when both charge and dipole vanish. A counterexample
shows why neutrality alone is insufficient. Radiation powers use
separate parallel and transverse factors. The grating sum telescopes
to an endpoint condition for destructive interference.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-7-lean --build
```

The verifier builds a temporary copy with warnings treated as errors,
compares [VerifyAxioms](VerifyAxioms.lean) output byte for byte with the
[manifest](axioms_manifest.txt) and replays all six targets with
`leanchecker --fresh`.
