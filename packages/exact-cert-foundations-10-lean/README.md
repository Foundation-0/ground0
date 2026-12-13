<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for quantization, sharding, arithmetic, heat transfer and mechanics

Consider a two-token Key cache with rows `[0, 2, 15]` and `[3, 5, 18]`.
A two-bit grid per channel represents every entry exactly. A separate
grid per token has step five and rounds the middle entry of each row
down by two. The total squared error rises from zero to eight.

This standalone Lean 4.36.0 package imports only `Init` and local modules.
All 1,364 public theorems and 83 private helpers have empty axiom sets.

| Module | Public | Private | Selected results |
| --- | ---: | ---: | --- |
| [QuantizationRotationCodebookCore](QuantizationRotationCodebookCore.lean) | 318 | 42 | Cache error, orthogonal transforms, median robustness and additive search |
| [DistributedOptimizationRlDecodingCore](DistributedOptimizationRlDecodingCore.lean) | 265 | 25 | Shards, clipped objectives, return estimates and support selection |
| [AnalyticNumberPellTopologyCore](AnalyticNumberPellTopologyCore.lean) | 254 | 12 | Negative Pell, prime valuations, chains, Morse inequalities and chip-firing |
| [ElectrochemistryThermoelectricPhotovoltaicCore](ElectrochemistryThermoelectricPhotovoltaicCore.lean) | 278 | 4 | Mixed potentials, energy conversion and exchanger effectiveness |
| [MechanicsFractureViscoelasticResonatorCore](MechanicsFractureViscoelasticResonatorCore.lean) | 249 | 0 | Fracture, chatter, weld isotherms, resonances and relaxation |

The first module includes 63 public results on arithmetic, polynomial
normalization and finite sums. It adapts the integer proof library from
[MixedPrecisionBitnetQloraCore](../exact-cert-foundations-9-lean/MixedPrecisionBitnetQloraCore.lean).
The other 1,301 public results concern the five domains. Polynomial
identities compare coefficients by kernel reduction. A ratio is represented
by its numerator and denominator. Interpreting a cleared equality requires
nonzero denominators and ordered comparisons use positive denominators.

## Quantization and rotation

The KIVI encoder translates the minimum to zero and compares twice
the translated sample with one, three and five times the step. Ties
go to the lower code. The lane error is at most half a step. Squaring
and summing gives separate bounds for Keys grouped by channel and
Values grouped by token. The recent-token buffer incurs zero error.

In `variance_separation` the rows are `[0, r, 3s]` and its translate by
3u. If 0 < 2u < s and 0 < 2r ≤ s, the variance across the three channels
exceeds the variance down each column. The token error is 2r². The
off-grid condition matters because even large spreads can align exactly
with a grid.

The QuaRot and SpinQuant calculations use unnormalized Hadamard matrices
of sizes 2, 4 and 8. Their transpose products and compositions equal nI.
A unit impulse becomes all ones, reducing squared peak-to-RMS by a factor
of n. For an arbitrary skew matrix A, `matrix_cayley` checks the inner
product after solving with dI+A and applying dI−A. It accepts the two
cleared solves as witnesses. A plane rotation supplies the inverse
numerator explicitly with denominator d²+a².

For t ≥ 0 the HQQ threshold minimizes (x−z)²+2t|z|. The gap to any other candidate
bounds the squared distance to the minimizer. A strict majority of samples
at a knot forces every absolute-deviation median to equal it. Replacing
the first sample in `[0,1,2]` by 3 moves the median from 1 to 2.

The [MXFP6 format table](https://www.opencompute.org/documents/ocp-microscaling-formats-mx-v1-0-spec-final-pdf#page=12)
gives the fields used by the two decoders. At unit block scale E2M3
has step 1/8 near one and maximum 7.5. E3M2 has step 1/4 and maximum 28.
In the AQLM and VPTQ search model, keeping two first-stage candidates
through a complete second-book search dominates choosing greedily between
them. For target ten with books `[9,5]` and `[0,5]`, the squared error
drops from one to zero.

## Sharding, policy objectives and decoding

Let Ψ = nq with q parameters per rank. The ZeRO stages require 4Ψ+12q,
2Ψ+14q and 16q persistent bytes per rank. For n > 1 and q > 0 both
successive savings are strict. Separate laws account for remainders,
temporary buffers and FSDP resharding. In parameter units the nominal
two- and three-pass volumes are 2Ψ and 3Ψ. Ring sends exclude the local
share, leaving 2(Ψ−q) and 3(Ψ−q).

The PPO lower bound holds for every signed advantage. The upper plateau
for positive advantage and lower plateau for negative advantage have
zero finite differences throughout. GAE uses γ = g/d and λ = l/c.
The finite sum keeps the terminal value in the telescoping identity.
At λ = 1, zero padding preserves the result exactly. For 0 ≤ g < d
and errors bounded in magnitude by B, extending any horizon m ≥ kBd²
changes the normalized sum by at most 1/k for positive k.

On a logit lattice the weights are b^(tx), with integer inverse
temperature index t. Common shifts cancel. Cooling increases the odds
of a higher logit and the probability of a maximum. InfoNCE is ordered
by its exponential, the ratio of total to positive weight. With n strictly
lower distractors and b ≥ 2 the ratio lies between 1 and 1+1/k once
t ≥ kn for positive k.

Nucleus selection uses a ranked list and the first prefix reaching
the specified mass. Its support grows with the mass target. Standard
Min-p keeps weights at least p times the maximum. Raising p from 1/3
to 2/3 drops the second entry of `[3,1]`. The increasing-support law
`retention_inclusion` uses cutoff 1−p. Renormalization requires
positive retained mass.

## Prime valuations and finite topology

Adjacent convergents have determinant alternating between 1 and −1,
which supplies Bézout witnesses. Norm multiplication propagates Pell
solutions. For a prime p ≡ 3 mod 4 dividing D, a negative Pell solution
would give x² ≡ −1 mod p. The binomial expansion proves the prime
congruence used to rule this out. The converse fails at D = 34.
No divisor is 3 mod 4, yet multiplication by 35−6√34 gives a descent
excluding every negative solution.

Primality uses p > 1 and Euclid's product condition. A valuation k
includes the cofactor left after removing pᵏ and proof that p does
not divide it. The Legendre and Kummer theorems connect these witnesses
to factorials and Pascal coefficients. Other results count prime powers
in (n,2n] and invert sums on finite divisor lattices.

A chain vanishes when every integer test function evaluates to zero.
The boundary calculations cover arbitrary linear combinations, an
octahedral surface, a tetrahedron and a periodic three-by-three
triangulation. Euler–Poincaré uses a supplied rank decomposition.
The Morse inequalities take cancellation counts bounded by boundary
ranks. Firing preserves divisor degree for any finite symmetric weight
table. The rank calculation and Riemann–Roch identity specialize to
the two-vertex tree.

## Currents, conversion and heat exchange

The Tafel–Evans equations use log-current coordinates. The symmetric
Butler–Volmer law uses reciprocal transfer factors u/v and v/u.
The proofs check mixed-current balance, the Stern–Geary slope,
Faraday mass per charge and the effect of the cathode-to-anode area
ratio. Solid electrolyte interphase (SEI) growth uses the increment in squared
thickness.

Thermoelectric efficiency uses a rational witness for √(1+ZT).
Factoring the difference from the Carnot bound gives strict inequality
at finite operating parameters. The Kelvin relations use a discrete
Seebeck difference. A finite photovoltaic power search has a fill
factor strictly between zero and one given an interior operating point
and admissible samples. The Shockley–Queisser section
accounts for single-junction photon energy and losses without optimizing
a continuous spectrum.

The heat exchanger starts with one cell of capacity ratio r/q and
transfer units x/y. Its effectiveness is 2qx / (2qy+(q+r)x).
The inequalities require 0 ≤ r ≤ q, q,y > 0, x ≥ 0 and (q+r)x < 2qy.
Doubling the cell stack preserves the parallel-flow temperature gap
and orders the two effectiveness values in favor of counterflow.

At zero capacity ratio both arrangements coincide. For N = 2^k cells
write L = ((2y−x)/(2y+x))^N and H = (y/(y+x))^N. The cell model gives
effectiveness 1−L. At fixed U = Nx/y the decay interval [L,H] shrinks
under refinement, with H−L ≤ U²/(2N). These nested rational intervals
represent the phase-change limit 1−exp(−U) by their complements. The logarithmic mean uses
the odd log series with a geometric remainder. Both mean bounds after
the first correction are strictly below the arithmetic mean for unequal
positive gaps. A separate induction proves the cleared-power inequality
(xᵐ−yᵐ)(x+y) < m(xᵐ+yᵐ)(x−y) for x > y > 0 and m ≥ 2.

## Fracture, welding, resonance and relaxation

The Griffith–Irwin balance equates squared intensity to twice the product of
effective modulus and surface energy. At fixed geometry, multiplying
the critical stress by c divides the critical length by c². Paris
growth uses a natural exponent and a prescribed intensity range per
block. A positive rational neutral cutting depth exists exactly when
the real receptance is negative in the scalar CNC chatter model.

The [thick-plate peak law](https://teaching.eng.cam.ac.uk/system/files/3met2007p4b.pdf)
uses temperature rise times squared radius proportional to line input.
The Rosenthal scaling and cooling proofs take the thermal laws as
inputs. The lossless Butterworth–Van Dyke (BVD) pole and zero give the
ordered squared frequencies and coupling Cₘ/(C₀+Cₘ). Finite motional
resistance enters the conductance bounds separately.

A retained fraction q/d between zero and one determines the response
over equal time intervals. Maxwell relaxation decreases, Kelvin–Voigt
compliance increases but stays below 1/E, and the standard linear solid
stays above its equilibrium modulus at finite times. Frequency-domain
proofs give the storage and loss bounds, a semicircle identity, positive
loss tangent and dissipation per cycle.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-10-lean --build
```

The verifier builds a temporary copy with warnings treated as errors,
compares [VerifyAxioms](VerifyAxioms.lean) output byte for byte with
the [manifest](axioms_manifest.txt) and replays all six targets with
`leanchecker --fresh`.
