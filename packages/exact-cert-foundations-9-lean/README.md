<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact certificates for rounding, preconditioning, spinors, geometry and materials

Rounding 4863/4096 directly to E4M3 gives code `0x39`. Rounding through
binary16 first gives `0x3a`. The intermediate value lands exactly halfway
between the two E4M3 values, so the second round chooses the even code.
The absolute error increases from 255/4096 to 257/4096.

This standalone Lean 4.36.0 package imports only `Init` and local modules.
All 1,262 public theorems and 54 private helpers have empty axiom sets.

| Module | Public | Private | Selected results |
| --- | ---: | ---: | --- |
| [MixedPrecisionBitnetQloraCore](MixedPrecisionBitnetQloraCore.lean) | 299 | 30 | Sharp rounding bounds, ternary sums and scale storage |
| [MuonShampooDiffusionCore](MuonShampooDiffusionCore.lean) | 252 | 12 | Polynomial iterates, Kronecker factors and reverse variance |
| [CoxeterDiracBellBernoulliCore](CoxeterDiracBellBernoulliCore.lean) | 235 | 1 | Reflections, spinors, CHSH and power sums |
| [LaplaceIsingProjectiveSturmCore](LaplaceIsingProjectiveSturmCore.lean) | 243 | 11 | Incidence, transfer matrices, Jacobi chains and convolution |
| [ManufacturingMaterialsEngineeringCore](ManufacturingMaterialsEngineeringCore.lean) | 233 | 0 | Lithography, laminates, alloys, pressure and wear |

Of the public results, 1,200 concern the five domains. The first module
also provides 62 shared integer, polynomial and finite sum results
adapted from [QuantizationAttentionRingCore](../exact-cert-foundations-8-lean/QuantizationAttentionRingCore.lean).
The polynomial checker evaluates both expressions in the same environment
and compares their normalized coefficients by reduction. Rational
formulas clear denominators. Reading them as quotients requires nonzero
denominators, and ordered comparisons use positive denominators.

## Mixed precision and quantization

For the cell with lower significand h+f, let r and d be the distances
to the lower and upper grid points. The input is (h+f)(r+d)+r.
The nearest error multiplied by 2h+1 is at most the input. At f=0 and
r=d the two sides coincide. This gives sharp normal-cell bounds of 1/17
for E4M3 and 1/9 for E5M2. A cell next to zero shows why the bound
cannot cover all subnormals. The BF16 and TF32 results start from a
retained field and the 16 or 13 discarded bits of a binary32 significand.

Ternary encoding compares twice the signed weight times the sample
count against the sum of absolute weights and its negative. Ties map
to zero. Positive rescaling leaves every code unchanged. The dot product
is the sum on positive lanes minus the sum on negative lanes. A sum of
squared minors proves the support-sensitive Cauchy bound. The radix
code is injective at fixed length. Five trits occupy 243 byte values
and leave 13 unused.

A group of n blocks of b weights takes 4bn+32n bits with one 32-bit
scale per block. Using 8-bit scale codes and one 32-bit group scale
takes 4bn+8n+32 bits. At b=64 and n=256, the saving is 6,112 bits,
or **191/512 bits per weight** and **191/256 of the original scale
metadata**. These counts omit alignment and global headers. The NF4
proofs use an explicit 16-level table in millionths. They bound the
combined reconstruction error from changing both a level and a scale.

## Polynomial iteration, tensor factors and noise

For nonnegative x the cubic (3x−x³)/2 is positive exactly when x>0
and x²<3. At x=2 it gives −1. Above unit magnitude the squared
output exceeds x² exactly when x²>5. The quintic with coefficients
(15,−10,3)/8 preserves order through any number of iterations.
The tuned coefficients (3.4445,−4.775,2.0315) give a decreasing map on
[1,21/20] with Lipschitz bound 723/1000. A three-point comparison
rules out global monotonicity.

Kronecker multiplication, transpose, trace and inverse use two-by-two
factors. Positivity of the quadratic form extends to arbitrary four-entry
vectors. A nonzero minor after rearranging the entries excludes a single
Kronecker product even with rational factors.

A noise schedule is a finite list of rational retained powers in [0,1].
Their product and the cross-multiplied signal-to-noise ratio decrease
weakly as steps are appended. A finite ratio needs a nonzero noise
fraction. The reverse variance uses η² times the posterior variance,
with deterministic and full posterior endpoints. Given a rational
certificate for the signal amplitude, the terminal output at fixed
noise is independent of the input exactly when a step has zero retention.

## Reflections, spinors and power sums

The local reflection matrices retain contributions from all other
vertices. The four bond types give orders 2, 3, 4 and 6. Cartan
determinants use the tree matching expansion, with weight CᵢⱼCⱼᵢ
on an edge. Paths give n+1 and the D series gives 4. Arms of lengths
1, 2 and r give 5−r, hence the values 3, 2, 1, 0 and −1 from E₆ to E₁₀.
The E₉ kernel equations determine every component from one integer.

Explicit four-by-four Gaussian integer matrices cover both metric
signatures. The chiral projectors are stored as twice their values.
The proofs check their products, resolution of the identity and traces.

All 16 deterministic CHSH strategies have squared score four.
Nonnegative mixtures inherit the local bound. In the vector model,
a sum of squares gives the normalized ceiling S²≤8. A planar witness
in integer pairs representing a+b√2 attains equality. The uniform
no-signalling box reaches four. Bernoulli polynomials scaled by 210
give finite differences through degree six and Faulhaber sums for
powers one through five, including arithmetic progressions.

## Projective geometry, spin chains and discrete transforms

Homogeneous coordinates handle the Desargues construction, the six
Pappus points on two axes and their projective images. The cross-ratio
proof tracks the transformed denominator. In a skew coordinate system,
the parallel-chord form of Pappus forces commutation of units. For
integer quaternions the line through the first two crosses evaluates
to twice 1−j on the third. An inverse calculation rules out every
nonzero common line.

For a symmetric transfer matrix with diagonal a and off-diagonal b,
the periodic partition function is (a+b)ᴺ+(a−b)ᴺ. Positive weights
give a strict gap in magnitude for every positive chain length. This
excludes a crossing of the dominant eigenvalues. For any positive
integer k, once N ≥ k(a+b)² the squared error relative to (a+b)ᴺ
is at most 1/k for positive integer weights. The convergence proof
does not address real free-energy analyticity.

The duality calculation takes exp(2K)=p/q and sends it
to (p+q)/(p−q), giving the cleared product of the two hyperbolic sines.

The discrete Green identity keeps the boundary flux. Closing the end
of the chain yields symmetry, orthogonality at distinct eigenvalues
and Rayleigh bounds from row estimates. Finite transforms retain the
endpoint terms for shifts and Heaviside inputs. Convolution becomes a
product for finite support.

## Fabrication and materials

Doubling numerical aperture halves the Rayleigh width and quarters
the focus budget at fixed wavelength and process factors. Mask
corrections act on a linear bias, and interference uses two field
components so phase reversal cancels both.

The laminate sums store A, 2B and 3D. A reflected stack reverses ply
order and sends each interval [l,u] to [−u,−l]. Equal stiffnesses on
mirrored plies make the coupling vanish. A two-ply stack gives
2B₁₁=−32. The Tsai–Wu proofs distinguish positivity of the quadratic
part from the sign of the full index with a linear bias.

Mass and solute conservation uniquely determine the two lever fractions
on an ordered tie line. Extrapolation can give a negative fraction.
The Hertz calculations take the integrated profile laws as inputs.
The spherical peak is 3/2 times the mean. For a circle-constant
parameter between 3 and 22/7, the cylindrical ratio lies between
14/11 and 4/3. Archard wear adds over segments at fixed hardness.

## Replay

From the repository root run

```bash
python3 -I -B scripts/verify_lean_packages.py --package exact-cert-foundations-9-lean --build
```

The verifier builds a temporary copy with warnings treated as errors,
compares [VerifyAxioms](VerifyAxioms.lean) output byte for byte with
the [manifest](axioms_manifest.txt) and replays all six targets with
`leanchecker --fresh`.
