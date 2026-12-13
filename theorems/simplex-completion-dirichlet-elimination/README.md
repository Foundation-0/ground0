# Pinned simplex completion and Dirichlet elimination

Lean 4.36.0, with only `Init` and local imports. The Lake manifest has no package dependencies. Coordinates, loads and observations use integers with explicit scales. Squared distances acquire the square of the coordinate scale.

## Pinned geometry

Translate the first vertex to zero. Let `G` be the Gram matrix of the other face vectors, `d = det G`, and `p_Z` their inner products with apex Z. Polarization recovers these products from the bars.

- [Gram.lean](Gram.lean) computes the mixed Schur complement directly from coordinates. Set `H_Z = d |Z|² − p_Zᵀ adj(G) p_Z` and `M = d (|U|² + |V|²) − 2 p_Uᵀ adj(G) p_V`. Every completion satisfies `(d D − M)² = 4 H_U H_V`. The trial determinant uses twice the four-vector Gram matrix. Its vanishing is equivalent to this polynomial when d is nonzero.
- [Branches.lean](Branches.lean) proves the factorization over a commutative domain with nonzero four, and supplies an integer instance. With height witnesses, the only distances are `μ ± 2 h₁ h₂`, where `μ = M/d`. Their signed gap is `4 h₁ h₂`. They coincide precisely when the height product vanishes. This algebra also applies over the reals. No construction of the real numbers or extraction of square roots is required.
- [Dimension.lean](Dimension.lean) proves the two directions of attainability for a face of dimension n in dimension n+1. It uses a symmetric face form with a supplied scaled left inverse, for example an adjugate with nonzero determinant. It recovers both projections and constructs the second representative by reflection. A normal of either unit sign gives the same unordered formula.
- [Witnesses.lean](Witnesses.lean) verifies the following values from the bars. Both Euclidean branches in each row are regular. The FCC value zero coalesces two terminals and is excluded by the physical lattice. Four ordered sign choices give two squared distances.

| Pinned instance | d | Squared heights | μ | D | Absolute Jacobian |
| --- | ---: | --- | ---: | --- | ---: |
| FCC split #117 | 8/9 | 1/2, 1/2 | 1 | 0, 2 | 256/9 |
| Support #23 | 441000000 | 36/25, 25 | 29 | 17, 41 | 169344000000 |

The actual six-row squared-distance Jacobian has squared determinant `4096 H_U H_V`. Cramer's rule proves that its kernel is trivial on the regular branches. In Lorentz signature (−,+,+), the spacelike and timelike examples have respective distance sets {−7,1} and {1,9}. On the null plane, the same nine readings allow every `6i − 5` for integral i. Polarization survives there, while the inverse fails.

[EdgeSplit.lean](EdgeSplit.lean) expands the new pin columns by minors. Given numerator weights a,b,c,d with sum s, the signed multiplier is `−8 det(B) c d / s²` in the selected order. The general chart takes the cofactor column of the retained system and requires it to annihilate the five retained terminal rows. The concrete pinned chart constructs this column and proves compatibility. Signed weights are allowed for the identity. Positive arm springs need separate positivity conditions.

### Law 4 scope of counting

[SimplexCompletion.lean](SimplexCompletion.lean) exhibits four regular labelled placements of the support in one pinned chart. [Counts.lean](Counts.lean) injects a product of parent and branch indices into the extension family. Its induction proves

`R(5 + 4k + 5j + r) ≥ 4 · 64^k · 144^j · 2^r`.

The theorem assumes a compatible base, simultaneous regular extensions in a common host for each step, and an upper capacity R for finite families on the final hosts. The concrete support discharges the base for its own catalog. Geometric existence of the 64- and 144-choice blocks, compatibility along an arbitrary chain and identification of R with the external maximum remain inputs.

## Elimination on three samples

[DirichletElimination.lean](DirichletElimination.lean) uses positive gaps a,b and `L = bY₁ − (a+b)Y₂ + aY₃`. For the adjacent secant slopes, the uniquely minimizing common slope is `(Y₃ − Y₁)/(a+b)`. The minimum V is nonnegative and `ab(a+b)V = L²`. The proof compares the minimum to every rational trial.

The balanced interval probe gives `Δ₁₃ = 4(a+b)L` and a null moment. Its sign tests nonincreasing slopes in `(r³, r²H)`. Three CAD anchors give signed double area L and `L = −C Δ` for quadratic coefficient C and measurement determinant Δ. Neither timelike inversion nor a positive-definite fit follows from these statements.

[Counterexample.lean](Counterexample.lean) derives the relaxed FCC loads from equilibrium. At equal budget, with hydrostatic decoupling and a 2:1 arm ratio, dropping bulk equality allows `9K/(Eρ) = 1056/1073` and `C₆₆/(Eρ) = 176/3219 > 1/24`. The stronger optimum statement requires bulk equality.

## Verification

Run on Linux with Lean 4.36.0, util-linux, Bash and Python 3.10 or newer.

```sh
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
```

At source commit `3a7242d86eae` (recorded in [`VERIFICATION.log`](VERIFICATION.log)), all ten modules (`965` declarations, `388` theorems with literal `[]` axioms, `223` `Prop` binders, `0` unused) built with `-DwarningAsError=true` and passed `lake env leanchecker --fresh SimplexCompletion --verbose` (`rc=0`). A separate temporary Lean metaprogram inspects the compiled library. It checks transitive dependencies of all declarations and syntactic occurrence of each proposition argument after applying the proof to its full telescope. This last test does not establish logical minimality.

[verify.py](verify.py) independently uses integer and Fraction arithmetic, pivoted elimination, finite differences of measured distances, bordered Cayley–Menger determinants and normal equations. Each refusal has a good control and an isolated bad transcript. The mutation suite deletes and inverts each guard, then checks the exact failure site. Three isolated Python modes must produce byte-identical output.

[Arithmetic.lean](Arithmetic.lean) contains the standalone arithmetic layer adapted from the Apache-2.0 sources CoreInit.NatArith and CoreInit.IntDiffRing at revision `d6818b944ad1898f7b24c1a0ffb84f5fd57b0344`. The source header records the changes. See [LICENSE](LICENSE).
