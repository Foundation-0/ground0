# Bedrock theorems

A standalone Lean 4.36.0 library of exact results on sign matrices, pinned distances, divided differences, mode detection and matrix products. The library starts from `Init` and has no package dependencies. Import `BedrockTheorems` for the complete development.

## Main statements

### Sign matrices and the Barba test

[HadamardBarba](BedrockTheorems/HadamardBarba.lean) uses the frame width $n$ as its index. The proposed completion has order $N=n+1$. The squared Barba bound at order $N$ is

$$B(N)^2=(N-1)^{N-1}(2N-1)=n^n(2n+1).$$

* `Bedrock.Frame.hadamardPower` proves $M(2h^d)=2h^d$ given a sign Hadamard matrix of order $h\ge2$ and $d\ge2$. `Maximum` includes an attaining packing and a bound on **every** packing with absolute pairwise row inner products at most two. `columnLift` takes the column Gram convention. `powerRealization` proves the squared determinant of the lifted matrix equals $n^n$.
* The upper bound is internal. For one excess row and $4\mid n$, $n>4$, [parity](BedrockTheorems/ParityBound.lean) controls the column defect after subtracting a signed rank-one matrix. The [overlap estimate](BedrockTheorems/Overlap.lean) excludes a zero switching score. [Completion](BedrockTheorems/Completion.lean) constructs switched rows with Gram $nI+J-pp^T$ and proves $(\sum p_i)^2=2n+1$. Restriction handles arbitrary excess. A square root would give $k(k+1)=h^d$, which [powerSplit](BedrockTheorems/PowerArithmetic.lean) and the gap between consecutive powers rule out.
* [BarbaGram](BedrockTheorems/BarbaGram.lean) proves the determinant and cofactor formulas for $nI+J$ by signed Laplace expansion. `signAttainment` applies the determinant formula to sign realizations.
* For $n=2^tp^a$, $t\ge2$, $a\ge1$ and odd prime $p$, `classify` proves that $B(n+1)^2$ is an integer square exactly if $a=1$ and $p=2^{t-1}\pm1$, or $(t,p,a)=(4,3,2)$. The equivalent [square test](BedrockTheorems/PrimePower.lean) is $2n+1=r^2$. At width 144 the root is 17. Design existence at that width remains open here.

### Three apices over a pinned face

[ThreeApexConsistency](BedrockTheorems/ThreeApexConsistency.lean) treats the three missing edges of $K_6-K_3$. Each pair uses one $K_5-e$. The measured residuals retain a common Gram factor so that all identities are polynomial. For a nondegenerate base the factor can be cancelled.

`Bedrock.Apex.triangle` needs only commutative associative multiplication. The signed rank-one data obey $r_{12}r_{13}r_{23}=q_1q_2q_3$. The determinant reduces under the three pair tests to twice the cycle defect. Over the integers, `consistency` proves both directions with representability of each diagonal as a signed square. The proof includes zero heights. Unit diagonals with edges $(1,1,-1)$ pass every pair test and have determinant $-4$. The two distance fixtures recover $\{0,2\}$ and $\{17,41\}$ in the original squared units.

### Divided differences and power gaps

[DividedDifferenceGap](BedrockTheorems/DividedDifferenceGap.lean) uses common integer denominators for exact rational comparisons. In `Bedrock.Differences`, `barycentric` relates the weighted observation to the power recurrence. `confluent` gives the normalized binomial coefficient at repeated nodes. `polynomialKernel` and `secantKernel` identify the degree-at-most-$k-2$ fit condition. `projectionBound` proves the weighted minimum by completing the square.

Write $Q=q+1$, $P=Q+d+1$. The positive quotient in `mixedFactor` controls
$$Q(x^P-m^P)-Pm^{P-Q}(x^Q-m^Q).$$
`shellMargin` gives the signed contrast identity. `shellSeparation` and `gridSeparation` give explicit lower bounds, and `rationalSign` proves invariance under changing positive denominators. `thresholdSign` compares the envelope value at a supplied positive stationary point to the coefficient threshold. These are algebraic sign certificates. They do not require representing irrational roots.

### Active modes

[LoewnerModeDetector](BedrockTheorems/LoewnerModeDetector.lean) uses [a list-indexed determinant](BedrockTheorems/Determinant.lean). Its multiplication and rank-drop lemmas are proved by alternating contractions. For $r$ supplied modes, `Bedrock.Modes.hankel_factor` gives $\prod w_i\,V(z)^2$ for moments $\sum w_i z_i^k$. For $g(t)=b+\sum w_i/(t+z_i)$, `loewner_factor` clears the denominators in

$$\det\left[\frac{g(x_i)-g(y_j)}{y_j-x_i}\right]
=\frac{V(x)V(y)V(z)^2\prod w_i}{\prod_{i,j}(x_i+z_j)(y_i+z_j)}.$$

Rational poles and nodes use homogeneous pairs. The entries avoid poles and each sampling list has distinct nodes. The two lists must also be disjoint to compute the cross differences from observations. Under these hypotheses nonvanishing is equivalent to distinct modes and nonzero amplitudes. The $r$ by $r$ Loewner test uses $2r$ observations. The larger determinant vanishes identically by rank. Measuring that larger minor afresh generally uses $2r+2$ observations, or $2r+1$ moments for Hankel. The four samples of $1/(t+1)+2/(t+2)$ on $(1,3)$ and $(2,4)$ give exactly $1/5400$.

### Chords and orthogonal transport

[CayleyMergeLaw](BedrockTheorems/CayleyMergeLaw.lean) works in a unital associative ring, with products in list order. `BedrockTheorems.Merge.chordCriterion` proves that all ordered coefficients of degree at least two vanish exactly when the product follows its endpoint chord on an infinite set of central parameters with cancellable differences. For equal endpoints, `chordNilpotent` proves $N_i^L=0$ at every layer. `transportedNilpotent` handles rebasing. `sharpDepth` constructs sharp examples at every positive depth using block matrices.

Endpoint equality matters already for $1+t$. The two equal increments $-2,-2$ give a depth-two product with equal endpoints and a nonzero quadratic term. Reversing a length-three chain shows why individual nilpotence is insufficient.

For skew $A$, `cayleyPath` proves both orthogonality identities, the exact paired composition and the corresponding Gram identities wherever $I+tA$ has a two-sided inverse. Transposition supplies the other inverse. [Planar](BedrockTheorems/Planar.lean) proves the explicit rational formula, including denominator positivity and squared vector norm preservation, at every $x/y$ with $y>0$. The claim concerns exact transport and makes no shortest-path assertion.

## Verification

On Linux with the pinned toolchain, the matching `leanchecker` in `$HOME/.local/bin`, Python 3.10 or newer, and standard shell utilities, run

```sh
./scripts/check.sh
```

The script builds one target at a time under the shared lock, runs fresh kernel replay and reports peak resident memory in KiB. The [external audit](scripts/Audit.lean) inspects every package declaration, issues a literal `#print axioms` for every compiled theorem including private and generated proofs, then checks proof arguments by opening each telescope and inspecting the applied proof expression. The audit imports metaprogramming support only in this external process.

[verify_all.py](scripts/verify_all.py) compares independent exact computations with the [closed forms](scripts/formulas.py). It requires each single-site edit to give a distinct syntax tree and fail its designated mathematical check. An unrelated exception or a surviving mutation fails verification. The mutations exercise the arithmetic tests. Kernel replay checks the proofs independently. Three isolated runs, an optimized run and a warnings-as-errors run must have identical stdout. The final digest check covers every tracked file except the manifest itself.

The constructive arithmetic and polynomial evaluator follow the Apache-licensed CoreInit adaptation in SimplexCompletion. The pinned coordinate formulas also adapt its Gram calculation. All required source is included here.
