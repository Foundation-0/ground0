# Checking a sign without trusting the optimizer

The exported network has integer affine coefficients. A raw real input x in [−128,128]ᵈ represents x/128. All weights are integers divided by 32 and the k-th bias is an integer divided by 128 × 32ᵏ, starting at k = 1. Positive homogeneity of ReLU lets every intermediate be computed in its own raw scale, so there is no division or rounding between layers. A real-box identity includes every rational and integer point.

## Derivation

Consider one preactivation z = aᵀv + b. Vector v concatenates the input and every preceding hidden output in layer order. On a prefix with valid inequalities A v ≤ r the exact invariant is

```
λ ≥ 0, λᵀ A = s aᵀ, λᵀ r + s b ≤ 0  ⇒  s(aᵀv + b) ≤ 0.
```

Use s = +1 for dead, −1 for active. Both substitutions agree at zero. The checker chooses dead first if both root signs are certified. Each trained active unit is strictly positive at the origin, as checked by `bounds.py`. A strictly positive and a strictly negative real input prove a genuine sign change. Exhausting the split budget without a complete proof leaves an open ReLU in place. Inconclusive and witnessed open cases are distinguished in the replay statistics.

The trusted generator of **constraints** is `prefix` in `replay.py`. Its only inputs are the model and depth. The bounds of an affine row on independent predecessor intervals are obtained by summing endpoint minima and maxima term by term. Those bounds stay valid over a subset, regardless of any dependence. Applying max(0,·) to the endpoints gives the next coordinate bounds. Induction from the input box makes every row below a consequence of the original graph.

1. For each input, append vᵢ ≤ 128 then −vᵢ ≤ 128.
2. For every predecessor ReLU y = max(0,z) in layer and unit order, compute IBP bounds L ≤ z ≤ U. Append y ≤ max(0,U), −y ≤ −max(0,L), and z − y ≤ 0, moving constants to the right.
3. For U ≤ 0 the upper coordinate row already forces zero. Otherwise append y ≤ z when L ≥ 0. In the crossing case append (U−L)y ≤ U(z−L). This secant holds for z ≤ 0 because the right side is nonnegative and for z ≥ 0 because L(z−U) ≥ 0.

All indices start at zero. A proof stores a sorted sparse list of pairs `[row_index, "positive numerator/denominator"]`, omitting zero multipliers and writing integers without a denominator. `proofs[layer][unit][method]` contains the upper bound for z followed by that for −z. The checker recomputes λᵀr + sb. An LP record additionally contains a feasible primal vector with exactly matching score. This establishes the optimum of that relaxation even when it does not decide the sign.

For example, unit 3 of layer 0 in `d2_margin_s1_w16` has z = x₀ + 3x₁ + 1680. Rows 1 and 3 bound −x₀ and −x₁. With multipliers 1 and 3, the upper bound on −z is 128 + 384 − 1680 = −1168. The primal point (−128,−128) attains it. ReLU(z) is z everywhere in the box.

## Three ways to find multipliers

* **IBP** uses the corresponding coordinate bound for each signed coefficient of the target.
* **Linear** uses CROWN-style upper back-substitution. A positive coefficient uses the secant or exact stable upper row. A negative coefficient on an unstable unit uses either y ≥ 0 or y ≥ z. Try slope zero throughout, slope one throughout and the per-unit choice one when U ≥ −L. Take the best valid bound including IBP independently for each direction.
* **LP** uses a fraction-free simplex dictionary. At x = (−128,…,−128), evaluate exact downstream activations. For each variable choose its tight lower bound or y ≥ z if z is positive. Their slacks give nonnegative coordinates via a unit triangular change of basis. The remaining slacks start feasible. Bareiss integer pivot updates share a positive denominator. Pricing switches to Bland's rule after an initial Dantzig phase. Optimal objective coefficients on nonbasic slacks give the dual multipliers. If a relaxed optimum does not prove a sign, evaluate its input through the actual network for a strict counterexample.

An LP upper bound can remain positive when the true upper bound is negative. A split selects an unstable y with a positive relaxation gap, appending y ≤ 0 or y ≤ z in the two children. The cases cover the ReLU graph including the shared boundary. Dual simplex restores feasibility. A `refine.tree` node identifies the variable and carries exactly two cases. Each leaf proves the desired sign or emptiness by λ ≥ 0, λᵀA = 0, λᵀr < 0. The checker reconstructs the appended rows along the path. No parent is accepted until all leaves check. The cap is 256 splits per direction on trained models and 128 in stress probes. Budget exhaustion cannot authorize elimination.

For instance, in layer 1 of vanilla ellipse seed 1, unit 14 has a root LP upper bound of 430908391092459/3415792640. Its true maximum by independent polygon enumeration is −17233891/398. Branching closes this gap for sign purposes. Neither the simplex tableau nor any floating-point tolerance is part of the trusted proof checker.

## Scope

ReLU networks can be described as differences of two convex piecewise-affine functions. For an affine combination of such pairs, distribute positive coefficients to their corresponding sides and swap sides for negative coefficients, splitting the constant as well. For f = g − h, the next ReLU is max(g,h) − h. This gives the tropical construction without expanding all affine pieces. Our implementation works on the associated inequalities and activation graph. A successful sign proof removes one globally unnecessary kink. Other kinks can cancel, be disconnected or share an output formula. The procedure makes no global minimality claim.
