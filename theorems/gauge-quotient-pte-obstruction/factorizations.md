# Which orbits does a contraction identify?

[`GaugeMatrix.lean`](../../packages/gauge-quotient-weightspace-lean/GaugeMatrix.lean) works with finite rectangular matrices, indexed by `Fin`, over scalars with the stated commutative semiring identities. The file proves associativity via finite sum interchange and proves the identity laws entry by entry. The relation $A\simeq_m B$ denotes equality at every index. This avoids function extensionality. Here $T$ denotes transpose, written `tr` in that file. Trace is `Gauge.Traces.trace`.

## Actions and orientation

Let $X$ have shape $m\times k$ and $Y$ have shape $k\times n$. Each element of GL carries $g$ and its two-sided inverse. The action is
$$
 (X,Y)\longmapsto (Xg^{-1},gY),\qquad (Xg^{-1})(gY)=XY.
$$
The declarations `group_laws`, `act_id`, `act_comp`, `act_inv` and `invariant` establish the group laws, action laws and cancellation. In particular the coordinate choice for $W_2 W_1$ has $X=W_2,Y=W_1$. The general GL action on this product need not preserve a nonlinear activation between the factors. See [the hidden-unit quotient](orbit.md) for the smaller monomial action.

For attention use independent $g,h$ and set
$$
 Q'=g^{-T}Q,\quad K'=gK,\quad V'=Vh^{-1},\quad O'=hO .
$$
The theorem `attention` proves both products agree simultaneously. When $g$ is orthogonal, $Q'=gQ$ as in `rotate`. The numerical value rotation $R$ uses $h=R^T$. With row tokens $Z$, the block depends on $ZQ^T KZ^T$ and $ZVO$, so preserving the products preserves every row softmax and value aggregation. This last substitution is a mathematical consequence for the specified block. The Lean library stops at the algebraic identities.

## Separation in Lean

For `Full (X,Y)`, take $A,B$ with $AX=YB=I_k$. Over a field these exist precisely at full inner rank. For a second such pair $(U,V)$ let $CU=VD=I_k$. If $XY=UV$, then $XAU=U$ and $UCX=X$ by multiplying the products by right inverses. Thus $g=CX$ and $g^{-1}=AU$ are mutual inverses, $Xg^{-1}=U$, and $gY=V$. This gives both directions of `separation`. The orbit invariant is complete here. Any invariant must consequently take the same value on factorizations of the same product in this stratum.

Orthogonal equivalence requires more information. The pairs $(1,2)$ and $(2,1)$ have product 2 and different second-factor Grams. On the full stratum, `orthogonal_separation` proves that equality of both $XY$ and $Y^T Y$ is necessary and sufficient. Indeed $V=gY$ implies $VB=g$, so $g^Tg=B^TV^TVB=B^TY^TYB=I$. The second-factor Gram can be dropped for GL but is essential here.

## Outside the full stratum

The pairs $(0,1)$ and $(1,0)$ have equal product but cannot be GL-equivalent, since no invertible basis change moves the zero left factor. [Finite examples](../../packages/gauge-quotient-weightspace-lean/GaugeExamples.lean) check the scalar obstruction calculations. For wider factors the images of $X$ and kernels of $Y$ are preserved. Neither information is generally recoverable from $XY$ alone.

For clarity, the following extension over finite-dimensional real spaces is an argument on paper. A complete unrestricted GL invariant is $(XY,\operatorname{im}X,\ker Y)$. To see sufficiency, suppose these agree with the data of $(U,V)$. The assignment $Yz\mapsto Vz$ is an isomorphism of the two inner images by kernel equality. It intertwines $X,U$ by product equality. It maps $\operatorname{im}Y\cap\ker X$ onto $\operatorname{im}V\cap\ker U$. Extend this map to the whole kernels by matching bases of complements in the kernels, whose dimensions agree by image equality. On the remaining complement lift the same basis of $\operatorname{im}X/\operatorname{im}(XY)$ through $X$ and $U$, and map corresponding lifts to one another. The resulting invertible $g$ satisfies $gY=V$ and $Ug=X$.

For unrestricted orthogonal equivalence over the reals the Gram of the concatenation $[X^T,Y]$ is complete. Equal Grams induce a well-defined isometry of column spans by equality of the squared norm of every linear combination. Matching orthonormal bases of their complements extends this to the inner space. These two extensions are separate from the mechanically checked full-rank results.
