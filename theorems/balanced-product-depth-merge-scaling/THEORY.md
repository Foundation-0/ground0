# First-principles derivation · Why can removing a product error increase loss?

Write $u=1-t$, $\bar x=ux_A+tx_B$ and $\Delta x=x_B-x_A$. Compare paths that start at the same function A and finish at the same function B. The depth-2 identities and the ordered-product construction below use exact arithmetic. [Fraction checks](exact.py) cover finite witnesses, including the depth family and the attention counterexample.

## Layer 1 · What would count as a strict win?

For one sample, let $z$ denote logits and $y$ the target. Cross-entropy is $\log\sum_j\exp(z_j-z_y)$. At a common $t$ the endpoint terms cancel between barriers. Lowering every wrong-minus-right margin weakly, and one strictly, suffices to win. In binary classification on one sample this criterion is necessary too. Reversing the label reverses the strict comparison.

Take a unit at input one, incoming and outgoing weights both one, and scale them to $2,1/2$. Subtract $17/16$ from its contribution and use this as the wrong logit against a true logit of zero. The endpoints and any exactly paired path yield $-1/16$. Linear interpolation yields $+1/16$ at the midpoint, losing both accuracy and CE. The example works with or without ReLU. **Joint already removes a correctly matched positive rescaling.** This strict example concerns a remaining gauge mismatch. An alignment that recovers A makes the linear path constant too.

## Layer 2 · Why can pairing help?

Write $M=UV=L^\top R$. Multiplication gives
$$
\bar U\bar V-\overline{UV}=-ut\,\Delta U\,\Delta V.
$$
With B equal to $(UD^{-1},DV)$ relative to A, the defect is $ut\,UD^{-1}(D-I)^2V$. With $U$ injective and $V$ onto, one interior zero is equivalent to $(D-I)^2=0$. A shear may already be exact. Even a commuting positive scalar can fail.

For $D+I$ invertible use $C=(D-I)(D+I)^{-1}$ and $H(t)=(I+tC)(I-tC)^{-1}$. The pair $(UH^{-1},HV)$ multiplies exactly wherever $I\pm tC$ are invertible. $D=-2I$ has a pole at $1/3$. Positive diagonal gauges stay positive. Orthogonal endpoints in different determinant components have no continuous orthogonal interpolation. A single Cayley chart also excludes a half-turn with eigenvalue $-1$.

The essential cancellation holds for **any** invertible lift. Suppose the B factors have been expressed as $(U_*D^{-1},DV_*)$. A paired lift of the chord to $(U_*,V_*)$ multiplies to
$$
[(uU+tU_*)H^{-1}][H(uV+tV_*)]=(uU+tU_*)(uV+tV_*).
$$
In the stored row convention the code applies $G$ to $L$ and $G^{-\top}$ to $R$, so $D=G^{-\top}$ in this formula. For $\det G>0$ in two dimensions the tested chart condition is $\operatorname{tr}G>-2\sqrt{\det G}$. This excludes precisely a negative real eigenvalue pair. Indeed, multiplying $I\pm tC$ by $G+I$ gives $(1\pm t)G+(1\mp t)I$. A zero eigenvalue in either expression would require a nonpositive real eigenvalue of $G$. The same condition holds for the inverse transpose. Only the change of representatives can improve that product. Adding mutually inverse time-dependent gauges to an unchanged chord has zero effect. For independent seeds $U_*,V_*$ can still differ from $U,V$.

ReLU commutes with positive diagonal scaling and permutations. A shear can change signs. For fixed input $x$, write $h=[ax]_+$ and $g=\bar h-[\bar a x]_+$. The straight unit has defect $-ut\,\Delta w\,\Delta h-\bar w g$. For a crossing from $-1$ to $1$, $g=\min(t,1-t)$. Removing the bilinear term leaves the gate term. At depth, the input to each gate may itself move.

### What does the polar path preserve?

Write each full-row-rank stack $[L\ R]$ as $P U^\top$ with $P$ the positive square root of its row Gram and $U$ a frame with orthonormal columns. Call the other frame $V$. With $X=U+V$, $Y=V-U$, assume $X$ has full column rank and put $W=(X^\top X)^{-1}X^\top$. Then $X^\top Y$ is skew, so
$$
K=YW-(YW)^\top-W^\top(X^\top Y)W
$$
is skew and $KX=Y$ since $WX=I$. Thus $(I-tK)^{-1}(I+tK)U$ remains orthonormal and arrives at $V$. The interpolated positive factor stays positive by convexity. This is an ambient orthogonal Cayley path with linear SPD interpolation. It imposes neither constant geodesic speed nor a prescribed cross product $L^\top R$.

## Layer 3 · When can the product chord be realized?

For $M_t=uM_A+tM_B=P\Sigma Q^\top$, use $L_t=\sqrt{\Sigma}P^\top$ and $R_t=\sqrt{\Sigma}Q^\top$ on the nonzero singular subspaces. Joint sign flips preserve the product. The factors have equal row Grams. This realizes the chord at width $k$ **iff** $\operatorname{rank} M_t\le k$. This is a pointwise statement. SVD coordinates can jump at crossings. Vertically stacking $\sqrt u L_A$ over $\sqrt t L_B$ and likewise for $R$ gives a continuous exact realization with separate endpoint slots.

Two rank-two products can sum to rank four. Take orthogonal coordinate projectors on disjoint two-planes in four dimensions. At $0<t<1$ the singular values are $u,u,t,t$ in some order. The least possible squared Frobenius error at width two is $2\min(u,t)^2$. In general the optimum at width $k$ is $\sum_{i>k}\sigma_i^2$ in descending order. Projecting onto any candidate's column space captures at most the first $k$ squared singular values because the projection weights of left singular vectors lie in $[0,1]$ and sum to at most $k$. Truncation attains the bound. Keeping four rows suffices for two width-two endpoints. The attention temperature must retain the original $\sqrt{2}$ divisor.

**Why can a perfect product chord lose?** Consider one scalar head, query one and context tokens $+1,-1$. Denote score and value products by $m,n$. Its output is $n\tanh m$. For both products let the factor pair move from $(1,1)$ to $(2,-1/2)$. Both endpoints output $\tanh 1$. At the midpoint the exact products are both zero. Linear factors give both products $3/8$. Thus
$$
0 < (3/8)\tanh(3/8) < \tanh 1.
$$
Using the output as the true logit against zero, the exact product path has a strictly **higher positive** midpoint CE barrier than the linear path. This example has no rank obstruction. The loss difference comes from the interaction between attention probabilities and values.

## Layer 4 · Does depth force quadratic drift?

For compatible layers in input order write $F(t)=(A_L+tE_L)\cdots(A_1+tE_1)=\sum C_rt^r$. Each $C_r$ sums words containing exactly $r$ increments, respecting order. Then
$$
F(t)-\bar F=-ut\sum_{r=2}^L (1+\cdots+t^{r-2})C_r .
$$
The scalar polynomials have distinct degrees. Chord exactness throughout is equivalent to $C_2=\cdots=C_L=0$. Equal endpoints also force $C_1=0$ on an exact path. For affine ReLU layers augment coordinates for biases and apply polynomial equality against the global chord on each fixed-mask interval. Softmax does not obey this polynomial identity.

For invertible square bases put $P_i=A_i\cdots A_1$, $P_0=I$ and $N_i=P_i^{-1}E_iP_{i-1}$. If the product is constant, $\prod_{i=L}^1(I+tN_i)=I$. The inverse of each factor is the cyclic product of the other $L-1$ factors. Its formal power series coefficient at degree $L$ is $(-N_i)^L$, hence **$N_i^L=0$**. This necessity assumes constant products. It need not apply to unrelated endpoints, rectangular networks or losses alone.

* **Sharp at depths 2, 3 and 4.** In width $L$ let $J$ be the upper shift. Take input-first increments $E_{L-1,L},\ldots,E_{12},-J$ with identity bases, where $E_{ij}$ are matrix units. Before the last factor the product is $\sum_{r=0}^{L-1}t^rJ^r$. Multiplying by $I-tJ$ gives $I$, and $J^{L-1}\ne0$.
* **Insufficient.** At depth three, reverse the first two increments and replace the last by $-J+J^2$. The result is $I+utE_{13}$ with all cubes still zero.
* **Conditional upper bound.** In spectral norm with $\|A_i\|\le1$, $\|E_i\|\le\epsilon$, the defect is at most $ut\binom L2\epsilon^2(1+\epsilon)^{L-2}$. Count the $\binom Lr$ words and use $r-1\le\binom r2$. The quadratic envelope is useful for bounded $L\epsilon$. Failure of nilpotence supplies no universal magnitude or CE lower bound. Starting from scalar ones, change two layers to $1+c,1/(1+c)$ with $c>0$, leaving all others untouched. Both increments remain nonnilpotent at every depth. The defect $ut c^2/(1+c)$ is arbitrarily small and independent of $L$.

### A sharp ordered example with all increments square-zero

At $L=4m$ let $X=E_{12}$, $Y=E_{23}$, $Z=XY=E_{13}$, so $YX=0$. Use identity bases and **$m$ copies of each** increment, in input order,
$$
aX,\qquad aY,\qquad -aX,\qquad -aY+ma^2 Z .
$$
Each increment squares to zero. For $ma\le1$ and $a>0$, their norms are at most $\sqrt2 a$. Multiplying the four groups gives $F(t)=I+m^2a^2ut Z$. The last group's linear term $m^2a^2t Z$ cancels the ordered term $-m^2a^2t^2 Z$ only at the anchors. This realizes quadratic drift in depth even under stronger individual nilpotence. The obstruction applies to straight factors.

Let $D_i$ be the prefix products at $t=1$. Each is upper unitriangular, so all corresponding Cayley charts are regular. Use $H_i(t)$ from $D_i$, with $H_0=H_L=I$. Replacing layer $i$ by $H_iH_{i-1}^{-1}$ preserves both endpoints and telescopes to identity at every $t$. This linear construction generalizes to gauge-related bases via $H_i A_i H_{i-1}^{-1}$. A ReLU between layers also requires the interface action to commute with the gate.

## Bedrock

Rank limits which products can exist at a fixed width. Ordered multiplication determines which of those products a straight segment realizes. Exact inverse pairing cancels compatible internal changes of basis. Neither operation controls the class margins after softmax, moving gates and residual addition. A strict loss claim therefore needs a margin argument or measured paired losses.
