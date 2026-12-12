# When a straight line in weight space is constant in function space

## What the theorem covers

Fix endpoint $A$ and let $B$ be any copy obtained by permuting and positively rescaling ReLU units, permuting heads and independently changing the two orthogonal bases inside each head. **The joint matcher can return exactly $A$ as the transformed $B$, even with duplicate units, zero weights and singular heads.** Thus the line segment is constant at every real interpolation parameter. This is a statement in exact arithmetic. It requires the listed symmetries and the matching cost below. Two networks can have identical predictions for other reasons.

For short, $t=\alpha$, $u=1-t$, $\Delta x=x_B-x_A$ and $\bar x_t=u x_A+t x_B$. Subscript $t$ denotes evaluation at interpolated weights. After a matching, $B$ always refers to the transformed endpoint. A useful distinction is that interpolating weights and taking the chord of a derived quantity generally give different answers.

The two identities in the receipt are reproduced here. The first midpoint expression assumes the two versions of the unit differ only by positive scale $s$.

> ReLU gives e(t)=-t(1-t)Δw Δh-w_t g_t and e(1/2)=(s+1/s-2)w h/4 after correct permutation.
>
> For M=LᵀR, M_t-M̄_t=-t(1-t)ΔLᵀΔR and M₁/₂-M̄₁/₂=-ΔLᵀΔR/4.

The gauge notation hides a group-law detail. Permutations reorder the corresponding scale or basis slots under conjugation. For width $d$, $H$ heads and latent dimension $k$, the block actions form
$(\mathbb R_{>0}^d\rtimes S_d)\times((O(k)\times O(k))^H\rtimes S_H)$
with the usual coordinate actions. One rotation couples query to key and the other couples value to output. The direct product of the two outer blocks applies because their external feature coordinates stay fixed.

## ReLU with arbitrary pairing

A unit has incoming row $a$ including bias, homogeneous input $x$, and outgoing vector $w$ (one row of the stored output array). Put $p=ax$, $h=[p]_+=\max(p,0)$. For any pairing, including a mistaken permutation, let $g_t=\bar h_t-[\bar p_t]_+$. At fixed input, adding and subtracting $\bar w_t\bar h_t$ gives

$$
e(t)=\bar w_t[\bar p_t]_+ - \overline{wh}_t
=-ut\,\Delta w\,\Delta h-\bar w_t g_t.
$$

Indeed, expansion of the product of two chords contributes the first term. The ReLU chord gap vanishes when $p_Ap_B\ge 0$. Otherwise it equals $\min(u|p_A|,t|p_B|)$, by splitting the positive and negative parts of the two summands in $\bar p_t$. In particular

$$
e(1/2)=-\frac{\Delta w\,\Delta h}{4}
-\frac{w_A+w_B}{4}\mathbf 1_{\{p_Ap_B<0\}}\min(|p_A|,|p_B|).
$$

Sum over matched slots. A linearly interpolated final bias adds no error. A permutation of $B$ leaves the endpoint sum unchanged, so the formula applies directly to naive pairing too.

If $a_B=s a_A,\ w_B=w_A/s$ with $s>0$, positive homogeneity makes the gap zero. The interpolated unit contributes

$$
(u+ts)(u+t/s)wh
=\big[1+ut(s+s^{-1}-2)\big]wh,\qquad
e(1/2)=\sinh^2\!\big((\log s)/2\big)\,wh,
$$

where $w,h$ refer to $A$. A single unit has maximum error norm at $1/2$. Different units may cancel. The multiplier alone says nothing about classification loss.

### Canonical balancing and the lift back to A

Let $r=\|a\|_2$, $v=\|w\|_2$ and $D_s(a,w)=(sa,w/s)$. For $rv>0$ choose $d^*=\sqrt{v/r}$. The two norms then both equal $\sqrt{rv}$. This is the unique minimizer of $d^2r^2+v^2/d^2$ by the equality case of the arithmetic-geometric mean inequality. For $r>0=v$ use $1/r$, for $v>0=r$ use $v$ and for a zero pair use $1$. These extensions pick representatives on one-sided orbits where no finite norm minimizer exists.

For every nonzero pair, $d^*(D_s(a,w))=d^*(a,w)/s$. Thus the **balanced pair** is invariant and the balancing factor itself transforms inversely. Use squared distance between balanced pairs in the assignment. After pairing $i$ with $j$, apply $D_{d^*_{Bj}/d^*_{Ai}}$ to $B_j$. Equal balanced pairs then give exactly $A_i$. For unrelated endpoints, applying the fixed $A$-side balancing to the entire lifted path yields the line between balanced representatives, with the same function at each $t$.

## Attention, including changes of softmax weights

Use query rows $X$ and context rows $Y$. Each latent factor has $k$ rows. Write $Q,K,V,O$ in stored orientation, so $M=Q^\top K$ and $N=V^\top O$. The latter is the usual value-times-output matrix with value projection written in row-input convention as $W_V=V^\top$, $W_O=O$. One head computes

$$
C= X M Y^\top/\sqrt{k},\quad S=\operatorname{softmax}_{\rm row}(C),\quad
Z=Y N,\quad F=S Z.
$$

The complete attention output sums heads. This equals concatenation followed by the corresponding blocks of the output projection. For either pair $(L,R)=(Q,K)$ or $(V,O)$, direct expansion gives

$$
L_t^\top R_t-\overline{L^\top R}_t=-ut\,\Delta L^\top\Delta R.
$$

Thus $C_t=\bar C_t-ut\,X\Delta Q^\top\Delta K Y^\top/\sqrt{k}$ and $Z_t=\bar Z_t-ut\,Y\Delta V^\top\Delta O$. Set $S_t=\operatorname{softmax}_{\rm row}(C_t)$. The exact output error is

$$
F_t-\bar F_t=S_t(Z_t-\bar Z_t)+(S_t-\bar S_t)\bar Z_t-ut\,\Delta S\,\Delta Z.
$$

This follows by inserting $S_t\bar Z_t$ and $\bar S_t\bar Z_t$. At the midpoint it is
$-S_{1/2}Y\Delta V^\top\Delta O/4+
(S_{1/2}-\bar S_{1/2})\bar Z_{1/2}-\Delta S\,\Delta Z/4$,
where $S_{1/2}$ uses the score correction above with $ut=1/4$. Sum the formula over any head pairing. It includes changes of attention probabilities even when endpoint probabilities agree.

If $(L_B,R_B)=(P L,P R)$ for $P\in O(k)$, the two endpoint products coincide. The product error simplifies to

$$
-ut\,L^\top(P-I)^\top(P-I)R.
$$

For a planar rotation by $\phi$, the midpoint product is $\cos^2(\phi/2)L^\top R$. A half-turn can erase a product. A reflection can erase just its component along the reflected normal. Since $\|P-I\|_2\le2$, the product error in spectral norm is at most $4ut\|L\|_2\|R\|_2$.

For the whole classifier, the attention residual $x_t$ is the query plus the head sum, augmented by the bias coordinate. Use actual endpoint activations $h_A,h_B$ and replace the ReLU gap above by $g_t=\bar h_t-[\bar a_t x_t]_+$. The same product identity for $e(t)$ holds, now without a sign guarantee on $g_t$. In particular
$\bar a_t x_t=\bar p_t-ut\,\Delta a\,\Delta x+\bar a_t(x_t-\bar x_t)$,
with $x_t-\bar x_t$ given by the sum of head errors and zero in the bias coordinate. This gives a closed form through both blocks without assuming fixed intermediate features.

## Joint Procrustes and the zero-barrier proof

For one pair concatenate $A_*=[L_A\ R_A]$, $B_*=[L_B\ R_B]$. Apply the same orthogonal matrix $P$ on the left of both $B$ factors. This preserves their product. If $A_*B_*^\top=U\Sigma V^\top$ is a full SVD, the squared cost minimized over $P$ is

$$
\|A_*\|_F^2+\|B_*\|_F^2-2\operatorname{tr}\Sigma,\qquad P=UV^\top .
$$

Indeed the cross term to maximize is $\operatorname{tr}(\Sigma U^\top P V)$ and each diagonal entry of $U^\top P V$ is at most one. For $k=2$ and cross matrix with entries $a,b,c,d$ in row order, the best rotation and reflection scores are $\|(a+d,c-b)\|_2$ and $\|(a-d,c+b)\|_2$. Each follows by maximizing a dot product over the unit circle. Taking the better score includes both determinant signs. Sum the two minimized costs for each candidate head pair before assigning heads.

A zero residual is possible exactly when $A_*^\top A_*=B_*^\top B_*$. Necessity follows by orthogonality. For sufficiency the correspondence $B_*z\mapsto A_*z$ is well-defined and isometric by the Gram equality. Extend it between orthonormal bases of the ambient spaces. This covers all ranks.

On the stated orbit, the generating permutations exhibit zero total cost for both assignments. Every minimizing assignment has zero in **each** selected term by nonnegativity. Every optimal Procrustes map then returns the exact factors of the selected reference head. The lifted balanced units likewise equal their targets. Duplicates and null-space freedom can change a minimizing transformation without changing its result. Untouched parameters, including the final bias, agree by the orbit assumption. Hence $\mathcal T(B)=A$, so $uA+t\mathcal T(B)=A$ for all $t\in[0,1]$. This proves zero deviation for every deterministic loss, prediction, accuracy, midpoint, integral and worst point on that path.

The activation variant retains this proof. An on-orbit ReLU trace on common inputs changes by a positive scalar, removed by unit normalization with zero fixed. Adding $0.01$ times the balanced weight cost ensures that zero-cost trace ties still require equal balanced pairs. The projected head factors use a common token matrix with identity columns, so a zero projected residual implies a zero weight residual. Pure feature matching on a nonspanning probe set would lack that implication.

For independent seeds, regauging $B$ still preserves the balanced or normalized unit costs up to the same permutation. A new orthogonal gauge $J$ on a candidate head pair replaces $P$ by $PJ^\top$, leaving the minimized cost unchanged and giving the same transformed factors. This applies to the projected costs too. With unique assignments and unique maximizing maps, both joint methods therefore return the same aligned endpoint under regauging, up to arithmetic error. Ties between unrelated candidates can break that conclusion. Even perfect reproducibility of an independent-seed path under regauging places no upper bound on its loss.

## What changes for GL

The invertible action is $(L,R)\mapsto(G L,G^{-\top}R)$. It preserves the endpoint product for every rank. With both factors of full row rank $k$, the product has rank $k$ and its column space is the column space of $L^\top$. Equal products thus force the two $L$ factors to differ by an invertible row map $G$. Canceling $L^\top$ gives the corresponding $G^{-\top}$ on $R$. At lower rank product equality alone can fail to determine an orbit, for example $(0,0)$ and $(I,0)$.

A full-row-rank pair admits an exact GL balance. Put $H=LL^\top$ and $J=RR^\top$. To make the two transformed row Grams equal we need $THT=J$ with $T=G^\top G$. Its unique positive definite solution and a balancing map are

$$
T=H^{-1/2}(H^{1/2}JH^{1/2})^{1/2}H^{-1/2},\qquad G=T^{1/2}.
$$

Conjugating the equation by $H^{1/2}$ gives the positive square root directly. Any other balancing map differs by left multiplication by an orthogonal matrix, since the two maps have the same $G^\top G$. After balancing two GL-equivalent pairs the intervening map is orthogonal, by uniqueness applied to an already balanced pair. Procrustes can therefore identify their balanced factors. To keep $A$ fixed, lift the map back as $G_A^{-1}P G_B$ and use its inverse transpose on the partner. This GL extension needs full rank for the displayed formula. It is separate from the measured orthogonal matcher.

Orthogonal maps preserve the whole stacked Gram and both Frobenius norms. They cannot generally remove GL distortion. For $L_A=R_A=I$ and $(L_B,R_B)=(sI,I/s)$, $s>0$, $s\ne1$, both products are $I$. The best orthogonal map is $I$ by maximizing $(s+s^{-1})\operatorname{tr}P$, leaving squared residual $k[(s-1)^2+(s^{-1}-1)^2]$. The midpoint product is $(2+s+s^{-1})I/4$. Even a different orthogonal map cannot fix that product throughout the segment.

To see the precise obstruction, let $D$ be the relative GL map after any alignment. The product error is
$ut\,L_A^\top(D^\top+D^{-\top}-2I)R_A$.
At full row rank it vanishes at an interior point exactly when $(D-I)^2=0$, by cancellation and multiplication by $D$. For $D=sP$ all eigenvalues have modulus $s$, ruling this out for $s\ne1$. Applying $G=I/s$ to $B$ removes the error but changes its factor norms. Conversely, a nontrivial shear $D=I+N$ with $N^2=0$ already gives constant products along the entire segment despite unequal factors. Factor equality suffices for zero loss barrier and is stronger than necessary.

## From output error to a loss barrier

For one label $y$, logits $z$, and $Z(z)=\sum_j\exp z_j$, the signed cross-entropy deviation from the endpoint chord is exactly

$$
b(t)=\log\!\frac{Z(z_t)}{Z(z_A)^u Z(z_B)^t}
       -(z_t-\bar z_t)_y .
$$

Average this over examples. Midpoint loss uses $u=t=1/2$. Classification accuracy is the average of the correct-argmax indicator with fixed tie handling, so its drop is bounded by one. Interpolation need not degrade either metric. Errors in logits can cancel, shift all classes equally or increase a correct margin.

**Unbounded positive scaling counterexample.** With one ReLU, input one and $a=w=1$, take the true logit to be zero and the wrong logit to be the unit contribution minus two. Endpoints have wrong logit $-1$. For a scale $s=e^\sigma$, the midpoint wrong logit is $m=-1+(s+s^{-1}-2)/4$. The midpoint loss barrier is $\log(1+e^m)-\log(1+e^{-1})$, unbounded as $\sigma$ grows. No permutation is available, so this applies equally to naive and permutation-only merging. To realize literal log-scale standard deviation $\sigma$, use two identical units each with half the outgoing weight and scales $e^{\pm\sigma}$. Every permutation gives the same example. This is an existence result, with no universal positive lower bound.

**Rotations alone at fixed weights are bounded.** A finite product of orthogonal groups and permutations times the closed interpolation interval is compact. The logits and cross-entropy on a fixed finite dataset vary continuously with the endpoint matrices and interpolation coefficient. Thus an infinite barrier from rotation alone on a fixed network is impossible. Large barriers across a family of networks remain possible. With one context row $(1,0)$, take $V=I$, $O=\operatorname{diag}(-m-1,1)$, and use the first output plus $m$ as wrong logit against zero. Rotating both by $-I$ preserves the endpoint wrong logit $-1$ and gives midpoint $m$. Here increasing $m$ changes the network norms. Again a single head has no permutation remedy.

## Scope of the rational replay

[exact.py](exact.py) checks finite rational examples independently of the floating-point model code. It represents balance factors by fourth powers, recovering exact rational ratios even for irrational individual roots. It constructs zero-cost orthogonal maps by rational Householder reflections. At each step the difference of the current and target column is orthogonal to previously matched columns by Gram equality, so reflecting along it leaves earlier matches fixed. Greedy matching suffices for these exact equivalence classes. The replay also checks mistaken pairings, sign crossings, two-sided and degenerate units, rank-deficient heads, a non-diagonal positive definite GL balance, a shear and growing wrong-logit witnesses.

The composed rational forward pass uses identical context tokens, hence exact uniform softmax. Separate rational stochastic matrices test the algebraic output identity for arbitrary probabilities. The equal-parameter proof above covers general softmax and arbitrary real interpolation parameters. The replay makes no claim to evaluate transcendental functions in rational arithmetic or to certify floating-point stability.
