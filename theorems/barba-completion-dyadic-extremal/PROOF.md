# Completion of nearly orthogonal binary frames

## Statement

For $n\ge 3$, let $M(n)$ be the largest row count of a sign matrix $X$ of width $n$
such that $|x_i x_k^T|\le 2$ for distinct row indices. Thus one is packing
lines through the vertices of the cube with coherence at most $2/n$.
In Hamming language every distance lies in $[n/2-1,n/2+1]$. No linearity,
balance, or antipodal closure is imposed.

Equivalently, the largest self-complementary binary code of length $n$
and minimum distance at least $n/2-1$ has size $2M(n)$. Indeed, closing
a packing under complements doubles its size, since complements are
excluded by the upper distance bound. In the other direction, choose one
representative per complementary pair. Applying the minimum-distance
condition to each pair of representatives and to either one with the
other complemented gives both required distance bounds. This translation
is an elementary corollary of the sign-matrix formulation.

**Completion theorem.** Suppose $4\mid n$ and $n\ge8$. Then $M(n)\le n+1$.
Every matrix with $n+1$ rows admits the following explicit completion.
Write $p_i=\prod_j X_{ij}$, $v_j=\prod_i X_{ij}$, $s=Xv$, and
$\sigma_i=1$ for $s_i\ge0$ and $-1$ otherwise. The square sign matrix

$$
Y=[\operatorname{diag}(\sigma)X\mid p]
\quad\text{satisfies}\quad YY^T=nI+J.
$$

Here $J$ is all ones. In the original coordinates,

$$
X^TX=nI+vv^T,\qquad r^2=2n+1,\qquad s_i^2=2(n+1)-2p_i r,
\qquad r=\sum_i p_i.
$$

Conversely, deleting any column of a sign matrix with Gram $nI+J$ gives
an admissible packing. In this note a matrix of this Gram form is called
a Barba matrix. Its determinant has absolute value
$n^{n/2}\sqrt{2n+1}$ by the eigenvalues of $nI+J$. The determinant
interpretation and Hamming terminology are explanatory. The formal results
are integer Gram statements.

It follows that $M(n)=n+1$ exactly when a Barba matrix of order $n+1$
exists. Necessarily $n=2q(q+1)$ for some integer $q$, by writing
$|r|=2q+1$. The square condition alone gives no existence theorem. If
$n=2^t$, $t\ge3$, then $q(q+1)=2^{t-1}$ would force the odd factor to
be one, which is impossible. Doubling the orthogonal sign matrix of order
one by the Sylvester construction therefore gives **$M(2^t)=2^t$ for all
$t\ge3$**. Both directions of this last equality are formal.

## Proof

### Two parity counts

Use $m$ rows, and set $B=XX^T-nI_m$, $C=X^TX-nI_n$. The identity
$XC=BX$ gives

$$
\|B\|_F^2=\|C\|_F^2+n^2(m-n).
$$

For sign strings of length $d$, the inner product is congruent modulo four
to $d+u-1$, where $u$ is the product of their two sign products. This
follows by counting mismatches. Since $4\mid n$ and the off-diagonal
absolute inner products are at most two,

$$
B_{ik}^2=2-2p_i p_k,\qquad \|B\|_F^2=2(m^2-r^2).
$$

If $m=n+2$, the analogous column calculation gives
$C_{jl}^2\ge 2+2v_jv_l$, including the diagonal. Thus, for $t=n-8$,

$$
0\ge 2n^2-8n-8 + 2\big(r^2+(\sum_jv_j)^2\big)
=56+24t+2t^2+2\big(r^2+(\sum_jv_j)^2\big).
$$

This is impossible. Every larger matrix contains such a row submatrix.
This argument uses the classical refinement by column parity described
in [Best et al., Theorem 8 and its corollary](https://neilsloane.com/doc/Me54.pdf#page=7).
They state their theorem for codes attaining the maximum size at fixed
minimum distance. The parity argument used here only needs a candidate
of size $n+2$.

### The one-extra-row residual

From now on $m=n+1$. Put $R=C-vv^T$, $S=\sum_{jl}R_{jl}^2$ and
$T=\sum_{jl}|R_{jl}|$, counting ordered pairs. The diagonal of $R$ is
zero and its entries are multiples of four. With $R_{jl}=4k$ and
$u=v_jv_l$, one has

$$
4|R_{jl}|\le R_{jl}^2,\qquad
2C_{jl}^2-R_{jl}^2-2=16k(k+u)\ge0.
$$

Summing and using the second moments gives

$$
4T\le S,\qquad S+4r^2\le8n+4,\qquad S\le8n,\quad T\le2n.
$$

The last bounds use that $r$ is odd. The entire issue is whether a cross
pair of opposite row parities can have the wrong sign after orienting
the rows by their scores.

### A weighted degree bound

For **any** symmetric zero-diagonal matrix $R$, set $d_j=\sum_l|R_{jl}|$.
The two sets of edges incident with $j$ and $l$ have only one possible
common edge. Hence $2(d_j+d_l)\le T+2|R_{jl}|$ for $j\ne l$.
Multiply by $|R_{jl}|$ and sum over ordered pairs. For any sign column $x$,

$$
4\|Rx\|^2\le4\sum_j d_j^2\le T^2+2S.
$$

This is where the zero diagonal matters. The term $2S$ counts the
overlap. The formal proof uses finite lists and integer inequalities.

### Why a wrong sign is impossible

For $p_i p_k=-1$ the rows $B_i,B_k$ have disjoint supports.
Since $XCX^T=B^2+nB$,

$$
nB_{ik}=s_i s_k+x_i R x_k^T.
$$

A wrong sign would mean $\sigma_i\sigma_k B_{ik}=-2$, whence

$$
2n+|s_i s_k|\le |x_i R x_k^T|\le T\le2n.
$$

This forces $T=2n$, $r^2=1$, and at least one zero score, say $s_i=0$.
Then $Rx_i^T=Cx_i^T=X^TB_i^T$. The rows of $X$ indexed by the support
of $B_i$ are mutually orthogonal, since they all have the same parity.
Consequently

$$
\|Rx_i^T\|^2=n\sum_k B_{ik}^2=n(2m-2p_i r)\ge2n^2.
$$

The weighted degree bound gives at most $n^2+4n$, strictly smaller for
$n>4$. Thus every opposite-parity pair switches to $+2$. Equal-parity
pairs are orthogonal. Appending $p$ now gives the required Gram matrix.

### Forcing the square without determinants

Set $D=\operatorname{diag}(\sigma)$ and $A=DX$.
Then $AA^T=nI+J-pp^T$. For $w=(n+m)p-r\mathbf1$,

$$
AA^Tw=(n^2-m^2+r^2)p,\qquad
0\le\|A^Tw\|^2=\big(m(n+m)-r^2\big)\big(r^2-2n-1\big).
$$

The first factor is positive because $m^2-r^2\ge0$. The residual
inequality gives $r^2\le2n+1$, forcing equality and $S=0$. Hence
$C=vv^T$. The diagonal of $XCX^T=B^2+nB$ gives the score formula.

### Uniqueness of the completion

Suppose another sign vector $u$ of row switches and another added column
$e$ yield the target Gram. On an opposite-parity pair, the switched dot
must equal $2$ in order for the added sign product to bring it to one.
Thus $u_i u_k=\sigma_i\sigma_k$ on such pairs. Both parity classes are
nonempty since $r^2=2n+1<(n+1)^2$. Within a class, multiply the two
relations through any common opposite vertex. This proves the same
identity for all pairs. Subtracting the two completion equations now gives
$e_i e_k=p_i p_k$. This uniquely determines the switches and added
column up to two independent global signs, for the given ordered input.

### The endpoint fails

At $n=4$ take the rows

```
++++
++--
+++-
+-++
+-+-
```

The first two against the next two have cross block
$2\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$.
A column added after switching must make each of those four inner products
one, forcing all four switched cross entries to be $+2$. Their product is
negative and invariant under switching. This particular frame has no
completion, although some five-row frames in dimension four do. See
[BarbaFrame.Boundary.obstruction](BarbaFrame/Boundary.lean).

## Exact witnesses in the other branch

The smallest eligible width above eight is twelve. Take the 13 cyclic
translates of $\{0,1,3,9\}$ in $\mathbb Z/13$ as the negative positions
of sign rows. Each pair of translates meets in one point, so the rows
have distance six. Removing one coordinate leaves dot products zero or
two. The Lean kernel checks all pairs, and Python independently constructs
a plane using affine lines.

For a uniform construction let $I$ have size $q$, $D=I\cup\{\infty\}$. Take a conference matrix $H$
on $D$ with zero diagonal and $HH^T=qI$. Let $W$ be a sign array on
$D\times I$ with distinct row inner products $-1$ and row sums $1$ on
$I$. Let $L_j:I^2\to I$ be labels such that each pair of distinct points
agrees at exactly one $j\in D$. In the columns $(j,i,\epsilon)$, where
$\epsilon=\pm1$, use the following two families.

$$
A_{x,(j,i,\epsilon)}=W_{L_j(x),i},\qquad
B_{(h,r),(j,i,\epsilon)}=
\begin{cases}
1&j=h,\\
\epsilon H_{hj}W_{ri}&j\ne h.
\end{cases}
$$

Two distinct $A$ rows have dot product $2(q-q)=0$. An $A$ and a $B$ row
give $2$ because all blocks except $j=h$ cancel. Two distinct $B$ rows with
the same $h$ give $2(q-q)=0$ by the Gram of $W$. With different $h$ they
give zero by the Gram of $H$. This gives $q^2+(q+1)^2=n+1$ rows of length
$n=2q(q+1)$. The formal statement [design_realizes](BarbaFrame/Design.lean)
uses only these ingredient conditions.

For the explicit prime cases, $I=\mathbb F_q$, the finite block of $H$
is $\chi(j-h)$ for the quadratic character with $\chi(0)=0$. The infinity
column has $+1$ off the diagonal and the infinity row has $-1$ there.
Drop the last column of $I_{q+1}+H$ to get $W$. The labels are
$x+jy$ and $y$ at infinity. The implementations check the ingredients
directly. No primality oracle or unproved finite-field theorem enters Lean.

## Comparison with the ordinary two-point linear program

This comparison is an auxiliary paper argument. The main Lean proof does
not use it. For the binary Delsarte relaxation, take the distance
distribution with $A_0=1$ and the only other permitted indices
$n/2-1,n/2,n/2+1$. Let $M=\sum_d A_d$ and let $a$ be the mass at
the two odd indices. The conditions $\sum_d A_d K_i(d)\ge0$ in degrees
$n$ and $2$ give $M-2a\ge0$ and $n^2+4a-nM\ge0$. Thus
$M\le M_0=n^2/(n-2)$.

To see why the relaxation actually stops there, put mass $M_0/4$ at
each odd index and $M_0/2-1$ at the middle. The generating polynomial
$(1-z)^d(1+z)^{n-d}$ gives the binary Krawtchouk coefficients $K_i(d)$.
By symmetry the odd-degree sums are $\binom ni$. For even $i$ the sum is

$$
\binom ni+(-1)^{i/2}\binom{n/2}{i/2}\big(M_0(1-i/n)-1\big).
$$

Degrees $0,n$ give $M_0,0$. For $2\le i\le n-2$ the last factor lies
between $0$ and $n-1$. The ratio $R_i=\binom ni/\binom{n/2}{i/2}$
is symmetric around $n/2$, with $R_2=n-1$ and
$R_{i+2}/R_i=(n-i-1)/(i+1)$, so $R_i\ge n-1$ throughout this range.
This proves feasibility. Even after rounding down, the ordinary LP gives
$n+2$ for $4\mid n$, $n\ge8$. The stronger integer column inequality
excludes that value, and rigidity excludes $n+1$ in nonsquare cases.
[rigidity_tests.py](rigidity_tests.py) checks each degree with exact
fractions for 14 widths via a separate three-term recurrence.
