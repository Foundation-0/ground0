# Why the constraints become sharp

**11 December 2026 · Exact local study**

Three predictions survived the tests. A fourth result came from applying divided differences to the Rayleigh response. The distinction between a necessary condition and a construction matters most at two points. The Barba square test can reject an order but cannot supply a design. The Rayleigh inequalities are sufficient at one contrast, while observations across several contrasts must share a spectrum.

| Prediction | Constructive result | Control that distinguishes it |
|---|---|---|
| 1 · A | Classify every square-test survivor $2^t p^a$ and prove $M(2h^d)=2h^d$ for Hadamard orders $h\ge2,\ d\ge2$ | $n=24$ refutes a proposed exclusion modulo 16. Width four has a negative sign cycle. |
| 2a · C | A $k$-node energy projection and a strictly positive factor for the two-power tangent gap | Irrational stationary points and nearly coincident roots are isolated by rational signs. |
| 2b · B and D | One symmetric Jacobi identity gives the two branches and the Rayleigh width. A three-apex sign test and a two-contrast obstruction follow. | Individually valid distances or individually feasible gains can fail jointly. |
| 3 · E | Ordered coefficient sums decide exactness. Each transported increment has nilpotence index at most the depth on a constant path with invertible bases. | Reversing factors preserves individual Jordan types and creates an error. A paired rational path removes both synthetic loss barriers. |
| Cross · C and D | A determinant using $2r$ gain samples detects at least $r$ active modes. Over the reals the full curve needs precisely one free vertex per distinct mode. | A floating spur affects the initial energy only. Repeated modes count once. |

**Reading the evidence.** The general statements below have algebraic proofs. Python supplies exact checks on explicit inputs, independent evaluations and negative controls. Sample counts describe the checks, never a proof by extrapolation. All variables are local to their section. The five peels distinguish the immediate identity, the operator after removing coordinates, the failure boundary and the final productive obstruction. The cross-peel then tests which transfers survive changes of domain.

## A · Unique Barba completion and arithmetic exclusions

### Layer 1 · Immediate mechanism — two parity counts

Let $M(n)$ be the largest row count in a sign array of width $n$ with pairwise dot products of magnitude at most two. A normalized Barba matrix of order $n+1$ has sign entries and $YY^\top=nI+J$, where $J=\mathbf1\mathbf1^\top$. Barba completion proves $M(n)\le n+1$ for $4\mid n,\ n\ge8$, with equality if and only if such a matrix exists.

Use the Barba frame hypotheses $X\in\{\pm1\}^{m\times n}$, distinct-row dot products of magnitude at most two, $4\mid n$, $n\ge8$. Let $p,v$ be the row and column products, $r=\sum_i p_i$, $s=Xv$, $B=XX^T-nI$ and $C=X^TX-nI$. Counting mismatches in length $d$ gives dot product $\equiv d-1+u\pmod4$ for product of parities $u$. Thus $B_{ik}^2=2-2p_ip_k$. Cyclic trace gives

$$
2(m^2-r^2)=\|B\|_F^2=\|C\|_F^2+n^2(m-n).
$$

At $m=n+2$, $C_{jl}^2\ge2+2v_jv_l$ forces $0\ge2n^2-8n-8+2r^2+2(\sum_jv_j)^2$, impossible. Larger arrays contain this many rows.

### Layer 2 · Structural operator — one excess dimension and a signed rank-one border

At $m=n+1$, $R=C-vv^T$ is symmetric with zero diagonal and entries in $4\mathbb Z$. Write $T=\sum|R_{jl}|$, $S=\sum R_{jl}^2$. Entrywise $4|R_{jl}|\le R_{jl}^2\le 2C_{jl}^2-2$, hence $4T\le S\le8n+4-4r^2\le8n$ since $r$ is odd. After removing the signed rank-one part, every nonzero residual therefore costs at least 16 in squared norm. The defect $B$ lives on the complete bipartite graph between parity classes. For opposite classes $(B^2)_{ik}=0$, so $XCX^T=B^2+nB$ gives $nB_{ik}=s_i s_k+x_iRx_k^T$.

### Layer 3 · Sharp wall — the cost of one wrong sign

Switch by $\sigma_i=\operatorname{sgn}(s_i)$, taking $+1$ at zero. A switched $-2$ would require $2n+|s_i s_k|\le T\le2n$, hence $r^2=1$ and some endpoint $s_i=0$. Then $Rx_i^T=X^TB_i^T$. Rows supporting $B_i$ are orthogonal, so $\|Rx_i^T\|^2=n(2m-2p_i r)\ge2n^2$. Yet with $d_j=\sum_l|R_{jl}|$, incident edges overlap only at $jl$, giving $2(d_j+d_l)\le T+2|R_{jl}|$ for $j\ne l$. Weight by $|R_{jl}|$ and sum to obtain

$$
4\|Rx_i^T\|^2\le4\sum_j d_j^2\le T^2+2S\le4n^2+16n.
$$

The contradiction needs $n>4$. At four, the rows `++++ ++-- +++- +-++ +-+-` have a negative four-cycle between the first two and next two rows, invariant under switches. A completion would force its four dots to $+2$, contradicting their negative product. In fact $M(4)=8$ by taking one representative of each antipodal pair. Increasing tolerance to four admits same-parity dots $\pm4$ and destroys the bipartite argument.

### Layer 4 · Rank and positivity force arithmetic

Now $Z=\operatorname{diag}(\sigma)X$ has $ZZ^T=nI+J-pp^T$, so $Y=[Z\mid p]$ completes it. Testing $ZZ^T$ on $(n+m)p-r\mathbf1$ gives $(m(n+m)-r^2)(r^2-2n-1)\ge0$. The first factor is positive. The bound on $S$ forces $r^2=2n+1$ and $R=0$, hence $X^\top X=nI+vv^\top$. Taking diagonals of $XCX^T=B^2+nB$ gives $s_i^2=2m-2p_i r$. Both parity classes occur, so the required products on a connected bipartite graph fix all switches up to global sign. Indeed a dot of magnitude two must switch to $+2$ to allow a sign entry in the new column. The remaining outer product fixes the added column up to an independent global sign. Conversely deleting one column from a sign matrix of Gram $nI+J$ gives an admissible frame. These follow the Barba completion theorem in [`../barba-completion-dyadic-extremal/`](../barba-completion-dyadic-extremal/README.md).

### Prediction 1 · Exact arithmetic survivors and constructive lower bounds

**Global obstruction.** $2n+1\equiv1\pmod8$ already passes every power-of-two square test. Given an odd root modulo $2^j$, $j\ge3$, adding $2^{j-1}$ toggles the next bit of its square and preserves the lower bits. An odd-prime nonresidue can exclude a width, but the full integer test is simpler. Writing $|r|=2k+1$ yields $n=2k(k+1)$, $k\ge2$. Thus among the $\lfloor N/4\rfloor-1$ widths through $N\ge8$ the exact number passing this test is

$$
\left\lfloor\frac{\sqrt{2N+1}-1}{2}\right\rfloor-1,
$$

a proportion tending to zero. Passing is only necessary for $M(n)=n+1$.

**Fixed valuation.** Write $n=2^t u$ with $u$ odd, $t\ge2$. The even member of $k,k+1$ must be $2^{t-1}w$ with $w$ odd positive. The square test is equivalent to

$$
u=w(2^{t-1}w\pm1).
$$

Hence $u\ge2^{t-1}-1$, attained by actual frames at $n=24,112$. In particular all dyadics $t\ge3$ are excluded and Sylvester doubling gives $M(2^t)=2^t$. A blanket exclusion $n\equiv8\pmod{16}$ fails at 24.

**Odd prime powers.** If $u=p^a$ with $p$ odd prime, $a\ge1$, the factors above are coprime and the neighbor exceeds one. Hence $w=1$. Precisely the following cases pass the square test.

- $a=1$ and $p=2^{t-1}\pm1$. Thus $4p^a$ survives only at 12, which is realized.
- $(t,p,a)=(4,3,2)$, giving 144. No existence conclusion is drawn here.

Indeed, if $a>1$ has an odd prime divisor $d$, write $p^a=z^d$. Both $(z^d\pm1)/(z\pm1)$ are odd and exceed one, contradicting the required power of two. Otherwise $p^a=y^2$, and $y^2+1\equiv2\pmod4$ exceeds two. The factors $y-1,y+1$ must then be powers of two differing by two, forcing $y=3$.

**Two consequences for actual maxima.** Tensor products preserve orthogonal sign rows. Since the explicit order-44 matrix passes direct Gram verification and $11\ne2^{t-1}\pm1$ for any $t$, we get $M(2^b44^a)=2^b44^a$ for every $b\ge0,a\ge1$. More generally, for any Hadamard order $h\ge2$ and integer $d\ge2$,

$$
M(2h^d)=2h^d.
$$

The tensor lower bound meets the upper bound because $k(k+1)=h^d$ would make both coprime neighbors perfect $d$th powers, impossible for $k\ge2$.

**Square widths behave differently.** At $n=w^2$, $r^2-2w^2=1$ gives exactly the positive survivors starting at $(r,w)=(17,12)$ and iterating $(3r+4w,2r+3w)$. The map preserves the form. Taking $r>0$, $w\ge2$ gives $\sqrt2<r/w\le3/2$, hence the inverse $(3r-4w,3w-2r)$ descends to $(1,0)$ via $(3,2)$, whose width four is excluded. This gives only $O(\log N)$ survivors through $N$.

**Certificate and stop.** `prediction_a.py` checks 222 survivors among 24,999 widths through 100,000, the Pell orbit against every even side through 100,000 and the prime-power formula on 2,070 parameter triples. It constructs cyclic and finite-field frames at 12, 24, 112, scrambles rows and columns by signs and verifies the completion and both Grams. Orthogonal witnesses certify $M=n$ at 8, 44, 48, 88, 288. Stop at parity, positivity and coprime integer factors. No arithmetic test here supplies an unknown Barba design. **N0** for the underlying identities and inherited constructions, **N1 candidate** for this combined obstruction and tensor classification.

## B · A pinned face and its missing distances

### Layer 1 · What the nine bars determine

Write $D_{ij}=Q(X_i-X_j)$ for a real symmetric bilinear form with $Q(x)=\langle x,x\rangle$. Translate the first pin to zero. For remaining pins $u_i$ and apices $z_a$, set

$$
G_{ij}=(D_{0i}+D_{0j}-D_{ij})/2,\qquad
(p_a)_i=(D_{0a}+D_{0i}-D_{ia})/2.
$$

For an invertible pin Gram define the signed squared heights $q_a=h_a^2=D_{0a}-p_a^\top G^{-1}p_a$, the centers $\mu_{ab}=D_{0a}+D_{0b}-2p_a^\top G^{-1}p_b$ and $r_{ab}=(\mu_{ab}-D_{ab})/2$. The first two depend only on the measured bars. A negative signed height is possible. In a Euclidean triangle the CAD directions $e_1,e_2,e_1-e_2$ recover $G_{11},G_{22},G_{11}+G_{22}-2G_{12}$. The Verge pair Gram gives the same entries. Omitting the third length leaves a free cross term.

### Layer 2 · The common Jacobi identity, prediction 2b

Stage A extracts inner products by polarization. Stage B projects off the pin span. For any symmetric block matrix $M=\left(\begin{smallmatrix}G&P\\P^\top&H\end{smallmatrix}\right)$, subtracting the projection by block triangular congruence of determinant one gives $\operatorname{diag}(G,R)$ with $R=H-P^\top G^{-1}P$. For two border indices $i,j$ this yields, writing deletion by hats,

$$
\det M\,\det M_{\widehat{ij},\widehat{ij}}
=\det M_{\hat i,\hat i}\det M_{\hat j,\hat j}
-(\det M_{\hat i,\hat j})^2.
$$

Indeed the three single minors are $\det G$ times the two diagonal residuals and the off-diagonal residual up to sign. This proves the polynomial identity even for singular $G$ by perturbing $G$ by $zI$ and comparing polynomials. The **projection** still requires invertibility. For nonsymmetric matrices the last term is the product of two different off-diagonal minors.

In codimension one, the residual has entries $q_a,r_{ab}$ and rank at most one. Thus

$$
\det M=\det G\,[q_1q_2-(\mu-D)^2/4]=0.
$$

Conversely suppose the actual pins span a nondegenerate hyperplane with normal of unit sign $\sigma=\pm1$. Require $\sigma q_a\ge0$. Choose normal components $\epsilon_a\sqrt{\sigma q_a}$ with $\epsilon_a=\pm1$. They realize every root by the appropriate relative sign. Two nonzero components give four labelled placements at fixed pins and two distances. A zero component merges the distances. Realizability over the reals does not require rational square roots.

| Inputs after translation, in order $u,v,z_1,z_2$ | $\det G$ | $(q_1,q_2)$ | $\mu$ | $D$ |
|---|---:|---:|---:|---:|
| #117 $(0,1,1),(2/3,1/2,1/2),(1,0,1),(1,1,0)$ | $8/9$ | $(1/2,1/2)$ | 1 | 0, 2 |
| #23 $(0,200,0),(-63,100,84),(0,0,2),(4,0,3)$ | 441000000 | $(36/25,25)$ | 29 | 17, 41 |
| $(+--)$ with pins $e_0,e_1$ and apices $(2,0,2),(1,1,3)$ | $-1$ | $(-4,-9)$ | $-13$ | $-25,-1$ |
| $(+--)$ with pins $e_1,e_2$ and apices $(2,1,0),(3,1,1)$ | 1 | $(4,9)$ | 12 | 0, 24 |

The oracle masks every missing edge before reconstruction. The FCC zero branch coincides at the terminals and fails the independent-period requirement. The nine bars alone cannot eliminate it. D below uses exactly the same two-border identity with an energy pivot.

### Layer 3 · Three distinct failure tests

1. **Dimension.** In Euclidean codimension two the residual cross term ranges over the entire Cauchy–Schwarz interval. Two unit normals at right angles already violate the rank-one equation. In higher signature the residual must have inertia embeddable in the normal space.
2. **Degenerate pin span.** In $(+--)$ take pins $0,(1,1,0),(0,0,1)$ and apices $(t,t,0),(1,0,0)$. The first pin direction lies in the radical of the span. All nine measurements are independent of $t$, yet $D=1-2t$. Thus a singular pivot gives no universal two-root rule, even with independent pin directions. The verifier obtains $-3,-5,-7$.
3. **Null probe.** Here and in the anchor test use Lorentz signature $(+,-,\ldots,-)$. For balanced weights $\sum w_i=0$ put $P=\sum w_i X_i$. Expansion gives $\tau=-w^\top Dw=2Q(P)$ and $\Delta_{ij}=(Dw)_i-(Dw)_j=2\langle P,X_j-X_i\rangle$. In the spatial embedding $(0,x)$, taking $w=e_k-e_0$ gives the Euclidean Gram as $-\Delta_{0j}/2$ even at negative $\tau$. Future timelike $P$ detects the time orientation of each nonzero causal displacement by the strict Cauchy–Schwarz bound on its spatial part. Null $P$ misses a parallel null displacement. In $1+1$ dimensions $0,(1,1),(t,t)$ have identical interval tables at $t=-1,2$ and opposite orders relative to the origin for the third point. **NO_TRANSFER** applies to the inference of time order, while polarization remains exact.

A null anchor alone need not lose orientation. For known $a\prec b$, put $r=X_b-X_a$ null, $s=X_k-X_a$ and $c=D_{ak}-D_{bk}=2\langle r,s\rangle$. If $c\ne0$, the balanced combination $P=(1-D_{ak})r+cs$ has $Q(P)=\Delta_{ab}=c^2>0$ and is future timelike. If those two rows coincide, every balanced $P$ lies in $r^\perp$, which has no timelike vector. This is the exact anchor boundary from `Foundation-0/continuum#46`. A singular pin Gram and a null balanced probe are separate conditions.

### Layer 4 · A complete three-apex consistency test

**N1 candidate.** For $K_6-K_3$ with the same codimension-one hypotheses, first require $\sigma q_i\ge0$ and all three pair equations $r_{ij}^2=q_iq_j$. With $M$ now the five-vector Gram, expansion gives

$$
\det M/\det G=q_1q_2q_3+2r_{12}r_{13}r_{23}
-\sum_{\rm cyclic}q_1r_{23}^2
=2(r_{12}r_{13}r_{23}-q_1q_2q_3).
$$

The determinant must vanish and that condition **suffices along with the first tests**. Choose a nonzero height as reference. Each cross term with it fixes a relative sign. The product law makes the last sign consistent. Zero heights have zero cross terms, and if all vanish the solution lies in the face. For $s$ nonzero heights there are $2^{\max(0,s-1)}$ distinct triples of missing distances. For three nonzero heights, four of the eight pairwise choices fail with determinant $-4\det G\,q_1q_2q_3$. For example $q_i=1,\ r=(1,1,-1)$ passes every pair and fails the cycle. The oracle compares 64 signed choices with direct enumeration, including zero-height degeneracies, and separately rejects wrong inertia and wrong magnitudes.

**Stop.** The residual is a one-dimensional signed Gram. Rank, inertia and consistency of relative signs decide the question. A determinant without the pair tests would admit higher-rank residuals.

## C · Second differences, power gaps and positive roots

### Layer 1 · The same signed quantity before squaring

For $X_1<X_2<X_3$, let $a=X_2-X_1,\ b=X_3-X_2$ and $s_i=(Y_{i+1}-Y_i)/(X_{i+1}-X_i)$. The contrast $\omega=(b,-a-b,a)$ annihilates constants and $X$. Thus

$$
L=\omega^\top Y=ab(s_2-s_1),\qquad
V=\min_c\{a(s_1-c)^2+b(s_2-c)^2\}=\frac{L^2}{ab(a+b)}.
$$

Completing the square gives $c=(as_1+bs_2)/(a+b)$. For a nonincreasing-slope constraint the loss is $[L]_+^2/[ab(a+b)]$ because only a violation needs pooling. Squaring alone loses direction. With CAD rows $(1,X_i^2,X_i)$ the determinant is $\Delta=-ab(a+b)$, so a quadratic interpolant with leading coefficient $C$ gives $L=-C\Delta$. For $Z_i=(X_i+Y_i,X_i-Y_i)$ in signature $(+-)$ the intervals are $4(X_i-X_j)(Y_i-Y_j)$. The moment $(L,-L)$ gives $\tau=0,\ \Delta_{13}=4(a+b)L$. At $X=(1,8,27),Y=(16,25,64)$ the outputs are $L=102,\ V=5202/1729,\ \Delta=-3458,\ \Delta_{13}=10608$. The CAD sign convention matters, and this probe cannot certify time orientation.

### Layer 2 · From scalar observations to one linear functional

**Prediction 2a, arbitrary $k\ge3$.** For distinct ordered nodes put

$$
w_i=\frac1{\prod_{j\ne i}(X_i-X_j)},\qquad
c=[X_1,\ldots,X_k]Y=\sum_iw_iY_i .
$$

Lagrange interpolation identifies $c$ as the top coefficient, so its kernel consists exactly of observations of polynomials of degree at most $k-2$. This is the one-dimensional annihilator left by the Vandermonde rank. Let $a_j=X_{j+1}-X_j$ and $\gamma_j=-\sum_{i\le j}w_i$. Summing by parts gives $c=\sum_j a_j\gamma_j s_j$. Every slope vector integrates to ordinates unique up to a constant. Consequently the secants of degree $\le k-2$ polynomials are exactly the hyperplane $c=0$. Orthogonal projection with weights $a_j$ gives

$$
s_j^*=s_j-\frac{c\gamma_j}{\sum_\ell a_\ell\gamma_\ell^2},\qquad
\min_{\deg P\le k-2}\sum_j a_j(s_j-s_j(P))^2
=\frac{c^2}{\sum_j a_j\gamma_j^2}.
$$

The residual is perpendicular to the admissible secants, so Pythagoras proves optimality. The same balanced signed embedding gives $\Delta_{1k}=4(X_k-X_1)c$ and $\tau=0$. For three nodes $w=\omega/[ab(a+b)]$, $\gamma=(-1/[a(a+b)],1/[b(a+b)])$. Substitution recovers $V$. This weighted energy is also the two-leaf star elimination used in D. Coincident nodes destroy the raw weights. One needs derivatives or a justified limiting prescription to retain the dimension.

**All power remainders.** For integer $p\ge0$,

$$
[x_1,\ldots,x_k]\,x^p=h_{p-k+1}(x_1,\ldots,x_k),\qquad
\sum_{j\ge0}h_j z^j=\prod_i(1-x_i z)^{-1}
$$

with $h_j=0$ for $j<0$. Apply the Newton recursion to $(1-xz)^{-1}$ as a formal series. Each difference introduces $z$ and one more denominator, giving $z^{k-1}/\prod_i(1-x_i z)$. Coefficient comparison proves the identity and its confluent form, where $r+1$ equal nodes use $f^{(r)}(m)/r!$. In particular for $p\ge2$,

$$
G_p(x,m)=x^p-m^p-pm^{p-1}(x-m)
=(x-m)^2[m,m,x]\,x^p
=(x-m)^2\underbrace{\sum_{j=0}^{p-2}(j+1)m^jx^{p-2-j}}_{Q_{p-2}(x,m)} .
$$

There are $j+1$ ways to split the total power of the two repeated $m$'s. Hence the quotient is strictly positive for $x,m>0$, even at equality where it equals $\binom p2 m^{p-2}$. The residual is nonnegative and vanishes exactly on the diagonal. The cubic residual is $(x-m)^2(x+2m)$, giving $3D=\sum_iG_3(x_i,m_i)$ for the continuum generator $\sum_i x_i^3/3$. The divided difference is the **quotient** and $G_3$ is the remainder. For $p=2$ the quotient is one on the whole real line. Summing the quadratic gaps of the two slopes about $c$ with weights $a,b$ gives exactly $V$ at the weighted mean. This is a specialization with a confluent node, without taking a limit in $p$.

### Layer 3 · Where two positive roots merge

For $A,B,C>0$ and integers $p>q\ge1$ set $f(x)=Ax^p+C-Bx^q$. Write $m^{p-q}=qB/(pA)$ for the unique positive stationary point. With $G_1=0$, tangent cancellation gives

$$
\frac{f(x)-f(m)}A=R_{p,q}(x,m)
=G_p(x,m)-\frac pq m^{p-q}G_q(x,m)
=(x-m)^2\sum_{j=0}^{p-2}\left[p-1-j-\frac pq(q-1-j)_+\right]x^j m^{p-2-j}.
$$

For $j<q-1$ the coefficient is $(j+1)(p-q)/q$, otherwise it is $p-1-j$. All are strictly positive. This gives an exact algebraic minimum and a double root in the tangent case. The derivative has the sign of $pAx^{p-q}-qB$ on $x>0$. Since $f(0)=C$ and $f(m)=C-(p-q)Bm^q/p$, compare

$$
(pC)^{p-q}(pA)^q\quad\text{with}\quad ((p-q)B)^{p-q}(qB)^q.
$$

A smaller left side gives two simple positive roots, equality gives one double positive root and a larger left side gives none. For $(p,q)=(3,1)$ this is $27AC^2$ against $4B^3$, and for $(3,2)$ it is $27A^2C$ against $4B^3$. Positivity and the exponent order are essential. Without them the stationary point can leave the positive domain or the leading term can cancel.

**Isolation over rationals.** For rational coefficients $R=1+B/A$ is beyond $m$ with $f(R)>0$. At equality bisect the stationary equation on $[0,R]$. In the strict two-root case bisect toward $m$ until a rational point has $f<0$, which terminates by continuity. Bisect the two sign changes independently, retaining an exact singleton on a rational hit. If the negative endpoint is shared at the requested resolution, halve an offset on both sides until both inner endpoints stay negative. No evaluation of an irrational root is needed.

### Layer 4 · A strict margin for every power shell

**N1 candidate.** Set $X_i=r_i^p,\ Y_i=r_i^q$ with $0<r_1<m=r_2<r_3$. Sum $R_{p,q}(r_i,m)$ against $\omega$. Both the constant and $r_i^p$ terms cancel, and the middle gap is zero. Thus

$$
-\frac pq m^{p-q} L=bR_{p,q}(r_1,m)+aR_{p,q}(r_3,m)>0 .
$$

At $(p,q)=(3,2)$, $2R_{3,2}(r,m)=G_3(m,r)$, exactly the reversed al-Ṭūsī gap. The positive coefficient proof gives a constructive margin for every pair of exponents, beyond a concavity sign test. The verifier compares Newton recursion to series multiplication in 913 cases, checks projections and normal equations for $k=3,\ldots,9$, tests 66 exponent pairs and isolates 111 root problems including near tangency. **Stop** at Vandermonde rank, the exact Taylor factorization and positivity. The underlying interpolation and convexity facts are N0. The joined projection, signed probe and margin certificates are N1 candidates.

## D · The four-vertex Rayleigh classification

### Layer 1 · Which measurements constrain the gain?

Use the conventions of math0#87, GraphRayleigh/Classification.lean and the accompanying README. For finite undirected edge lists with nonnegative conductances $G,H$, let $E_G(z)=\sum g_{ij}(z_i-z_j)^2$ and $G(x,y)$ denote its bilinear form. With the same fixed pins choose harmonic minimizers $p,q,r$ for $G,G+H,mG+nH$ respectively, $m,n$ positive integers. Floating components are allowed. Keep the same $p$ throughout, since its choice can affect $A$. Write

$$
\begin{aligned}
 A&=E_H(p),& B&=E_{G+H}(q)-E_G(p),& D&=E_H(q),& F&=E_{mG+nH}(r)-mE_G(p),\\
 s&=B-D,& a&=A-B,& h&=A-2B+D,& W&=AD-B^2,\\
 X&=mD+ns,& Y&=ms+nh,& L&=mnB^2,& U&=nAY-n^2a^2.
\end{aligned}
$$

**Feasible** means $0\le D\le B\le A,\ W\ge0,\ B=D\Rightarrow F=nD,\ FX\ge L,\ FY\le U$. For rational data this is equivalent to **Realized** by a four-label graph with two unit-span terminals at this one contrast. The source's integral version permits a common positive scale on the four data and a positive terminal span, equivalent by clearing denominators and rescaling energies. The unscaled gain at $t=n/m$ is $F/m$.

Set $u=q-p,\ v=r-p$. Orthogonality to zero-pin variations gives $s=E_G(u),\ B=H(q,p),\ h=E_H(u)$, hence the moment inequalities by Gram positivity and minimality. When $s=0$, $G(u,\cdot)=0$ makes $q$ harmonic separately for both lists, forcing $F=nD$ even at $X=0$.

### Layer 2 · A common border for both bounds (prediction 2b)

Stage A takes the voltage differences to vectors in a direct sum of energy spaces. Stage B retains just their inner products. In $mG\oplus nH$, put $b=(nu,mq),\ c=(u,u),\ w=(0,p),\ z=(v,r)$. For any free variation $y$, both $b,z$ are orthogonal to $(y,y)$ by harmonicity. Since $z-w=(v,v)$ and $\|z\|^2=F$, the Gram determinants of $(b,z)$ and $(c,z-w)$ are $mn(FX-L)$ and $U-FY$. This proves necessity. The same projection gives a symmetric matrix for the width,

$$
M=\operatorname{Gram}(b,c,w)=
 \begin{pmatrix}mnX&0&mnB\\0&Y&-na\\mnB&-na&nA\end{pmatrix}.
$$

Jacobi with middle pivot $Y$ gives

$$
Y\det M=(mnXY)U-(mnBY)^2=mnY(XU-YL).
$$

The mixed deletion minor itself is $-mnBY$. The identity $\det M=mn(XU-YL)$ holds also at $Y=0$ by direct expansion. In generators $(u,0),(0,q),(0,p)$, even if dependent,

$$
M=T^\top J T,\quad J=\begin{pmatrix}ms&0&0\\0&nD&nB\\0&nB&nA\end{pmatrix},
 \quad T=\begin{pmatrix}n&1&0\\m&1&0\\0&-1&1\end{pmatrix}.
$$

Taking determinants gives $XU-YL=n(n-m)^2sW$. The squared factor is the change-of-generators determinant squared. The width collapses exactly at equal contrasts, a vanishing old-energy direction or a zero area in the $H$-Gram matrix, provided $XY>0$.

### Layer 3 · Why four vertices suffice and sometimes three fail

With pins $0\mapsto1,\ 1\mapsto0$, take the old voltages on 2 and 3 to be zero. For $s=0$ a direct added conductance $D$ and an added spur $A-D$ from 0 to 3 suffice. For $s>0$ we have $D>0,\ Dh=W+s^2,\ 0\le W/h<D$. Choose $0\le k\le W/h$ and set

$$
G_{21}=(B-k)^2/s,\qquad H_{01}=k,\qquad
 H_{02}=(B-k)^2/(D-k),\qquad H_{03}=(W-kh)/(D-k).
$$

Then $q_2=s/(B-k),\ r_2=ns/(X-mk)$ and $q_3=r_3=1$ give the stated $A,B,D$ and

$$
F(k)=nk+\frac{mn(B-k)^2}{X-mk},\qquad
 (FX-L,U-FY)=\frac{n(n-m)^2s}{X-mk}\,(ks,W-kh).
$$

In particular for $W>0$ and $m\ne n$ the slack ratio is $ks/(W-kh)$, increasing in $k$ with value $+\infty$ at the upper endpoint. The endpoints give $L/X,U/Y$ with positive denominators. For $m=n$ take $k=0$. Otherwise inversion gives $k=(FX-L)/(mF+n(X-2mB))$. The denominator is at least $n(X-mB)^2/X>0$. The two slacks force the required range, since multiplying the denominator by $W$ and subtracting $h(FX-L)$ gives $s(U-FY)$. This proves sufficiency. With one free vertex the vectors $c,z-w$ are collinear. The case $(m,n,A,B,D,F)=(1,2,10,6,4,9)$ at $k=0$ gives $U-FY=2$, ruling out all such realizations. No connected-base constraint is imposed. The #117 star with weights 9 and 4 and terminal span 221 gives $(A,B,D,F)=(195364,135252,93636,206856)$ at $(m,n)=(1,2)$, where $W$ and both slacks vanish.

### Layer 4 · A two-contrast obstruction and equality rigidity (N1 candidate)

Extend the energy formulas to real $t>0$ by taking $m=1,n=t$. For **one fixed network** with $s>0$, the inferred $k(t)$ at nonunit positive contrasts must be nonincreasing. Equality at any two distinct such contrasts forces a single divider and spur as above to match **every** positive contrast. This concerns scalar gains with fixed moments. A separate four-vertex synthesis at each contrast gives no such guarantee.

To prove it, quotient the free variations by the kernel of $C=G+H$. Let $T_H$ represent the restricted $H$ in the $C$-inner product. Its eigenvalues lie in $[0,1]$. Since $C(u,y)=-H(p,y)$, the zero eigenspace has no $u$-component. Write $u_\lambda$ for the spectral components, $d_\lambda(t)=1+(t-1)\lambda$ and $\rho_\lambda=(1-\lambda)\|u_\lambda\|_C^2$. The positive weights sum to $s$ and have $0<\lambda<1$. Harmonicity gives $v=t[I+(t-1)T_H]^{-1}u$ in the quotient. Thus

$$
F/n=H(p,r)=A-t\sum_\lambda\|u_\lambda\|_C^2/d_\lambda(t)
 =B-(t-1)Z(t),\qquad Z(t)=\sum_\lambda \rho_\lambda/d_\lambda(t).
$$

Define $\ell(t)=\sum_\lambda\lambda\rho_\lambda/d_\lambda(t)\,/\,Z(t)$. Then $s=Z(t)[1+(t-1)\ell(t)]$. In the synthesized cell $F(k)/n=B-(t-1)s/[1+(t-1)s/(B-k)]$, so comparison at $t\ne1$ gives $k(t)=B-s/\ell(t)$. For $0<t_1<t_2$, expansion and pairing yield

$$
Z(t_1)Z(t_2)[\ell(t_1)-\ell(t_2)]
 =(t_2-t_1)\sum_{\lambda<\mu}
 \frac{\rho_\lambda\rho_\mu(\lambda-\mu)^2}
 {d_\lambda(t_1)d_\lambda(t_2)d_\mu(t_1)d_\mu(t_2)}.
$$

This is strict precisely with at least two distinct active eigenvalues. With one, $k(t)$ is constant and the unit contrast follows from $B$. For example, old conductances $G_{21}=1,G_{31}=2$ and new $H_{02}=H_{03}=1$ give $(A,B,D)=(2,7/6,25/36)$. At $m=1,\ n=2,3$ the gains $5/3,39/20$ give $k=1/30,2/77$, strictly decreasing. Conversely the individually feasible choices $k=0,2$ at the same two contrasts for $(10,6,4)$ violate monotonicity and cannot come from any fixed network. **Stop** at finite-dimensional spectral decomposition and positivity of a sum of squares. The inequality is a necessary test, with no general sufficiency claim for multiple contrasts.

## E · Weight-space interpolation and limits of observation

### Layer 1 · Observable error

Use $\bar f_t=(1-t)f_A+tf_B$ for endpoint chords, $\Delta=B-A$, $t\in[0,1]$. For $M=UV=L^\top R$, multiplying chords gives

$$
M_t-\bar M_t=-t(1-t)\Delta U\,\Delta V.
$$

For a single ReLU unit with $h=[ax]_+$ and output $wh$, the exact additional term is $-w_t g_t$, with $g_t=\bar h_t-[\bar a_t x]_+\ge0$. The first term is $-t(1-t)\Delta w\,\Delta h$. Positive rescaling $(a,w)\mapsto(sa,w/s)$ gives midpoint error $(s+s^{-1}-2)wh/4$. On a covered cell $Av\le r$, a sign certificate $\lambda\ge0$, $\lambda^\top A=s a^\top$, $\lambda^\top r+sb\le0$ proves $s(a^\top v+b)\le0$. Thus tropical Farkas elimination can delete a dead unit ($s=1$) or multiply out an active one ($s=-1$). A changing sign invalidates that fixed-gate reduction unless other terms cancel.

### Layer 2 · Quotient and ordered products

Full-rank matrix factorization is unique up to $(U,V)\mapsto(UD^{-1},DV)$. Indeed $\operatorname{im}(UV)=\operatorname{im}U$ when $V$ is onto, and injectivity of $U$ then fixes the change of basis. The bilinear product error becomes $t(1-t)UD^{-1}(D-I)^2V$. One interior zero forces $(D-I)^2=0$ by cancellation. Without those ranks the sandwich can hide a nonzero middle factor. This is a **product** obstruction even for commuting scalar scales. The commutator vanishes for all scalars.

**Prediction 3a · Exact depth criterion.** Let $F(t)=\prod_{i=L}^{1}(A_i+tE_i)=\sum_{r=0}^L C_rt^r$ with compatible, possibly rectangular layers. $C_r$ sums the ordered products obtained by replacing precisely $r$ factors $A_i$ with $E_i$. Distributivity gives

$$
F(t)-\bar F(t)=-t(1-t)\sum_{r=2}^L(1+t+\cdots+t^{r-2})C_r.
$$

The scalar polynomials multiplying the ordered sums have distinct leading degrees. Equality on the whole path is equivalent to $C_2=\cdots=C_L=0$. For equal endpoints this also forces $C_1=0$. This criterion measures matrix output, which implies identical losses for a constant output. A loss alone can be insensitive to output changes. For varying ReLU gates apply polynomial equality on each fixed-mask interval against the **global** chord, checking the breakpoints by continuity.

### Layer 3 · Sharp obstructions

* **Sampling.** For $L\ge2$, $L-1$ distinct interior checks suffice, since the defect also vanishes at both endpoints. Fewer cannot certify arbitrary products of affine layers. The sampling bound assumes a single polynomial throughout the interval. At $L-2$ prescribed interior nodes, include 0 and 1 to form $r_1,\ldots,r_L$. The column $(1,t-r_1)^\top$, middle diagonals $\operatorname{diag}(1,t-r_i)$ and row $(1,t-r_L)$ give $1+\prod_i(t-r_i)$, indistinguishable from 1 there.
* **Moments.** Newton's recursion $k e_k=\sum_{j=1}^k(-1)^{j-1}e_{k-j}p_j$ determines the root multiset up to known width three from three powers. At width four $(1,5,8,12)$ and $(2,3,10,11)$ have $(26,234,2366)$ but fourth powers sum to 25458 and 24738. The missing constant coefficient permits a collision.
* **Routing.** For the wire $W$, old byte $V$ and next byte $Y$, $H(W|V)=I(W;Y|V)+H(W|V,Y)$. Empirical wire-permutation measurements report 93.2–97.1% residual entropy fraction at lags 4–7 under mod-4 byte routing. This is data-dependent. Averaging the $S_5$ wire permutations is $P=\mathbf1\mathbf1^\top/5$. Any nonconstant vector in an invariant subspace of $\ker P$ yields a coordinate difference by subtracting a transposition, whose orbit spans $\ker P$. Hence the gate $PG+\sigma(b)(I-P)G=G_{\rm inv}+\sigma(b)\Delta G_{\rm std}$ attenuates only the moving component before quantization. A logistic gate removes it in the limit $b\to-\infty$. No entropy identity guarantees a trained improvement.
* **Memory.** Let $q\ge2$ and $K\ge1$ be integers. Then $K$ independent uniform $q$-ary values require $q^K$ distinct states for exact arbitrary queries. $S<K$ slots of the same alphabet with no side channel fail by counting. $K$ suffice with direct addressing. For a uniform independent key, independence and entropy subadditivity bound the information per key by $(S/K)\log_2 q$. Grouping errors by their indicator gives $h_2(e)+e\log_2(q-1)\ge(1-S/K)\log_2 q$ for average error $e$.
* **Ridge.** For $m>0$ observations in $d$ dimensions and ridge $a>0$, $H=X^\top X/m$ has a kernel of dimension at least $d-m$ for $m<d$, with inverse gain $1/a$ there for $H+aI$. $m\ge d$ alone does not imply full rank. For $H=\operatorname{diag}(1,0)$, relative squared inverse gain against the first axis is $\cos^2\theta+((1+a)/a)^2\sin^2\theta$. This does **not** determine the optimum or a baseline crossover. A sufficient scalar shrinkage model takes a unit signal plus two zero-mean uncorrelated errors of total expected squared norms $v=c_1d/m+c_2\sin^2\theta$, divided together by $1+a$. Squared risk exceeds $v/(1+v)$ by $(a-v)^2/[(1+v)(1+a)^2]$, so $a^*=v$ under these assumptions. The additive variance law is an input. Even with $m<d$, noiseless prediction along a unit eigenaxis alone favors $a=0$ using the pseudoinverse. Empirical quantizer crossovers remain regime-dependent (e.g., shifting between $0^\circ$ and $90^\circ$ under rotated calibration spectra, or OOD MSE moving from 0.356643 to 0.366641 as ridge $a$ increases from 0.01 to 0.5).

### Layer 4 · Sharp nilpotence and constructive bypass

**Prediction 3b · Depth bounds nilpotence.** For invertible square bases and equal products at both endpoints, transport layers to input coordinates by $P_i=A_i\cdots A_1$, $P_0=I$. Then $P_L^{-1}F(t)=\prod_{i=L}^1(I+tN_i)$ where $N_i=P_i^{-1}E_iP_{i-1}$. If the second endpoint is $D_iA_iD_{i-1}^{-1}$ with endpoint gauges identity, then $I+N_i=H_iH_{i-1}^{-1}$ for $H_i=P_i^{-1}D_iP_i$.

On an exact path this product is identically $I$. In formal power series the inverse of each factor is the cyclic product of the other $L-1$ factors, of degree at most $L-1$. Comparing degree $L$ with $\sum_{r\ge0}(-tN_i)^r$ forces **$N_i^L=0$**. In width $w$ the index bound is $\min(w,L)$ by rank descent. It is sharp. In width $L$ take the first $L-1$ increments in input order $E_{L-1,L},\ldots,E_{12}$ (matrix units), and the last $-J$ with $J=\sum E_{i,i+1}$. The first factors multiply to $\sum_{r=0}^{L-1}t^rJ^r$ and the last cancels it. Pad by identities or unused dimensions as needed. Nonzero words can cancel.

At depth three reverse the first two increments and replace the last by $-J+J^2$. All individual Jordan types persist but the product is $I+t(1-t)E_{13}$. Even an interface $H_i$ need not be unipotent. The exact sequence $E_{12},E_{21},-E_{21},-E_{12}$ in width two gives $H_2$ of trace 3. Ordered coefficients remain decisive.

**Prediction 3c · Two-parameter rational path.** For $D+I$ invertible put

$$
C=(D-I)(D+I)^{-1},\quad X=tC+u t(1-t)K,\quad H=(I+X)(I-X)^{-1}.
$$

Where $I\pm X$ are invertible, $(UH^{-1},HV)$ contracts exactly, anchored at $I,D$. The same cancellation holds at every internal interface using $H_i A_i H_{i-1}^{-1}$. This is a rational Cayley chart without a geodesic optimality claim. $D=-2I$, $u=0$ hits a pole at $1/3$. Positive diagonals commute with ReLU as maps. A shear can fail.

A direct check also shows why the straight interpolation of a scalar gauge and its inverse generally fails. At $D=2$ the two midpoint factors are $3/2,3/4$ and the product is $9/8$. The paired construction uses one factor and its actual inverse throughout. For a shear bend $K=E_{12}$ in the example below the triangular matrices $I\pm X$ have nonzero diagonal for every $t\in[0,1]$, so this failure of ReLU invariance is independent of singularities.

The exact synthetic test uses $U=V=I_2$, $D=\operatorname{diag}(2,1/2)$, samples $\pm(1,-1)$, class zero for both, teacher logits at the endpoint for MSE. For $|u|\le1$, $K=\operatorname{diag}(1/4,0)$ keeps $|X_{ii}|\le1/3+1/16<1$. The straight path scales logits by $1+t(1-t)/2$. Both losses peak at the midpoint.

| Model | Straight MSE per scalar | Straight mean CE increase, nats | Paired increases |
|---|---:|---:|---:|
| Bilinear | $1/64$ | $(0.098278,0.098279)$ | both 0 |
| Two-layer ReLU | $1/128$ | $(0.030388,0.030389)$ | both 0 |

Opposite endpoint contrasts $\pm d$ with $d=2,1$ give exact CE increase $\log[\cosh(9d/16)/\cosh(d/2)]$. The oracle encloses $\cosh$ through degree 14 plus at most twice its next term for arguments in $[0,2]$, then encloses $\log r$ by the positive atanh series at $(r-1)/(r+1)$ with geometric tail. It checks depths 2–6 and 54 rational chart points including $K=E_{12}$, which breaks the ReLU orbit at $(t,u)=(1/2,1)$.

**Stop.** Coefficient uniqueness, finite rank, representation decomposition and information capacity supply exact failure tests. The depth bound with sharp chains and matched path controls is an N1 candidate. Polynomial expansion, Cayley inversion and classical entropy inequalities are N0. Sources are the companion gauge-quotient, tropical Farkas, balanced-product, and ridge-quantization studies. No training or quantizer experiments were repeated.

## Cross-cluster meta-peel · From divided differences to network size

### Layer 1 · What survives elimination?

An exact solution must reproduce observables after the unmeasured variables are eliminated. In A the excess Gram lives across the two row-parity classes. In B the unknown heights enter only through products. In C the secant residual lies along a single contrast. In D harmonic variations disappear in the energy quotient. In E the product removes the internal basis, while its polynomial coefficients retain ordered interactions. These give different kinds of tests.

### Layer 2 · Which operators really transfer?

| Passage | What transfers | Matched failure |
|---|---|---|
| A to B | A one-dimensional Gram factor fixes pair products up to signs | A also requires sign entries and parity. A real residual factor cannot produce a Barba design by itself. |
| B to D | One common block, two borders and complementary minors | The pin residual has rank at most one. The energy determinant can be strictly positive. |
| C to D | Eliminate affine freedom, then measure a residual in a weighted inner product | Scalar response observes one contrast. It cannot infer all boundary currents. |
| C to E | Annihilation of low-degree polynomials, followed by checking the remaining coefficients | Moving ReLU masks split the polynomial into pieces. Collinear samples in one piece do not certify the rest. |
| A to E | An invariant can leave an undetectable choice | Coprime integer factors, a finite state count and a matrix product use different obstruction proofs. |

**Future-back question.** Suppose one could tell from repeated scalar gains whether a single divider and spur explain the entire contrast curve. What could a second active mode leave in the data that no change of basis could hide? Take C's divided differences of D's gain and apply B's rank test to the resulting matrix.

### Layer 3 · A contrast-only lower bound on network size

**Further prediction, N1 candidate.** Use D's fixed-network notation $g(t)=F/n$, extended to real $t>0$ using $m=1,n=t$. For two increasing lists of $r$ positive contrasts with all $2r$ entries distinct, form the cross divided differences

$$
\mathcal L_{ij}=\frac{g(y_j)-g(x_i)}{x_i-y_j}
=\sum_\lambda\frac{\rho_\lambda}{d_\lambda(x_i)d_\lambda(y_j)}.
$$

Only distinct active $\lambda\in(0,1)$ occur. The equality follows by subtracting D's two fractions. Let $V(x)=\prod_{i<j}(x_j-x_i)$. Cauchy–Binet gives

$$
\det\mathcal L=V(x)V(y)\sum_{|J|=r}
\frac{V(\lambda_J)^2\prod_{\lambda\in J}\rho_\lambda}
{\prod_{\lambda\in J}\prod_{i=1}^r d_\lambda(x_i)d_\lambda(y_i)}.
$$

Indeed $1/d_\lambda(x)=\lambda^{-1}/(x+\lambda^{-1}-1)$. For $1/(x_i+z_j)$, clearing the product of denominators makes the determinant alternating in both lists, of total degree at most $r(r-1)$. Divisibility by the two Vandermondes leaves a constant, fixed at one by setting $x_r=-z_r$ and inducting. Substitution gives sign $(-1)^{r(r-1)/2}$ in each factor, so both signs cancel.

Thus **any** such $2r$ samples detect at least $r$ modes exactly when the determinant is positive. A zero determinant implies fewer, since every summand for an active subset is positive. Each distinct active eigenvalue requires at least one independent free voltage direction. For D's two dividers, $g(t)=1/(1+t)+2/(2+t)$. Lists $(1,3),(2,4)$ give determinant $1/5400$, excluding one free vertex even without $A$. Proportional divider conductances repeat an eigenvalue and collapse that determinant.

### Layer 4 · Sharp realization and the invisible spur

Let $R$ be the true number of distinct active modes. Rewriting the spectral formula gives

$$
g(t)=k+\sum_\lambda\frac{\rho_\lambda}{\lambda d_\lambda(t)},\qquad
k=B-\sum_\lambda\rho_\lambda/\lambda=\lim_{t\to\infty}g(t)\ge0 .
$$

The inequality follows from nonnegative gain at each positive contrast. Put a direct added edge of conductance $k$ across unit-span terminals. For each active $\lambda$ use one new free vertex with added conductance $h_\lambda=\rho_\lambda/[\lambda(1-\lambda)]$ to terminal 0 and old conductance $h_\lambda(1-\lambda)/\lambda$ to terminal 1. Its gain divided by $t$ is the corresponding fraction. Thus $R$ free vertices are necessary and sufficient **over real conductances** for the entire scalar curve. They also give $B=g(1),\ D=B+g'(1)$.

To preserve the chosen $A$ as well, add the nonnegative amount

$$
A-k-\sum h_\lambda=A-B-\sum_\lambda\frac{\rho_\lambda}{1-\lambda}=\|u_1\|_{G+H}^2
$$

on a spur with old voltage zero and new voltage one. Here $u_1$ denotes D's spectral component at eigenvalue one, since $A-B=\|u\|_{G+H}^2$. If this quantity is positive, one more free vertex is necessary. Indeed the poles $1-1/\lambda$ have strictly positive residues $\rho_\lambda/\lambda^2$, fixing the active modes and weights uniquely for the full curve. A nonzero component at eigenvalue one uses an additional independent direction. This includes the flat case $R=0$.

The construction is rational for rational modes, weights and $B$, with rational $A$ when preserving the spur. A rational graph can have irrational modes. Old edges $21,31$ of weights $1,2$ and added edges $02,23$ of weight one give $g(t)=(2+3t)/(2+5t+t^2)$ by solving two current equations. The two uncancelled poles have discriminant 17, so rational independent dividers alone cannot reproduce this curve. This does not affect the single-contrast rational synthesis in D.

**Stop.** The active count is fixed by determinant rank and positivity. The extra direction is fixed by the observed initial energy. No further independent obstruction is needed for this real scalar realization problem. The oracle checks 60 minors across zero to four modes, including repeated parameters and invisible spurs, plus the $1/5400$ witness and the coupled irrational-pole example. The claim uses exact data. Near-coincident poles can make a floating-point rank estimate unreliable.

### Law 4 · Stop ledger and verification scope

| Peel | Last productive test | Why stop |
|---|---|---|
| A | Perfect-power exclusion, fixed valuation and Pell descent | Coprimality decides that test. Existence at other surviving orders needs a separate design. |
| B | Compare all pairwise branches with joint realizability | One-dimensional sign products and inertia are sufficient. |
| C | Separate the positive roots and evaluate the power-shell margin | A positive quotient and monotonicity exhaust the positive domain. |
| D | Reject incompatible scales and identify the equality case | The difference is a positive sum of squares. |
| E | Reverse a chain, remove a chart inverse, hide a fourth moment | Coefficient uniqueness, representation theory and entropy bounds delimit the exact claims. |
| Cross | Count modes and recover the hidden spur | Positive minors and the dimension lower bound match the construction. |

The marginal yield of another restatement at each listed stopping point is zero. This local stopping decision makes no claim that future research is exhausted. Classical and inherited facts receive N0 here. N1 means a candidate synthesis, specialization or constructive certificate within these receipts. No external priority search, N2 claim, historical dating claim or independent formal build is part of this work.

## Reproduction and local evidence

Run from the repository root with a standard-library Python 3.10+ on Linux.

~~~bash
export CUDA_VISIBLE_DEVICES=""
./replay.sh
~~~

The replay sets a 200,000 KiB virtual-memory ceiling per process, runs the complete suite sequentially in the three modes below, compares their stdout byte for byte with each other and with [VERIFIED.txt](VERIFIED.txt), then checks the [manifest](SHA256SUMS). RSS is reported separately on stderr. The recorded run used Python 3.14.8. No external data, dependencies or network calls are needed.

~~~bash
python3 -I -B verify.py
python3 -I -O -B verify.py
python3 -I -B -W error verify.py
sha256sum -c SHA256SUMS
~~~

[verify.py](verify.py) compiles each baseline and every single-site source mutation in a separate namespace. It checks uniqueness of the edit and resulting source, rejects bare assertions, and requires the designated ValueError for each mutant. Survival, a different rejection, syntax failure or an unrelated exception fails the run. The mutation suite checks test sensitivity across the enumerated single-site mutations.

| Exact certificate | Main independent comparisons | Mutants killed |
|---|---|---:|
| [prediction_a.py](prediction_a.py) | integer square scan vs factor formulas, direct Hamming Grams vs completions | 15/15 |
| [prediction_diff.py](prediction_diff.py) | Newton table vs series, projected normal equations, direct signs at isolating endpoints | 14/14 |
| [prediction_gram.py](prediction_gram.py) | masked distances vs coordinates, 1,715 symbolic-identity instances including singular data, 46 inverse graph syntheses, contrast minors vs spectra | 18/18 |
| [prediction_e.py](prediction_e.py) | matrix coefficients vs multiplication, chart inverses, rational bounds on log loss, power sums | 19/19 |
| **Combined** | **Identical stdout in all three modes** | **66/66** |

The synthetic losses and geometric measurements were recomputed from explicit small fixtures. The empirical learning results are context from the receipts. No training, Lean or Lake builds, GPU work, paid services, remotes, pushes or PRs were used.

### Targeted source map

The mathematics is reproduced above so the tests run completely standalone.

- **Method and A** — Barba completion and parity obstruction (`barba-completion-dyadic-extremal`).
- **B and C** — Pinned simplex completion (`simplex-completion-dirichlet-elimination`), null-anchor boundaries (`continuum#46`), and confluent cubic power-gap conventions.
- **D** — Four-vertex Rayleigh classification (`math0#87`), using the $F$ scale convention on $mG+nH$.
- **E** — Gauge quotients (`gauge-quotient-weightspace-lean`), tropical Farkas folding (`tropical-farkas-and-gl-merge`), and balanced-product depth merging (`balanced-product-depth-merge-scaling`).
