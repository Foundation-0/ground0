<!-- SPDX-License-Identifier: Apache-2.0 -->
# How Many Old Tips a Triangle Test Needs, Why a Cone Restores Diameter Two, and Where Shears Stop in Dimension Ten

In the triangle coding of the Ackerman–Freer–Knight construction a new test is possible from a listing exactly when four Hall cuts hold, so a test of pattern size $k$ needs $2(k-1)\le n$ slots and one fixed mask for a whole family costs exactly $4m-2r+\lfloor s/2\rfloor$. Under the three local laws diameter two collapses the graph to a single owner, yet adjoining one apex gives a diameter-two coding that keeps decidability, smallness, elementarity and thinness. For a compact five-block $Q\simeq S^2\cup_7e^3$ in five-space $H_1(\partial Q)=\mathbb Z/7$, and on a finite boundary connected sum of such blocks the homeomorphism action on $H_2$ is monomial, so no shear is realised there; the open glued space and the dimension-ten count stay open.

**Originating public study (merged):** [`Foundation-0/math0#141`](https://github.com/Foundation-0/math0/pull/141), merged as [`acdce3e18aceb5f9293c40966a08f4e90152cb42`](https://github.com/Foundation-0/math0/commit/acdce3e18aceb5f9293c40966a08f4e90152cb42) ([`studies/t3-capacity-mask-and-vaught-obstructions/`](https://github.com/Foundation-0/math0/tree/acdce3e18aceb5f9293c40966a08f4e90152cb42/studies/t3-capacity-mask-and-vaught-obstructions)). The graph laws, the T3 extension and the decidable counterexample are those of `cameronfreer/vc-simpler` at `b5ffa7c7427a4cfd79a63b049972025a714e5cb6` (`VCSimpler/FO/Triangle*.lean`, `DecidableFirstOrderCounterexample.lean`); the dimension question is §§2–6 of *Smoothings and Vaught* v1.3 in `elliotglazer/astra-6-3-math` at `52b88b2a1b00d7c1859ed19c401edaa1e5c9b090`. The originating study links each at those commits.

## Four cuts decide the mask

An owner lies in at least two triangles; every other vertex, a tip, has a unique owner and partner. T3 asks for two fresh partners at an owner $o$ whose neighbourhoods on a finite partner-closed set $D$ of old tips are exactly $A,B\subseteq D$. Take a length-$n$ listing with range $D$, masks selecting $A$ and $B$, and slot counts $(a,b,c)$ for first, second and unselected. Fix $k\ge6$ and the new position $i$; put $r=k-1$, $s=\deg(i)$ in the single-link pattern and $d=r-s$.

> **Claim.** A finite graph satisfying the three local laws admits a ready listing with these masks and a new test at $i$ exactly when
> $$a\ge d,\qquad b\ge d,\qquad a+b\ge2d+s,\qquad c\ge s.$$

Each inequality is a Hall cut for unit demands of sizes $d,d,s,s$ on slot colours $\{A\},\{B\},\{A,B\},\{C\}$; a deficit of one already blocks fractional flow. Adding the last two cuts gives $k\le\lfloor n/2\rfloor+1$. Conversely the loads $(d+x,r-x,s)$ with $x=\max(0,r-b)$ are drawn on a bipartite tip graph with two private partner pairs per owner, so the criterion is sharp over legal diagrams. At $n\ge2r$ the minimum number of slot recolourings is

$$h=(s-c)_++\max(0,\,d-a,\,d-b,\,2d+s-a-b),$$

and below $2r$ no edit works; the verifier builds the optimal transport of multinomial mass along unit edits, then damages it and checks that conservation fails.

## One fixed mask for a family

For nonempty diagrams with at most $m$ pairs and $j$ nonempty rows, allowing row exchange, the minimum totals are $2m$, $3m-1$ and $4m-2$ for $j=0,1,2$. With $m=\lfloor n/2\rfloor\ge r$, one fixed mask for the family admitting the specified $(k,i)$ has minimum length

$$\boxed{4m-2r+\lfloor s/2\rfloor},$$

and over every position at fixed $k$ the maxima $(m,m-1,2m-2r+3)$ give $4m-2r+2$. These are exact-image minima; they bound nothing about arbitrary equivalent axiom systems.

## Diameter two, after a cone

Within the local laws two owners are never adjacent and never share a neighbour, so diameter two would leave one owner and a matching on everything else, a single countable graph. Adjoin one vertex adjacent to the whole base. The tips contain every finite triangle-free graph, in particular the Mycielski graph of the pentagon, which needs four colours; every base neighbourhood has maximum degree one, so only the apex has a neighbourhood receiving a homomorphic image of it. That positive existential definition forces homomorphisms to fix the apex, and the source theorem applies off it. Splitting each quantifier into apex and base cases gives a decidable $\forall\exists$ presentation, and deleting the apex recovers the original isomorphism classes, so a perfect antichain upstairs would contradict thinness in the base. Diameter one forces a complete graph, so two is sharp for the recoded problem.

## Where the torsion lives

Degree seven on a two-sphere produces torsion that the product with $S^5$ carries to $H_7$; the smoothing calculation uses the kernel of seven on $\mathbb Z/28$ (size seven) and the unit $\pm6$ modulo seven detecting $p_2$. At levels $(0,0,1)$ over $\mathbb F_7$, permutations within levels leave 196 orbits of functionals, unit scalings leave six, and flag-preserving shears leave three, of sizes $1,6,336$. So equal cuts give equal classes only if those shears come from homeomorphisms.

For the compact block $Q$, Mayer–Vietoris in $S^5$ makes $H_2(\partial Q)\to H_2(Q)$ onto, and duality gives $H_2(Q,\partial Q)=H^3(Q)=\mathbb Z/7$, hence $H_1(\partial Q)=\mathbb Z/7$. On a finite boundary connected sum $P$, van Kampen and a Grushko decomposition (only one indecomposable factor per block reaches the prime-order abelianisation) make the action on $H_1(\partial P)$ a permutation followed by unit scalings; the connecting map and $H^3(P)=\operatorname{Ext}(H_2(P),\mathbb Z)$ carry that monomial action to $H_2(P)$, so no self-homeomorphism of $P$ realises a shear. Thickening by the interval matters: without it the restoring two-spheres sit in a four-manifold and the strict inequality $2+2<5$ is lost. A perfect pairing does not exclude shears either, since $(a,b)\mapsto(a+b,b)$ and $(c,d)\mapsto(c,d-c)$ preserve $(ac+bd)/7\bmod1$.

## Scope

The capacity, edit and mask-length statements have elementary proofs for arbitrary sizes in the originating study. The diameter argument takes the source theorem as input. The topological statements are written arguments, and passing to the open glued space removes the compact boundary on which the monomial argument depends: whether the homeomorphism action is transitive on each required cut fibre remains the precise open test, and **no dimension-ten smoothing count is claimed**. There is no proof-assistant replay and no priority claim.

## Verification

Standard-library Python only, Python 3.11 or later. The verifier rewrites `CERT.json` beside itself byte for byte and records its own SHA-256 inside it. It checks 1,249,500 load triples, 369 local graph witnesses with edge deletions, 12 exact flow objectives through $n=128$, 19,607 partner assignments, 84 constrained minima, all 65,536 cross masks between two owners with two pairs each, the finite marker, the Moore group arithmetic and four finite flags.

```bash
cd theorems/t3-capacity-masks-diameter-two-torsion-shears
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 $flags verify_study.py   # PASS 79b93512...
done
sha256sum -c SHA256SUMS
```

`CERT.json` SHA-256: `79b93512f4f29c4104670bfebde968b94097246082724c5960bda66422bbe6de`. Both files are byte-identical to the merged `math0` study above (its tree equals the reviewed head `668cfbf1`).
