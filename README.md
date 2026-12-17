# Ground Zero

**A permanent, cryptographically anchored ledger of verified theorems, formal proofs, architectures and discoveries — together with directly hosted Pure-`Init` Lean `4.36.0` theorem packages.**

**14,106 verified Pure-`Init` Lean 4.36.0 public declarations** across the preservation ledger (6,043) and [hosted packages](packages/README.md) (8,063).

The ledger pins 100 entries from 56 public repositories to their originating commits and UTC timestamps. Of these, 92 have annotated preservation tags and repository anchors. The 37 hosted libraries contain 60 proof modules and 91 private helpers. The [theorem dossiers](theorems/README.md) carry their own derivations and replay instructions and are counted separately.

<!-- DOSSIER_STATS_START -->
The catalog contains **65 theorem dossiers**. 11 indexed source PRs (9 physics and historical science, 2 AI/ML) with 86,492 exact checks and 19 CPU tests. The latest indexed source commit is dated 2026-12-16 UTC.
<!-- DOSSIER_STATS_END -->

## At a glance

| Measure | Count |
| --- | ---: |
| Verified public breakthroughs indexed (ledger) | **100** |
| Externally anchored Pure-Init Lean 4.36.0 theorems (ledger) | **6,043** |
| Directly hosted Pure-Init Lean 4.36.0 packages ([`packages/`](packages/README.md)) | **37** (`60` modules, **8,063** public theorems + `91` private helpers) |
| Combined verified declarations (ledger + hosted packages) | **14,106** |
| Topic directories | 11 |
| Originating public repositories | 56 |
| Originating organizations | 6 |
| Annotated preservation tags | 92 created, 8 to be created (see below) |
| Novelty tiers | `N1` x 87, `N2` x 13 |

## Hosted Pure-`Init` Lean `4.36.0` packages (`packages/`)

Thirty-seven standalone Lean `4.36.0` packages (`packages = []`, zero Mathlib, zero `Classical.choice`, zero `sorryAx`) now live directly under [`packages/`](packages/README.md) (`7,279 []`, `212 [propext]`, `5 [Quot.sound]`, `567 [propext, Quot.sound]`, `0` disallowed axioms; `71/71` baseline `leanchecker --fresh` passes plus CI kernel replay across all 37 hosted packages). They include:

- **Sum-vs-OR wire record (`N1`):** [`sum-or-gap-148-q149-lean`](packages/sum-or-gap-148-q149-lean/README.md) (`306/306 []`), tightening the 24-rectangle disjoint partition of $B \otimes B$ to `|P| + |Q| = 63 + 85 = 148 < 154 < 157` so the constructive projective-plane separation triggers at prime `q = 149` ($N = 22{,}351$: unequal `83,771,548 < 83,816,250`, equal `1,872,377,869,348 < 1,873,377,003,750`).
- **Pure mathematics & classical exactness:** [`sum-or-gap-ulas18-lean`](packages/sum-or-gap-ulas18-lean/README.md) (`331`), [`alkashi-iterative-cert-lean`](packages/alkashi-iterative-cert-lean/README.md) (`295 []`), [`incentre-cwc-bridge-lean`](packages/incentre-cwc-bridge-lean/README.md) (`243 []`), [`f4-octonion-cert-lean`](packages/f4-octonion-cert-lean/README.md) (`168 []`), and [`open-math-probformer-holonomy-lean`](packages/open-math-probformer-holonomy-lean/README.md) (`703 []` across `OpenMathLifts`, `ProbFormerShift`, and `WeightSpaceHolonomy`).
- **Categorical cybernetics, polynomial trees, and sequential/safety-cone compiler certificates (`756/756 []` Wave-2 additions):** [`ground0-para-polytr-lean`](packages/ground0-para-polytr-lean/README.md) (`335 []` across `Ground0ParaOptic`, `Ground0PolyTr`, and `Ground0PCWSCFunctor`), [`pc-wsc-seq-lean`](packages/pc-wsc-seq-lean/README.md) (`266 []` across `PCWSCSeqDepthCert` and `SmolLM2SeqDepthCert`), and [`braid-sw-plato-lean`](packages/braid-sw-plato-lean/README.md) (`155 []` in `SafetyWireConeCert`).
- **Weight-space compilation, extranumeric continuum geometry, and four physical-mechanism operator pillars (`1,741/1,741 []` Wave-3 additions):** [`pc-wsc-v1-lean`](packages/pc-wsc-v1-lean/README.md) (`275 []` across `PCWSCCompositionCert` and `PCWSCEmittedCert`), [`math2stat-wsp-v1-lean`](packages/math2stat-wsp-v1-lean/README.md) (`292 []` in `MathToStatCompiler`), [`continuum-silisphere-v1-lean`](packages/continuum-silisphere-v1-lean/README.md) (`203 []` in `ContinuumExtranumeric`), [`horology-operators-v1-lean`](packages/horology-operators-v1-lean/README.md) (`240 []` in `HorologyOperators`), [`vehicle-operators-v1-lean`](packages/vehicle-operators-v1-lean/README.md) (`223 []` in `VehicleOperators`), [`f1-hypercar-operators-v1-lean`](packages/f1-hypercar-operators-v1-lean/README.md) (`243 []` in `F1HypercarOperators`), and [`aero-maritime-operators-v1-lean`](packages/aero-maritime-operators-v1-lean/README.md) (`265 []` in `AeroMaritimeOperators`).
- **Holonomic omnidirectional actuation & cross-family Platonic gauge bridge (`511/511 []` Wave-4 additions):** [`omni-roller-operators-v1-lean`](packages/omni-roller-operators-v1-lean/README.md) (`282 []` in `OmniRollerOperators`) and [`platonic-wsp-interp-lean`](packages/platonic-wsp-interp-lean/README.md) (`229 []` in `PlatonicGaugeBridge`).
- **Equivariant elastodynamic preconditioning (`158/158 []` Wave-5 addition):** [`nedo-caelis-precond-v1-lean`](packages/nedo-caelis-precond-v1-lean/README.md) (`158 []` in `NedoCaelisPrecond`, companion to [`aska-physical/optifab#30`](https://github.com/aska-physical/optifab/pull/30)).
- **Continuum Cayley–Menger factorization, Thomson–Schur generating functions, chiral Jacobians & quotient-collapse null theory (`206/206 []` Wave-6 addition):** [`caelis-continuum-inversion-v1-lean`](packages/caelis-continuum-inversion-v1-lean/README.md) (`206 []` in `CaelisContinuumInversion`, companion to [`Foundation-0/continuum#43`](https://github.com/Foundation-0/continuum/pull/43)).
- **Jacobian-space Householder swap / causal-triangle quadrature / bilinear Kronecker risk & exact $\mathbb{Q}[i]$ Cayley–Schur / `0-π` qubit decoupling (`423/423 []` Wave-7 additions):** [`gw-pcwsc-cocycle-v1-lean`](packages/gw-pcwsc-cocycle-v1-lean/README.md) (`198 []` in `GwPcwscCocycle`) and [`qhw-cayley-schur-0pi-v1-lean`](packages/qhw-cayley-schur-0pi-v1-lean/README.md) (`225 []` in `QhwCayleySchurZeroPi`, companion to [`aska-physical/optifab#31`](https://github.com/aska-physical/optifab/pull/31)).
- [**Exact certificate foundations**](packages/exact-cert-foundations-lean/README.md) (`400/400 []`) covers symplectic maps, ultrametric balls and Hensel lifting, transport and speculative decoding, parity obstructions and information loss, and exact attention with a sharp cache eviction bound.
- **Verified compilers, quantization, and sequence/DAG algebras:** [`ws-compiler-cert-lean`](packages/ws-compiler-cert-lean/README.md) (`119 []`), [`cwc-siliquant-cert-lean`](packages/cwc-siliquant-cert-lean/README.md) (`162 []`), [`ssm-lambda0-cert-lean`](packages/ssm-lambda0-cert-lean/README.md) (`101 []`), [`bf16-bitpack-feistel-lean`](packages/bf16-bitpack-feistel-lean/README.md) (`47` public + `30` private), [`chantless-feistel-cert-lean`](packages/chantless-feistel-cert-lean/README.md) (`142`), [`orth-gate-white-cert-lean`](packages/orth-gate-white-cert-lean/README.md) (`148`), [`mla-spec-obstruction-cert-lean`](packages/mla-spec-obstruction-cert-lean/README.md) (`190`), [`pr-collapse-whitening-cert-lean`](packages/pr-collapse-whitening-cert-lean/README.md) (`264`), [`dag-guard-cert-lean`](packages/dag-guard-cert-lean/README.md) (`118 []`), and [`swa-yarn-qknorm-cert-lean`](packages/swa-yarn-qknorm-cert-lean/README.md) (`180`).
- **Relativistic $O^+(1,d)$ Minkowski invariants & neural weight-space gauge quotients (`236 []` public + `35 []` private):** [`relativistic-verge-causalgram-lean`](packages/relativistic-verge-causalgram-lean/README.md) (`181 []` across `CausalGramArithmetic`–`CausalGramFrames` and `RelativisticVerge`) and [`gauge-quotient-weightspace-lean`](packages/gauge-quotient-weightspace-lean/README.md) (`55` public + `35` private `[]` across `GaugeMatrix`, `GaugeOrbit`, `GaugeTraces`, and `GaugeExamples`).
- **All-dimension multi-stiffness elasticity & primal–dual `GF(7)` Delsarte LP sharpness (`115 []` public + `26 []` private):** [`incentre-elastic-all-n-lean`](packages/incentre-elastic-all-n-lean/README.md) (`71` public + `13` private `[]` in `IncentreElasticAllN`, companion to [`Foundation-0/incentre-lattices#118`](https://github.com/Foundation-0/incentre-lattices/pull/118)) and [`gf7-delsarte-sharpness-lean`](packages/gf7-delsarte-sharpness-lean/README.md) (`44` public + `13` private `[]` in `GF7DelsarteSharpness`, companion to [`Foundation-0/gfq-codes#21`](https://github.com/Foundation-0/gfq-codes/pull/21)).

See [`packages/README.md`](packages/README.md) for the complete package table, axiom breakdowns, honest scope boundaries, and upstream pull-request links.

## Accrued theorem dossiers (`theorems/`)

Standalone mathematical theorems, Pure-`Init` Lean `4.36.0` closures, exact derivations, and standard-library rational/integer checkers live under [`theorems/`](theorems/README.md):

- **Unique Barba completion & dyadic extremal theorem (`M(2^t) = 2^t` for $t \ge 3$):** [`barba-completion-dyadic-extremal`](theorems/barba-completion-dyadic-extremal/README.md) (`401` Pure-`Init` `[]`-axiom theorems at source verification, `389/389` mutants, `N1` candidate pending full prior-art check).
- **Relativistic $O^+(1, d)$ invariants & signature obstructions:** [`relativistic-verge-invariants`](theorems/relativistic-verge-invariants/README.md) (`121/121` exact-$\mathbb{Q}$ directed causal queries, zero Casimir drift, boost recovery vs. Euclidean $SO(3)$ breakdown).
- **Exact gauge quotients & width-4 PTE collision:** [`gauge-quotient-pte-obstruction`](theorems/gauge-quotient-pte-obstruction/README.md) (`(1, 5, 8, 12)` vs. `(2, 3, 10, 11)` collision at `(26, 234, 2366)`, width-8 parity collision, and Faddeev–LeVerrier traces).
- **Exact Farkas tropical ReLU folding & GL merge nilpotence law (`(D - I)^2 = 0`):** [`tropical-farkas-and-gl-merge`](theorems/tropical-farkas-and-gl-merge/README.md) (`27` dual Farkas proof bundles and `2,012` exact `Fraction` equalities).
- **Split four-cube antipodal sphere cover (`L >= 34961521/63245986 > 11/20 > 67/130`, endpoint `1 - 1/sqrt(5)`):** [`split-four-cube-sphere-cover`](theorems/split-four-cube-sphere-cover/README.md) (locally verified: `1,179,648` 4D + `2,359,296` 8D exact rational/$\mathbb{Z}[\sqrt{5}]$ checks at `C_8 = 29/40` and `m=6,8` obstructions; provisional upstream summary from open `incentre-lattices#121`: repetition & `SmolLM2-135M` readout).
- **Robust cut-rank (`thm:robust-cut-rank`) & modular-wrap $\kappa^*$ thresholds:** [`robust-cut-rank-modular-wrap`](theorems/robust-cut-rank-modular-wrap/README.md) (locally verified in Python: `20/24` $I_{12}$ hits, `0` violations, exact $\kappa^*$ sweep, iso-moment regrouping counterexample, and Python codec/matvec parity; full-model `SmolLM2-135M` readout marked provisional/unpinned here).
- **Classical rational operators (1877 Zolotarev, 1812 Gauss LNS32, collapsed Padé):** [`zolotarev-lns-pade-classical-operators`](theorems/zolotarev-lns-pade-classical-operators/README.md) (locally verified: exact rational `Z2` alternant, Gauss 1812 table enclosures, and Lambert continuant parity; CPU timing/ULP and real-Hessian numbers provisional from open `hist0ria#6` and `siliquant#154`).
- **Matched-byte `PC-WSC-W` GGUF & joint centered 2-bit KV + `GT-Thorp-192` braid:** [`siliquant-pcwsc-braid-joint-kv`](theorems/siliquant-pcwsc-braid-joint-kv/README.md) (locally verified: exact $H_3$ involution, `GT-Thorp-192` orthogonality with `1/12` 1-sweep / `7/24` 2-sweep $e_0$ bounds, ridge hypotheses $a>0, \operatorname{tr}(H)>0$, and `303/128` bpe wire arithmetic; `SmolLM2-135M` scores provisional pending open `siliquant#153`/`#154` review).
- **Constructive exponential, Hoffman MZV, shared-index cut-rank & bivariate jet engines:** [`exponential-mzv-tensor-jet-engines`](theorems/exponential-mzv-tensor-jet-engines/README.md) (locally verified: exact Krawczyk isolation, Zagier/duality through weight `12`, `r=32` cut-rank attainment, and `21/21` two-fault jet recovery vs. `0/21` Reed–Solomon; full C11/GMP sweeps from merged `math0#91`).
- **Three wells on four convex sites, the triangle caustic at every exponent & regular-simplex rays:** [`riesz-convex-minima-and-simplex-rays`](theorems/riesz-convex-minima-and-simplex-rays/README.md) (locally verified: rational Krawczyk certificates for three strict minima on strictly convex quadrilaterals at $\alpha=50,30,20,12$ and $\alpha_*=12484029160831/2^{40}$, the all-$\alpha$ triangle identities and every face ray of the regular $D$-simplex; Coulomb triangle credited to Kintali and Besevic v2; merged `math0#134`, credit in merged `math0#138`).
- **Beyond companion blocks in Tao's finite shielding problem:** [`tao-isp-beyond-companion-shielding`](theorems/tao-isp-beyond-companion-shielding/README.md) (locally verified: sharp $2/4^M$ with variable links, $c>2/(3M)$ with fixed links, $d=6$ minima `13/11/8/38`, odd-$d$ disk optima `10/38/146`, and $554\le D^*(9)\le558$ with `576` ruled out, and the fixed-radius mass limit $\varepsilon^{2M}W^*\to2/(1-\varepsilon^4)$; merged `math0#135`).
- **Transcendental simplex folds & many-well convex polygons at every exponent:** [`riesz-tao-transcendental-folds-convex-polygons`](theorems/riesz-tao-transcendental-folds-convex-polygons/README.md) (locally verified: Gelfond–Schneider inputs for every equal-weight $\sigma_m$, `246` folds bracketed to $2^{-42}$, `68` strict minima on `20` convex polygons, $m$ wells in one small ball on $2m-1$ circle sites with `40` certified $m=5$ minima; `FoldArithmetic.lean` shipped as `uncompiled_source`; merged `math0#137`).
- **Connected-swap Černý theorems & the trifference pair-LP wall:** [`cerny-connected-swap-and-trifference-lp`](theorems/cerny-connected-swap-and-trifference-lp/README.md) (locally verified: Theorem A on every subset to $n=14$, Theorem B on every labelled tree to $n=6$, fourth-moment constants down to $55/18$, Delsarte-plus-box feasibility at $M=1+(3^n-1)/(2^n-1)$ to $n=16$; open `math0#139`).
- **Carry walls by prime, the disphenoid phase boundary & unit-charge pentagons:** [`carry-walls-disphenoid-thresholds-unit-pentagons`](theorems/carry-walls-disphenoid-thresholds-unit-pentagons/README.md) (locally verified: wall/exception table with exact valuations, $2Ht^2+3t=1$, $\alpha_{\mathrm{crit}}=\max(H,2/H-1)$, nine pentagon interval certificates, $28/9$ row majorant; merged `math0#140`).
- **How many old tips a triangle test needs, a coned diameter-two coding & the $\mathbb Z/7$ torsion boundary:** [`t3-capacity-masks-diameter-two-torsion-shears`](theorems/t3-capacity-masks-diameter-two-torsion-shears/README.md) (locally verified: four-cut capacity criterion, edit certificate and fixed-mask lengths on `1,249,500` triples and `65,536` cross masks; no dimension-ten count claimed; merged `math0#141`).
- **Marked self-avoiding walks, the first joint pair round & 121 negative six-sets:** [`marked-walks-joint-pair-rounds-negative-six-sets`](theorems/marked-walks-joint-pair-rounds-negative-six-sets/README.md) (locally verified: radial and perfect counts, `20,034` rectangle words, paired dual by digest and the $1579/925$ rescue factor; merged `math0#143`).
- **$N-2$ unit-charge wells, disk dimension 558 at two orders & four further exact thresholds:** [`unit-charge-wells-and-disk-dimension-558`](theorems/unit-charge-wells-and-disk-dimension-558/README.md) (locally verified: strip endpoint bounds, 26 rational well enclosures, 620 sector tuples, the `25,966,080`-map Černý census at $n=8$, trifference codes to length eight, 49 carry hits and Hessian thresholds; open `math0#145`).
- **Gap cutoffs, permanental gains & sharp grid covers (joint work with Cinna Davis):** [`three-distance-gaps-permanental-compounds-grid-covers`](theorems/three-distance-gaps-permanental-compounds-grid-covers/README.md) (locally verified: `22,260` even-gap pairs, `84` forbidden sumsets, `328` matrix and reflection choices, `19,116` column multisets; open `math0#146`).
- **Exact binary64 storage walls & the narrowest sound abstention band:** [`binary64-storage-walls-sound-abstention`](theorems/binary64-storage-walls-sound-abstention/README.md) (locally verified: $\kappa^*\in(2^{53},2^{54}]$, $\phi^*=2^{-53.5507}$, shift versus congruence and band optimality in `6,259` exact checks; NumPy experiments stay in open `f0#95`).
- **Each Riesz cusp of a triangle belongs to one vertex, at every exponent:** [`triangle-riesz-cusps-labelled-by-vertex`](theorems/triangle-riesz-cusps-labelled-by-vertex/README.md) (locally verified: all `919` Jacobian coefficients of the labelled chart negative, `27` certified cusps on nine rows, `90` exact eliminations and the integer witness $q=(2197,1690,10)$ at $\alpha=1$; open `math0#148`).
- **The reduced quotient carries the inertia of the potential on dependent sites:** [`reduced-quotient-inertia-dependent-sites`](theorems/reduced-quotient-inertia-dependent-sites/README.md) (locally verified: `116,821` exact checks over `2,164` equilibria for $\operatorname{Hess}\widetilde F=\frac1J(2I-\frac1dS^{-1})$ and the Haynsworth–Sylvester inertia law, six wrong claims rejected; open `math0#149`).
- **The rational abc cutoff at $12j+62$ (reading `abu-aska`'s commentary in `math0#147`):** [`rational-abc-cutoff-12j-plus-62`](theorems/rational-abc-cutoff-12j-plus-62/README.md) (locally verified: `53/53` exact integer checks and `7/7` rejected mutants for $B_j\le T_2(12j+62)$, sharp `decompose_with_Y` at $\delta+G\le2G'+1$; `LogGap 12 75` conditional on the library's named hypotheses, not kernel-checked; open `math0#151`).
- **Three $p$-adic digits per depth for Bala differences at $-4$:** [`bala-differences-all-depth-padic-forcing`](theorems/bala-differences-all-depth-padic-forcing/README.md) (locally verified: `5,913` checks on `324` families for $v_p(G_r)\ge3h-4$, the genus-$g$ floor $3r-4g$, the carry-digit test and the centre law; open `math0#152`).
- **Polycube excess 16 is the affine prime triple $(6t+1,8t+1,12t+1)$:** [`polycube-excess-16-affine-prime-triple`](theorems/polycube-excess-16-affine-prime-triple/README.md) (locally verified: `50/50` checks, singular series in $[11.432678904385404,11.433021899615659]$, not-Carmichael residue, `22,940` triples to $t\le10^7$; infinitude open, Bateman–Horn ratio reported only; open `math0#153`).
- **The rational abc cutoff at $12j+59$, the slope $129/11$ & Smith factors of binary certificates:** [`rational-abc-cutoff-profile-smith-factors`](theorems/rational-abc-cutoff-profile-smith-factors/README.md) (locally verified: three-regime profile with witnesses `10/142/2`, Roth/subspace exponents $2^{49}/2^{77}$, $t\ge10$ at $b=77$, Smith orders $v\lceil L/f\rceil$ vs. $v\lfloor d/f\rfloor$; LogGap and abc forms conditional, not kernel-checked; open `math0#154`).
- **$T(8)=20$ for trifferent codes, certified independently:** [`trifferent-codes-t8-equals-20`](theorems/trifferent-codes-t8-equals-20/README.md) (locally verified: `487,024` unbalanced splits and `427,624,275` balanced lift pairs with `0` completions; known value due to S. Kurz, arXiv:2310.13563; $F\le373/162+3(5/6)^n$; open `math0#155`).
- **Third and fourth Fermat-quotient lifts for every odd prime:** [`fermat-quotient-third-fourth-lifts`](theorems/fermat-quotient-third-fourth-lifts/README.md) (locally verified: `1,546,798` pairs to $p\le5000$ with the transient $(3967,2152)$ and the unique prefix fourth lift $(17,10)$, all-step classes to $p\le1000$, `8,459` comparisons and `15` mutation kills; open `math0#156`).
- **Fixed characters on a finite abelian kernel and the two Walsh ranks** [`snf-separating-character-rank`](theorems/snf-separating-character-rank/README.md) (least width and image orders, `340,020` targets and `104,976` restricted translations checked, open `math0#158`).
- **Minimum support for Farkas duals in the 13 × 15 Zarankiewicz system** [`zarankiewicz-13x15-farkas-duals`](theorems/zarankiewicz-13x15-farkas-duals/README.md) (`6,019` translated duals, `440` strictly shorter, `2,829` nonzeros saved, minimum support proved for `4,396` pairs, open `math0#159`).
- **Wilkinson storage thresholds, logit margins and folds in tied updates** [`lowbit-wilkinson-caustic-cliffs`](theorems/lowbit-wilkinson-caustic-cliffs/README.md) (`91,780` checks including the INT4 shared-state criterion on `226` matrices, open `f0#96`).
- **Weighted simplex counts, bit allocation, paged admission and Smith recovery** [`simplex-snf-bit-kv-budget`](theorems/simplex-snf-bit-kv-budget/README.md) (`120` sparse menus, `3,000` matrices, `450` output and `375` carry tests, open `f0#97`).
- **Tropical label stability, ternary probes, reflected compounds and reset words** [`tropical-ternary-cerny-ml-bounds`](theorems/tropical-ternary-cerny-ml-bounds/README.md) (`2,255` polygon, `4,464` ternary, `920` compound, `28,044` sign and `335` reset checks, open `f0#98`).
- **When replay risk, stored pivots and protected edits compete** [`exact-operator-ml-braids`](theorems/exact-operator-ml-braids/README.md) (`81,250` checks, including `2,500` menu comparisons and `11,700` mixed triples, open `f0#99`).
- **Schur continuation and spectral damping for coupled edits** [`schur-spectral-consolidation`](theorems/schur-spectral-consolidation/README.md) (`3,435` rational checks and a separate `2,280`-row synthetic replay, open `transverse-interp#26`).
- **Pointwise subspace shielding and the sign of a policy update** [`subspace-shielding-safe-advantage`](theorems/subspace-shielding-safe-advantage/README.md) (`271,315` reward entries and `160` independently replayed synthetic runs, open `transverse-interp#27`).
- **Cancellation and resonance when a rounded weight is reused** [`looped-quant-resonance`](theorems/looped-quant-resonance/README.md) (`2,344` checks and four-mode replay of the certificate and synthetic panel, open `transverse-interp#28`).
- **How many KV pages keep the last decode on time?** [`pd-disagg-tropical-kv`](theorems/pd-disagg-tropical-kv/README.md) (exact progress, deadline and no-wait capacities, `14,400` continuous split optima and `100,800` schedules replayed, open `f0#100`).
- **Loop dropout, eigenbasis mismatch and integer water filling** [`neurips26-exact-operator-audits`](theorems/neurips26-exact-operator-audits/README.md) (sharp second-moment threshold, INT2 and FP4 determinant tests, `1,920` weighted allocations, open `f0#101`).
- **Al-Kāshī's sine of one degree and the last sexagesimal place** [`kashi-radix-contraction`](theorems/kashi-radix-contraction/README.md) (cubic folds, guard digits, carry width, interpolation and the Ṭūsī couple, `13` tests, open `bayt-al-hikma#37`).
- **When should a key take a bit from a value?** [`asym-kv-quant-pd-operator`](theorems/asym-kv-quant-pd-operator/README.md) (six-bit risk reversals and whole-page admission, open `f0#102`, `siliquant#196`, `siliquant#197`, `siliquant#198`).
- **Does adding weight edits commute with rounding?** [`weight-edit-quant-commutator`](theorems/weight-edit-quant-commutator/README.md) (INT4 addition, protected edits and repeated powers, open `f0#103`, `transverse-interp#29`, `transverse-interp#30`).
- **How far can a router move before the output jumps?** [`moe-router-quant-caustics`](theorems/moe-router-quant-caustics/README.md) (expert ties, capacity and the three-byte loss table, open `f0#104`, `siliquant#199`).
- **When rounding changes the fixed point of a training step** [`quant-training-newton-schulz`](theorems/quant-training-newton-schulz/README.md) (two stationary laws and a quintic escape threshold, open `f0#105`).
- **Packet loss, mean-square stability and Jordan transients** [`ncs-packet-drop-jordan-cliffs`](theorems/ncs-packet-drop-jordan-cliffs/README.md) (gain selection and a coupled threshold of `11/16`, open `works#45`).
- **How rounding a lossless two-port can create gain** [`photonic-passivity-ep-dac`](theorems/photonic-passivity-ep-dac/README.md) (stored power, clipping and exceptional points, open `works#46`).
- **Al-Ṭūsī’s cubic, Ibn al-Haytham’s mirror and al-Bīrūnī’s horizon** [`tusi-haytham-biruni-caustics`](theorems/tusi-haytham-biruni-caustics/README.md) (cubic folds, three Sturm chains and a 34-arcminute enclosure, open `bayt-al-hikma#38`).

## Lean theorem entries in the ledger

The ledger indexes `100` entries. Nineteen of them carry the `6,043` kernel-checked Lean `4.36.0` declarations counted here; the other `81` entries have no declarations in this total. Every counted declaration is checked with **no Mathlib and no external Lake packages**, depends on at most `[propext, Quot.sound]`, and has zero `sorryAx` and zero `Classical.choice`:

- **212** - [`boltzmann-lumpability-metashield`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/formal-claims-audit`
- **444** - [`continuum-core-constructive-limits`](02-continuum-foundations-and-constructive-limits/README.md) in `Foundation-0/continuum` (pending merge)
- **255** - [`coxeter-pi-dichotomy-nonade`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum` (pending merge)
- **315** - [`gl-gauge-theory`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/continuum` (pending merge)
- **542** - [`isp-pure-init`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md) in `Foundation-0/continuum` (pending merge)
- **266** - [`kahler-schur-ptkrein`](04-kahler-geometry-bregman-and-pt-krein/README.md) in `Foundation-0/continuum`
- **449** - [`lattice-isotropy-v120-four-design`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum` (pending merge)
- **435** - [`nimbus-sheaf-lean`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md) in `Foundation-0/continuum` (pending merge)
- **203** - [`pi-packing-covering-dichotomy`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum`
- **400** - [`polymer-lean`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/continuum` (pending merge)
- **506** - [`pure-init-physics-pack`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/continuum` (pending merge)
- **190** - [`schur-lattice-creal-upgrade`](03-steklov-schur-and-spectral-galois-descent/README.md) in `Foundation-0/continuum` (pending merge)
- **230** - [`schur-steklov-galois`](03-steklov-schur-and-spectral-galois-descent/README.md) in `Foundation-0/continuum`
- **31** - [`series-parallel-resistance-lean`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md) in `Foundation-0/math0` (pending merge)
- **152** - [`sm86-workqueue-verifier`](08-inference-kernels-and-silicon-architectures/README.md) in `Foundation-0/continuum` (pending merge)
- **292** - [`strassen-spectrum-dsi`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/math0`
- **191** - [`transverse-dag-smooth-theory`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/continuum` (pending merge)
- **702** - [`trig-creal-niven-engine`](02-continuum-foundations-and-constructive-limits/README.md) in `Foundation-0/continuum` (pending merge)
- **228** - [`wall-breaker-adelic-dtn`](02-continuum-foundations-and-constructive-limits/README.md) in `Foundation-0/continuum` (pending merge)

### Publication state of the theorem packages

Five theorem packages (`1,203` declarations) are **squash-merged to `main`** in their originating repositories, each anchored at its merged `main` commit. Fourteen additional theorem entries (`4,840` net distinct declarations; `trig-creal-niven-engine` incorporates and supersedes the earlier 416-declaration Pisot-period baseline with zero double-counting, and `lattice-isotropy-v120-four-design` + `schur-lattice-creal-upgrade` exclude their read-only `deps/` upstream mirrors) are anchored at their audited **open pull-request heads** (`pull-request-head-pending-merge`) with Layer 2 annotated tags and Layer 3 anchor comments in place. Overall, 81 of 100 entries are published on `main` and 19 are pinned at open pull-request heads. The eight entries registered on 2 December 2026 complete that count: three are on `main` and five are pinned at open pull-request heads.

| Package | Pull request | Anchored commit | State |
| --- | --- | --- | --- |
| `boltzmann-lumpability-metashield` | [Foundation-0/formal-claims-audit#21](https://github.com/Foundation-0/formal-claims-audit/pull/21) | [`6b1347dd72201e31c724f8684cba6c341bae793b`](https://github.com/Foundation-0/formal-claims-audit/commit/6b1347dd72201e31c724f8684cba6c341bae793b) | on `main` |
| `kahler-schur-ptkrein` | [Foundation-0/continuum#31](https://github.com/Foundation-0/continuum/pull/31) | [`43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd`](https://github.com/Foundation-0/continuum/commit/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd) | on `main` |
| `pi-packing-covering-dichotomy` | [Foundation-0/continuum#32](https://github.com/Foundation-0/continuum/pull/32) | [`d02c95b9885e0f3af26aae043f353433c181da2f`](https://github.com/Foundation-0/continuum/commit/d02c95b9885e0f3af26aae043f353433c181da2f) | on `main` |
| `schur-steklov-galois` | [Foundation-0/continuum#30](https://github.com/Foundation-0/continuum/pull/30) | [`d12fcf82f43f3469941b46ed742c32fb6355cc4a`](https://github.com/Foundation-0/continuum/commit/d12fcf82f43f3469941b46ed742c32fb6355cc4a) | on `main` |
| `strassen-spectrum-dsi` | [Foundation-0/math0#74](https://github.com/Foundation-0/math0/pull/74) | [`df559baf3167ea8a11d01676673445474a88f3d9`](https://github.com/Foundation-0/math0/commit/df559baf3167ea8a11d01676673445474a88f3d9) | on `main` |
| `continuum-core-constructive-limits` | [Foundation-0/continuum#34](https://github.com/Foundation-0/continuum/pull/34) | [`82c1ffa8065502ece915cbf0e17d1928134d576f`](https://github.com/Foundation-0/continuum/commit/82c1ffa8065502ece915cbf0e17d1928134d576f) | pending (`pull/34/head`) |
| `coxeter-pi-dichotomy-nonade` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |
| `gl-gauge-theory` | [Foundation-0/continuum#36](https://github.com/Foundation-0/continuum/pull/36) | [`e3486ec1455e4f202a0cbda199dd8d47241e261a`](https://github.com/Foundation-0/continuum/commit/e3486ec1455e4f202a0cbda199dd8d47241e261a) | pending (`pull/36/head`) |
| `isp-pure-init` | [Foundation-0/continuum#40](https://github.com/Foundation-0/continuum/pull/40) | [`774595ab27b5b74457477d387fa7394bbfe6c49f`](https://github.com/Foundation-0/continuum/commit/774595ab27b5b74457477d387fa7394bbfe6c49f) | pending (`pull/40/head`) |
| `lattice-isotropy-v120-four-design` | [Foundation-0/continuum#35](https://github.com/Foundation-0/continuum/pull/35) | [`ec784af154808d1e60025fa59396956e346e78ea`](https://github.com/Foundation-0/continuum/commit/ec784af154808d1e60025fa59396956e346e78ea) | pending (`pull/35/head`) |
| `nimbus-sheaf-lean` | [Foundation-0/continuum#39](https://github.com/Foundation-0/continuum/pull/39) | [`63d879bc9f5f831979c5395be2a6a6c1e9ffd991`](https://github.com/Foundation-0/continuum/commit/63d879bc9f5f831979c5395be2a6a6c1e9ffd991) | pending (`pull/39/head`) |
| `polymer-lean` | [Foundation-0/continuum#38](https://github.com/Foundation-0/continuum/pull/38) | [`963f68850683ffd0dfed56f55f84a14731adff23`](https://github.com/Foundation-0/continuum/commit/963f68850683ffd0dfed56f55f84a14731adff23) | pending (`pull/38/head`) |
| `pure-init-physics-pack` | [Foundation-0/continuum#37](https://github.com/Foundation-0/continuum/pull/37) | [`264d4a1741011b8d0b3445c229282136bd86ac73`](https://github.com/Foundation-0/continuum/commit/264d4a1741011b8d0b3445c229282136bd86ac73) | pending (`pull/37/head`) |
| `schur-lattice-creal-upgrade` | [Foundation-0/continuum#35](https://github.com/Foundation-0/continuum/pull/35) | [`ec784af154808d1e60025fa59396956e346e78ea`](https://github.com/Foundation-0/continuum/commit/ec784af154808d1e60025fa59396956e346e78ea) | pending (`pull/35/head`) |
| `series-parallel-resistance-lean` | [Foundation-0/math0#76](https://github.com/Foundation-0/math0/pull/76) | [`4b6a0cca23e8a88b92fae69f5203f6d035671904`](https://github.com/Foundation-0/math0/commit/4b6a0cca23e8a88b92fae69f5203f6d035671904) | pending (`pull/76/head`) |
| `sm86-workqueue-verifier` | [Foundation-0/continuum#36](https://github.com/Foundation-0/continuum/pull/36) | [`e3486ec1455e4f202a0cbda199dd8d47241e261a`](https://github.com/Foundation-0/continuum/commit/e3486ec1455e4f202a0cbda199dd8d47241e261a) | pending (`pull/36/head`) |
| `transverse-dag-smooth-theory` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |
| `trig-creal-niven-engine` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |
| `wall-breaker-adelic-dtn` | [Foundation-0/continuum#33](https://github.com/Foundation-0/continuum/pull/33) | [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c) | pending (`pull/33/head`) |

Each merged package landed by squash, so its annotated `preserve/ground0/<slug>` tag pins the merged `main` commit recorded above; the fourteen pending theorem entries are pinned at their audited pull-request heads and carry annotated `preserve/ground0/<slug>` tags and `PRESERVATION ANCHOR` commit comments so their permalinks remain permanently recoverable.

### Entries registered on 2 December 2026; external preservation anchors still pending

8 entries were added on 2 December 2026 from a reading of every public Foundation-0 repository. Their Ground Zero registration is merged, and their Layer 1 and Layer 4 records are complete: full commit SHA, UTC timestamps, key-file permalinks, manifest and checksums. Their Layer 2 and Layer 3 anchors remain pending: the annotated tag `preserve/ground0/<slug>`, the `preservation-critical` label on four repositories new to this ledger, and the `PRESERVATION ANCHOR` commit comment. Those are writes to the originating repositories, separate from this ledger's registration, that have not yet been created. Until they are, the tag links for these entries do not resolve.

Each of these entries is tier `N1`, the floor tier, set at registration from the repository's own status line. No prior-art audit was made for them, and none has been reviewed by a person; every entry says so in its own words. 5 are the heads of open pull requests and are marked pending in every index.

| Slug | Origin repository | State |
| --- | --- | --- |
| `plate-eclipses-asassn21co` | [`Foundation-0/plate-eclipses`](https://github.com/Foundation-0/plate-eclipses) | `main` |
| `rism-anon-incipit-match-pilot` | [`Foundation-0/rism-anon`](https://github.com/Foundation-0/rism-anon) | `main` |
| `plate-novae-known-eruption-pilot` | [`Foundation-0/plate-novae`](https://github.com/Foundation-0/plate-novae) | `main` |
| `gfq-delsarte-table-scan` | [`Foundation-0/gfq-codes`](https://github.com/Foundation-0/gfq-codes) | pending: [Foundation-0/gfq-codes#19](https://github.com/Foundation-0/gfq-codes/pull/19) |
| `relative-equilibria-equal-mass-existence` | [`Foundation-0/relative-equilibria`](https://github.com/Foundation-0/relative-equilibria) | pending: [Foundation-0/relative-equilibria#16](https://github.com/Foundation-0/relative-equilibria/pull/16) |
| `finite-state-oeis-recurrence-sweep` | [`Foundation-0/finite-state-proofs`](https://github.com/Foundation-0/finite-state-proofs) | pending: [Foundation-0/finite-state-proofs#5](https://github.com/Foundation-0/finite-state-proofs/pull/5) |
| `point-charges-four-charges-eleven` | [`Foundation-0/point-charges`](https://github.com/Foundation-0/point-charges) | pending: [Foundation-0/point-charges#22](https://github.com/Foundation-0/point-charges/pull/22) |
| `incentre-dn-e8-folds` | [`Foundation-0/incentre-lattices`](https://github.com/Foundation-0/incentre-lattices) | pending: [Foundation-0/incentre-lattices#106](https://github.com/Foundation-0/incentre-lattices/pull/106) |

## Topic directory

| Topic | Scope | Entries | Theorems |
| --- | --- | ---: | ---: |
| [`01-pi-base-polytopes-and-lattices`](01-pi-base-polytopes-and-lattices/README.md)<br>**Pi-Base Polytopes and Lattices** | Exact packing, rigidity and access-geometry results for polytopes, contact frameworks and lattice constructions, each pinned to a replayable certificate. | 10 | 907 |
| [`02-continuum-foundations-and-constructive-limits`](02-continuum-foundations-and-constructive-limits/README.md)<br>**Continuum Foundations and Constructive Limits** | Foundational continuum results and their constructive limits: invariant tables, shadow dualities, curvature-triad crossovers and exact positive-definiteness certificates. | 8 | 1,374 |
| [`03-steklov-schur-and-spectral-galois-descent`](03-steklov-schur-and-spectral-galois-descent/README.md)<br>**Steklov-Schur and Spectral Galois Descent** | Steklov and Schur-complement analysis, spectral inertia envelopes, and the algebraic Galois-descent classification of odd-harmonic coupling rings. | 8 | 420 |
| [`04-kahler-geometry-bregman-and-pt-krein`](04-kahler-geometry-bregman-and-pt-krein/README.md)<br>**Kahler Geometry, Bregman and PT-Krein** | Kahler and Bregman geometry, exact Hermitian positivity certificates, and PT-symmetric Krein-space phase structure. | 2 | 266 |
| [`05-strassen-tensors-open-systems-and-lumpability`](05-strassen-tensors-open-systems-and-lumpability/README.md)<br>**Strassen Tensors, Open Systems and Lumpability** | Tensor and asymptotic-spectrum certificates, open-system and lumpability obstructions, recurrent loop dynamics, and exact weight-space invariants. | 9 | 1,916 |
| [`06-combinatorics-quotient-lp-and-formal-mathematics`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md)<br>**Combinatorics, Quotient LP and Formal Mathematics** | Certified combinatorial bounds, quotient and Delsarte linear programs, code bounds, and kernel-checked formal mathematics corpora. | 19 | 1,008 |
| [`07-hyperspheric-geometry-and-quantization`](07-hyperspheric-geometry-and-quantization/README.md)<br>**Hyperspheric Geometry and Quantization** | Spherical and hyperspherical equilibrium geometry, charge certification, lattice quantization and rotation parameterizations. | 6 | - |
| [`08-inference-kernels-and-silicon-architectures`](08-inference-kernels-and-silicon-architectures/README.md)<br>**Inference Kernels and Silicon Architectures** | Measured inference kernels, quantized model releases, verified compilers and the silicon and telemetry constraints that bound them. | 12 | 152 |
| [`09-verification-epistemology-and-audit-methods`](09-verification-epistemology-and-audit-methods/README.md)<br>**Verification Epistemology and Audit Methods** | The verification method itself: claim ledgers, adversarial audit protocols, certificate compilers and honest novelty accounting. | 11 | - |
| [`10-historical-mathematics-and-heritage-bridges`](10-historical-mathematics-and-heritage-bridges/README.md)<br>**Historical Mathematics and Heritage Bridges** | Exact structural reconstructions of historical mathematics and classical heritage operator traditions, treated as mathematics rather than as attribution claims. | 2 | - |
| [`11-bio-digital-swarms-and-collaborative-fabrics`](11-bio-digital-swarms-and-collaborative-fabrics/README.md)<br>**Bio-Digital Swarms and Collaborative Fabrics** | Biological and bio-hybrid measurement, identifiability proofs, structural engineering certificates, and the agent and collaboration substrates that carry the work. | 13 | - |

## The 4-layer Commit Preservation Protocol

The protocol has four independent layers. Layers 1 and 4 cover every entry; Layers 2 and 3 are complete for `92` entries and pending for the eight registered on 2 December 2026. Losing any one completed layer still leaves the result recoverable from the other three.

**Layer 1 - The immutable originating commit.** Each entry records the full 40-character SHA of the commit that first published the result, together with its author and committer timestamps in ISO-8601 UTC. All permalinks resolve against that SHA, never against a moving branch name.

**Layer 2 - The annotated preservation tag.** For each entry whose anchor is complete, a Git tag object `preserve/ground0/<slug>` is created through the GitHub Git Data API and pointed at that exact commit. Being annotated, it carries its own message, tagger and date, and it keeps the commit reachable even if every branch that contained it is deleted or rewritten. The eight entries registered on 2 December 2026 are still awaiting theirs.

**Layer 3 - Repository-level signalling.** Repositories with completed anchors carry the `preservation-critical` label (`#B60205`), and anchored commits carry a `PRESERVATION ANCHOR` comment naming this ledger and the tags that depend on it. A maintainer rewriting history sees the warning at the point of action. The four repositories new to the ledger on 2 December 2026 still need the label, and those eight entries still need their commit comments.

**Layer 4 - This ledger, content-addressed.** `PROVENANCE_MANIFEST.json` and the per-topic `PROVENANCE.json` files hold the machine-readable record; `SHA256SUMS` fixes the bytes of every tracked file; and `scripts/verify_ground0.py` re-checks the whole structure deterministically in CI. Any drift - a changed timestamp, a truncated SHA, a broken parity - fails the build.

See [`PRESERVATION_POLICY.md`](PRESERVATION_POLICY.md) for the full policy and the reasons originating commits must never be squashed, rewritten or pruned.

## Reading the record

- [`INDEX.md`](INDEX.md) - master chronological and topical index.
- [`PROVENANCE_MANIFEST.json`](PROVENANCE_MANIFEST.json) - canonical sorted union of all 100 entries.
- `<topic>/PROVENANCE.json` - per-topic machine-readable metadata.
- `<topic>/README.md` - per-result narrative, verification detail and key-file permalinks.

### Oracle badges

| Badge | Meaning |
| --- | --- |
| `C11` | compiled and executed C11 reference implementation (4 entries) |
| `CUDA` | measured on GPU hardware (5 entries) |
| `Lean4` | machine-checked by the Lean kernel (41 entries) |
| `empirical` | measured against real-world data or instrumentation (12 entries) |
| `exact-Q` | exact rational / integer certificate, no floating point (29 entries) |
| `methodology` | documented, replayable process rather than a numeric oracle (9 entries) |

### Novelty tiers

Tiers follow the public [Aletheia laws and gates](https://github.com/Foundation-0/aletheia/blob/main/spec/LAWS_AND_GATES.md), Law 4 (honest novelty and mechanism-first prior art):

- `N1` - a concrete local advance, repair, counterexample, or rigorous empirical falsification.
- `N2` - a genuine new theorem, sharp new invariant, exact obstruction theorem, or non-trivial cross-domain operator transfer that survives a full-text, mechanism-first prior-art audit.

Every entry carries an explicit scope paragraph. Where a result is a constructive formalization of credited prior art, the entry says so and claims no more.

## Licensing

The Ground Zero ledger itself - its index text, metadata and verification tooling - is licensed under **Apache-2.0** ([`LICENSE`](LICENSE)).

**This does not relicense the originating work.** Each entry records the SPDX license GitHub reports for its originating repository, and the rights in every theorem, proof, certificate and artifact remain with their original authors under those terms. Two values need explanation:

- `UNDECLARED` - GitHub reports no license for the originating repository. No reuse permission is implied; consult the repository and its authors.
- `NOASSERTION` - GitHub detected a license file it could not map to a single SPDX identifier. Read the file at the pinned commit.

The nineteen indexed theorem entries ship their own `LICENSE` inside their package directories, and the first four also ship an `ATTRIBUTION.md`; those files, pinned at the originating commit, govern the packages.

## Verification

```bash
python3 -I -B scripts/verify_ground0.py
python3 -I -B scripts/verify_lean_packages.py
sha256sum -c SHA256SUMS
```

The ledger verifier is stdlib-only, contains no bare `assert`, and emits byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error`. It checks topic structure, ISO-8601 UTC timestamps, 40-character hex SHAs, tag and permalink consistency, manifest/topic parity, checksum parity, and that every referenced GitHub repository appears in the vetted public allowlist. The package verifier audits all `37` hosted libraries and their `8,063` public theorems; its optional `--build` pass runs isolated `lake build`, `VerifyAxioms`, and `leanchecker --fresh`. These checks run in CI on every push and pull request.
