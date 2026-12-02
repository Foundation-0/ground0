# Pi-Base Polytopes and Lattices

> Topic `01-pi-base-polytopes-and-lattices` of [Ground Zero](https://github.com/Foundation-0/ground0). 8 verified public entries.

Exact packing, rigidity and access-geometry results for polytopes, contact frameworks and lattice constructions, each pinned to a replayable certificate.

Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.

**Pure-Init Lean 4.36.0 theorems in this topic: 458.**

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [Calcium hexaboride boron-framework packing attainment](#incentre-cab6-packing) | `2026-10-12T14:54:28Z` | `N1` | `exact-Q` |
| 2 | [Incentre fold construction lands on uniform honeycombs and FCC close packing](#incentre-fold-honeycombs) | `2026-10-12T14:54:28Z` | `N1` | `exact-Q` |
| 3 | [Closed-form rigidity of the n-dimensional incentre contact framework](#incentre-rigidity-nd) | `2026-10-12T14:54:28Z` | `N2` | `exact-Q` |
| 4 | [All 880 complex realizations of the L880 framework made real](#rigid-realizations-l880-all-real) | `2026-11-11T14:24:27Z` | `N2` | `exact-Q` |
| 5 | [Occupied fraction versus unbounded access in sphere-octahedral frameworks](#vitruvian3d-access-geometry) | `2026-11-12T23:11:09Z` | `N1` | `exact-Q` |
| 6 | [Continuum CFRP truss homogenization and specific-rigidity limits](#fibral-rigidity-cfrp) | `2026-11-15T03:53:23Z` | `N1` | `exact-Q` |
| 7 | [Packing-versus-covering pi-rationality dichotomy (203 pure-Init Lean 4.36.0 theorems)](#pi-packing-covering-dichotomy) | `2026-12-01T10:02:47Z` | `N1` | `Lean4` |
| 8 | [Unconditional constructive-real upgrade of pi-packing-covering-dichotomy and complete non-ADE finite Coxeter classification (255 pure-Init Lean 4.36.0 declarations)](#coxeter-pi-dichotomy-nonade) (pending merge) | `2026-12-02T16:09:06Z` | `N1` | `Lean4` |

---

## Calcium hexaboride boron-framework packing attainment

- **Slug:** `incentre-cab6-packing`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-12T14:54:28Z`
- **Author date (UTC):** `2026-10-12T14:54:28Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-12T14:54:41Z`
- **Originating commit:** [`e84a128d7f5e68ba9936e97875ef0f4ab618c376`](https://github.com/Foundation-0/incentre-lattices/commit/e84a128d7f5e68ba9936e97875ef0f4ab618c376)
- **Preservation tag:** [`preserve/ground0/incentre-cab6-packing`](https://github.com/Foundation-0/incentre-lattices/releases/tag/preserve/ground0/incentre-cab6-packing)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/incentre-lattices`](https://github.com/Foundation-0/incentre-lattices) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `NOASSERTION`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Certifies attainment of the radius-ratio packing limit for the CaB6 boron framework within the incentre lattice construction. Verified by an exact certificate, PROOF.md and a standalone replay verifier.

**Verification.** Certifies attainment of the radius-ratio packing limit for the CaB6 boron framework within the incentre lattice construction. Verified by an exact certificate, PROOF.md and a standalone replay verifier.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`results/cab6-packing/PROOF.md`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/cab6-packing/PROOF.md)
- [`results/cab6-packing/cab6_packing.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/cab6-packing/cab6_packing.py)
- [`results/cab6-packing/certificate.json`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/cab6-packing/certificate.json)
- [`results/cab6-packing/verify.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/cab6-packing/verify.py)

---

## Incentre fold construction lands on uniform honeycombs and FCC close packing

- **Slug:** `incentre-fold-honeycombs`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-12T14:54:28Z`
- **Author date (UTC):** `2026-10-12T14:54:28Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-12T14:54:41Z`
- **Originating commit:** [`e84a128d7f5e68ba9936e97875ef0f4ab618c376`](https://github.com/Foundation-0/incentre-lattices/commit/e84a128d7f5e68ba9936e97875ef0f4ab618c376)
- **Preservation tag:** [`preserve/ground0/incentre-fold-honeycombs`](https://github.com/Foundation-0/incentre-lattices/releases/tag/preserve/ground0/incentre-fold-honeycombs)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/incentre-lattices`](https://github.com/Foundation-0/incentre-lattices) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `NOASSERTION`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Shows the single incentre fold rule carried into 2D, 3D and continuous FCC paths lands on uniform honeycombs and close packings. Verified by per-result certificates, hand proofs and independent path checkers.

**Verification.** Shows the single incentre fold rule carried into 2D, 3D and continuous FCC paths lands on uniform honeycombs and close packings. Verified by per-result certificates, hand proofs and independent path checkers.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`results/fold-2d/PROOF.md`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-2d/PROOF.md)
- [`results/fold-2d/certificate.json`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-2d/certificate.json)
- [`results/fold-2d/fold2d.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-2d/fold2d.py)
- [`results/fold-2d/verify.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-2d/verify.py)
- [`results/fold-3d-cubic/PROOF.md`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-3d-cubic/PROOF.md)
- [`results/fold-3d-cubic/certificate.json`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-3d-cubic/certificate.json)
- [`results/fold-3d-cubic/fold3d.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-3d-cubic/fold3d.py)
- [`results/fold-3d-cubic/verify.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/fold-3d-cubic/verify.py)

---

## Closed-form rigidity of the n-dimensional incentre contact framework

- **Slug:** `incentre-rigidity-nd`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-12T14:54:28Z`
- **Author date (UTC):** `2026-10-12T14:54:28Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-12T14:54:41Z`
- **Originating commit:** [`e84a128d7f5e68ba9936e97875ef0f4ab618c376`](https://github.com/Foundation-0/incentre-lattices/commit/e84a128d7f5e68ba9936e97875ef0f4ab618c376)
- **Preservation tag:** [`preserve/ground0/incentre-rigidity-nd`](https://github.com/Foundation-0/incentre-lattices/releases/tag/preserve/ground0/incentre-rigidity-nd)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/incentre-lattices`](https://github.com/Foundation-0/incentre-lattices) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `NOASSERTION`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Proves a closed-form rigidity and elasticity law for the n-dimensional incentre contact framework for every n>=3, with finite checks for n=2..8. Verified by a replayable certificate and independent checker via make verify-rigidity.

**Verification.** Proves a closed-form rigidity and elasticity law for the n-dimensional incentre contact framework for every n>=3, with finite checks for n=2..8. Verified by a replayable certificate and independent checker via make verify-rigidity.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`results/rigidity-nd/PROOF.md`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/rigidity-nd/PROOF.md)
- [`results/rigidity-nd/certificate.json`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/rigidity-nd/certificate.json)
- [`results/rigidity-nd/proof_steps.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/rigidity-nd/proof_steps.py)
- [`results/rigidity-nd/rigidity_nd.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/rigidity-nd/rigidity_nd.py)
- [`results/rigidity-nd/verify.py`](https://github.com/Foundation-0/incentre-lattices/blob/e84a128d7f5e68ba9936e97875ef0f4ab618c376/results/rigidity-nd/verify.py)

---

## All 880 complex realizations of the L880 framework made real

- **Slug:** `rigid-realizations-l880-all-real`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-11T14:24:27Z`
- **Author date (UTC):** `2026-11-11T14:24:27Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-11T14:24:27Z`
- **Originating commit:** [`4940596e3b3e11ac2a7dce0eb3a3d85f9f3958c3`](https://github.com/Foundation-0/rigid-realizations/commit/4940596e3b3e11ac2a7dce0eb3a3d85f9f3958c3)
- **Preservation tag:** [`preserve/ground0/rigid-realizations-l880-all-real`](https://github.com/Foundation-0/rigid-realizations/releases/tag/preserve/ground0/rigid-realizations-l880-all-real)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/rigid-realizations`](https://github.com/Foundation-0/rigid-realizations) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Chooses bar lengths so all 880 complex realizations of the 10-vertex L880 minimally rigid framework are real, improving the prior Maple-certified lower bound of 860, with all-real results for L2288 and L12-3904. Verified by exact rational certificates replayed by independent checkers.

**Verification.** Chooses bar lengths so all 880 complex realizations of the 10-vertex L880 minimally rigid framework are real, improving the prior Maple-certified lower bound of 860, with all-real results for L2288 and L12-3904. Verified by exact rational certificates replayed by independent checkers.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`rigid_realizations_l880_pr_bundle/results/g160-bartzos-132/g160_bartzos132_certificate.json`](https://github.com/Foundation-0/rigid-realizations/blob/4940596e3b3e11ac2a7dce0eb3a3d85f9f3958c3/rigid_realizations_l880_pr_bundle/results/g160-bartzos-132/g160_bartzos132_certificate.json)
- [`rigid_realizations_l880_pr_bundle/results/l880-all-880-real/PROOF.md`](https://github.com/Foundation-0/rigid-realizations/blob/4940596e3b3e11ac2a7dce0eb3a3d85f9f3958c3/rigid_realizations_l880_pr_bundle/results/l880-all-880-real/PROOF.md)
- [`rigid_realizations_l880_pr_bundle/results/l880-all-880-real/l880_certificate.json`](https://github.com/Foundation-0/rigid-realizations/blob/4940596e3b3e11ac2a7dce0eb3a3d85f9f3958c3/rigid_realizations_l880_pr_bundle/results/l880-all-880-real/l880_certificate.json)
- [`rigid_realizations_l880_pr_bundle/results/l880-bartzos-868/l880_bartzos868_certificate.json`](https://github.com/Foundation-0/rigid-realizations/blob/4940596e3b3e11ac2a7dce0eb3a3d85f9f3958c3/rigid_realizations_l880_pr_bundle/results/l880-bartzos-868/l880_bartzos868_certificate.json)

---

## Occupied fraction versus unbounded access in sphere-octahedral frameworks

- **Slug:** `vitruvian3d-access-geometry`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-12T23:11:09Z`
- **Author date (UTC):** `2026-11-12T23:11:09Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-12T23:11:09Z`
- **Originating commit:** [`0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076`](https://github.com/Foundation-0/vitruvian3d/commit/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076)
- **Preservation tag:** [`preserve/ground0/vitruvian3d-access-geometry`](https://github.com/Foundation-0/vitruvian3d/releases/tag/preserve/ground0/vitruvian3d-access-geometry)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/vitruvian3d`](https://github.com/Foundation-0/vitruvian3d) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Establishes geometric results on equal occupied fraction coexisting with different unbounded-access directions and reduced expansion cost under separate layer switching. Verified by written proofs and replayable boundary certificates; human mathematical review still pending.

**Verification.** Establishes geometric results on equal occupied fraction coexisting with different unbounded-access directions and reduced expansion cost under separate layer switching. Verified by written proofs and replayable boundary certificates; human mathematical review still pending.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`research/abstract-directions.md`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/abstract-directions.md)
- [`research/centre_dynamics.json`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/centre_dynamics.json)
- [`research/centre_dynamics.py`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/centre_dynamics.py)
- [`research/centre_dynamics_report.md`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/centre_dynamics_report.md)
- [`research/centre_extraction.json`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/centre_extraction.json)
- [`research/centre_extraction.py`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/centre_extraction.py)
- [`research/chirality_probe.json`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/chirality_probe.json)
- [`research/chirality_probe.py`](https://github.com/Foundation-0/vitruvian3d/blob/0c6f0e7fc0d696cd10bd5d0648a53cbd1c2f3076/research/chirality_probe.py)

---

## Continuum CFRP truss homogenization and specific-rigidity limits

- **Slug:** `fibral-rigidity-cfrp`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-15T03:53:23Z`
- **Author date (UTC):** `2026-11-15T03:53:23Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-15T03:53:23Z`
- **Originating commit:** [`4a6f5bfe9a53888ee94147917f52b337ef0bc40b`](https://github.com/aska-physical/fibral-rigidity/commit/4a6f5bfe9a53888ee94147917f52b337ef0bc40b)
- **Preservation tag:** [`preserve/ground0/fibral-rigidity-cfrp`](https://github.com/aska-physical/fibral-rigidity/releases/tag/preserve/ground0/fibral-rigidity-cfrp)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`aska-physical/fibral-rigidity`](https://github.com/aska-physical/fibral-rigidity) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Extends the incentre unit-spring rigidity theory to physical axial CFRP struts with area-graded tow allocations and specific-rigidity limits on the bridged cross-polytope. Verified by PROOF.md and primary-datasheet tensile/modulus benchmarks.

**Verification.** Extends the incentre unit-spring rigidity theory to physical axial CFRP struts with area-graded tow allocations and specific-rigidity limits on the bridged cross-polytope. Verified by PROOF.md and primary-datasheet tensile/modulus benchmarks.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`PROOF.md`](https://github.com/aska-physical/fibral-rigidity/blob/4a6f5bfe9a53888ee94147917f52b337ef0bc40b/PROOF.md)

---

## Packing-versus-covering pi-rationality dichotomy (203 pure-Init Lean 4.36.0 theorems)

- **Slug:** `pi-packing-covering-dichotomy`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T10:02:47Z`
- **Author date (UTC):** `2026-12-01T10:02:47Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T10:02:47Z`
- **Originating commit:** [`d02c95b9885e0f3af26aae043f353433c181da2f`](https://github.com/Foundation-0/continuum/commit/d02c95b9885e0f3af26aae043f353433c181da2f)
- **Preservation tag:** [`preserve/ground0/pi-packing-covering-dichotomy`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/pi-packing-covering-dichotomy)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 203

**Discovery.** Pure-Init formalization of the packing-versus-covering pi-rationality dichotomy: complete degree-1 and degree-2 Niven-Chebyshev rational-iff theorems with Z[phi] and Z[phi,sqrt(2)] norm obstructions and ordered Z[sqrt(2)] Galois-escape proofs; algebraic dichotomies for regular N-gons, all-d regular families alpha_d/beta_d/gamma_d, Platonic solids and H_4 shells (V_120, V_600, V_720); the simply-laced root-shell covering dichotomy from the alcove formula t_cov^2 = min_k 2 m_k^2/(A^-1)_kk isolating exactly {A_2, A_3, D_4, A_7, D_8, E_8} as Class I; and a Leech degree-9 spherical-design certificate (E_{S^23}[f] = 5/4368 > 0) with a conditional Euclidean-vs-spherical decoupling theorem for Lambda_24(4), unified by an atlas theorem with a non-vacuity witness.

**Verification.** Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build with 0 errors and 0 warnings. VerifyAxioms.lean runs a live #print axioms audit across all 203 exported public theorems: every theorem depends on at most [propext, Quot.sound], with 0 sorryAx and 0 Classical.choice. A zero-float exact-arithmetic Python verifier (verify_pi_dichotomy.py) independently recomputes the geometric certificates, and a dedicated boundary/negative-control suite (test_pi_dichotomy_r5.py) replays under python3 -I -B, -I -O -B and -I -B -W error. Squash-merged to main as d02c95b9885e0f3af26aae043f353433c181da2f at 2026-12-01T10:02:47Z after an approving review; all CI checks green on the audited pull-request head, whose package tree is byte-identical to the merged commit.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them. Honest boundary: pure Init formalizes the exact algebraic Niven-Chebyshev, norm and Galois-conjugate obstruction theory, the all-n A_n/D_n alcove-formula classifications, the E_6/E_7/E_8 Cartan-inverse minima and the Leech degree-9 certificate; the geometric derivations (convex-hull facet enumeration, root/hole enumeration, Leech shell histograms) are replayed independently in exact arithmetic by the Python verifier, and the classical bridges (Niven's criterion, the Coxeter fundamental-domain theorem, Fazekas-Levenshtein linear programming) are credited prior art.

**Key files at the originating commit.**

- [`packages/pi-packing-covering-dichotomy/LICENSE`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/LICENSE)
- [`packages/pi-packing-covering-dichotomy/PiDichotomy.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/PiDichotomy.lean)
- [`packages/pi-packing-covering-dichotomy/PiDichotomy/ChebyshevObstruction.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/PiDichotomy/ChebyshevObstruction.lean)
- [`packages/pi-packing-covering-dichotomy/PiDichotomy/LeechDecoupling.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/PiDichotomy/LeechDecoupling.lean)
- [`packages/pi-packing-covering-dichotomy/PiDichotomy/Polytopes.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/PiDichotomy/Polytopes.lean)
- [`packages/pi-packing-covering-dichotomy/PiDichotomy/RootSystems.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/PiDichotomy/RootSystems.lean)
- [`packages/pi-packing-covering-dichotomy/PiDichotomy/UniversalTheorem.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/PiDichotomy/UniversalTheorem.lean)
- [`packages/pi-packing-covering-dichotomy/README.md`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/README.md)
- [`packages/pi-packing-covering-dichotomy/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/VerifyAxioms.lean)
- [`packages/pi-packing-covering-dichotomy/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/lake-manifest.json)
- [`packages/pi-packing-covering-dichotomy/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/lakefile.toml)
- [`packages/pi-packing-covering-dichotomy/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/lean-toolchain)
- [`packages/pi-packing-covering-dichotomy/test_pi_dichotomy_r5.py`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/test_pi_dichotomy_r5.py)
- [`packages/pi-packing-covering-dichotomy/verify_pi_dichotomy.py`](https://github.com/Foundation-0/continuum/blob/d02c95b9885e0f3af26aae043f353433c181da2f/packages/pi-packing-covering-dichotomy/verify_pi_dichotomy.py)

---


## Unconditional constructive-real upgrade of pi-packing-covering-dichotomy and complete non-ADE finite Coxeter classification (255 pure-Init Lean 4.36.0 declarations)

- **Slug:** `coxeter-pi-dichotomy-nonade`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-02T16:09:06Z`
- **Author date (UTC):** `2026-12-02T16:09:06Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-02T16:09:06Z`
- **Originating commit:** [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c)
- **Preservation tag:** [`preserve/ground0/coxeter-pi-dichotomy-nonade`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/coxeter-pi-dichotomy-nonade)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** pending merge ([`Foundation-0/continuum#33`](https://github.com/Foundation-0/continuum/pull/33), ref `pull/33/head`)
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 255

**Discovery.** Upgrades pi-packing-covering-dichotomy (Foundation-0/continuum @ d02c95b9885e0f3af26aae043f353433c181da2f) from algebraic Chebyshev predicates to unconditional constructive CReal angles via sibling TrigCReal (59 directly upgraded theorems plus 1 explicitly scoped Leech decoupling upgrade, transparently keeping 143 already-unconditional algebraic theorems separate), and adds 102 new theorems completing 100% of irreducible finite Coxeter root shells via branch-free constructive Weyl-chamber Voronoi optimality: I_2(m)/G_2 (Class I), B_n=C_n (Class I iff n in {2,4,8}), F_4=D_4 U D_4* (unconditional Class II), H_3 (unconditional Class II with exact ordering theta_edge < theta_tri < theta_pent correcting swapped hole identification), and H_4 (unconditional Class II).

**Verification.** Lean 4.36.0 pure Init (lake-manifest.json packages: [], referencing sibling local source trees ../trig-creal and ../pi-packing-covering-dichotomy via srcDir in lakefile.toml with zero external packages); lake build RC=0 with 0 errors and 0 warnings. VerifyAxioms.lean runs a live #print axioms audit across all 255 public declarations: 35 axiom-free, 15 [propext], and 205 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Upgrades pi-packing-covering-dichotomy (d02c95b9885e0f3af26aae043f353433c181da2f) without altering the original anchor. Pinned at open pull-request head Foundation-0/continuum#33 (0994c4c7fe93b0b28c472fd537c94f9ef9f7736c); pending merge.

**Law-4 novelty and scope.** Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical Coxeter groups, regular polytopes, spherical Voronoi/deep-hole geometry (Coxeter 1948; Humphreys 1990; Conway & Sloane 1999), Niven's theorem (1956), and the prior anchored algebraic package pi-packing-covering-dichotomy (d02c95b9885e0f3af26aae043f353433c181da2f) are credited prior art. Honest boundary: leech_conditional_spherical_pi_defect upgrades the Niven step unconditionally to CReal while preserving spherical 11-design and Voronoi facet-rationality hypotheses explicitly; no N2 claim is made.

**Key files at the originating commit.**

- [`packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy.lean)
- [`packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/NonADECoxeter.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/NonADECoxeter.lean)
- [`packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/NonADECoxeterGeo.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/NonADECoxeterGeo.lean)
- [`packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/NonADECoxeterVoronoi.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/NonADECoxeterVoronoi.lean)
- [`packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/PiDichotomyUpgrade.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/CoxeterPiDichotomy/PiDichotomyUpgrade.lean)
- [`packages/coxeter-pi-dichotomy-nonade/LICENSE`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/LICENSE)
- [`packages/coxeter-pi-dichotomy-nonade/README.md`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/README.md)
- [`packages/coxeter-pi-dichotomy-nonade/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/VerifyAxioms.lean)
- [`packages/coxeter-pi-dichotomy-nonade/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/lake-manifest.json)
- [`packages/coxeter-pi-dichotomy-nonade/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/lakefile.toml)
- [`packages/coxeter-pi-dichotomy-nonade/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/coxeter-pi-dichotomy-nonade/lean-toolchain)

---
Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
