# Kahler Geometry, Bregman and PT-Krein

> Topic `04-kahler-geometry-bregman-and-pt-krein` of [Ground Zero](https://github.com/Foundation-0/ground0). 2 verified public entries.

Kahler and Bregman geometry, exact Hermitian positivity certificates, and PT-symmetric Krein-space phase structure.

Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.

**Pure-Init Lean 4.36.0 theorems in this topic: 266.**

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [Geodesic shunting plasmid capability transfer](#weft-geodesic-shunting) | `2026-11-13T04:41:10Z` | `N1` | `empirical` |
| 2 | [Exact algebraic Kahler-Schur-Plucker and PT-symmetric Krein-space invariants (266 pure-Init Lean 4.36.0 theorems)](#kahler-schur-ptkrein) | `2026-12-01T09:11:17Z` | `N1` | `Lean4` |

---

## Geodesic shunting plasmid capability transfer

- **Slug:** `weft-geodesic-shunting`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-13T04:41:10Z`
- **Author date (UTC):** `2026-11-13T04:41:10Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-13T05:14:27Z`
- **Originating commit:** [`d431f3d7e3de6e2c100326ea476ad8c5dfb6484a`](https://github.com/Moissanite-Labs/weft/commit/d431f3d7e3de6e2c100326ea476ad8c5dfb6484a)
- **Preservation tag:** [`preserve/ground0/weft-geodesic-shunting`](https://github.com/Moissanite-Labs/weft/releases/tag/preserve/ground0/weft-geodesic-shunting)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `empirical` - measured against real-world data or instrumentation

**Discovery.** Records a geodesic-shunting plasmid experiment transferring capabilities along weight-space geodesics under checkable bounds. Verified by a preregistered experiment record with exact replayable certificates.

**Verification.** Records a geodesic-shunting plasmid experiment transferring capabilities along weight-space geodesics under checkable bounds. Verified by a preregistered experiment record with exact replayable certificates.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/RESULTS-E13.md`](https://github.com/Moissanite-Labs/weft/blob/d431f3d7e3de6e2c100326ea476ad8c5dfb6484a/docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/RESULTS-E13.md)
- [`docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/e13_certificates.json`](https://github.com/Moissanite-Labs/weft/blob/d431f3d7e3de6e2c100326ea476ad8c5dfb6484a/docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/e13_certificates.json)
- [`docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/e13_geodesic_plasmid.py`](https://github.com/Moissanite-Labs/weft/blob/d431f3d7e3de6e2c100326ea476ad8c5dfb6484a/docs/program/experiments/e13-geodesic-shunting-plasmid-2026-11-12/e13_geodesic_plasmid.py)

---

## Exact algebraic Kahler-Schur-Plucker and PT-symmetric Krein-space invariants (266 pure-Init Lean 4.36.0 theorems)

- **Slug:** `kahler-schur-ptkrein`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T09:11:17Z`
- **Author date (UTC):** `2026-12-01T09:11:17Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T09:11:17Z`
- **Originating commit:** [`43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd`](https://github.com/Foundation-0/continuum/commit/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd)
- **Preservation tag:** [`preserve/ground0/kahler-schur-ptkrein`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/kahler-schur-ptkrein)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 266

**Discovery.** Pure-Init formalization of exact Cholesky/LDL^T diagonal-dominance certificates over Z and over the Gaussian integers Z[i], Hermitian positive-definiteness and Kahler bound identities, a closed-form Berry associator with its range-inclusion hypothesis, and the 2x2 PT-symmetric phase diagram separating unbroken positive-definite, broken indefinite and exceptional-point regimes, including the explicit EP2 metric kernel vector (i, 1).

**Verification.** Lean 4.36.0 pure Init (no external packages); lake build PASS 14/14 jobs, 0 errors, 0 warnings. VerifyAxioms.lean PASS auditing 266/266 public theorems, every one within [propext, Quot.sound] (39 axiom-free); 0 sorryAx, 0 Classical.choice, 0 Lean.ofReduceBool. Independent exact-Q(i) cross-check pins the static theorem inventory, the #print axioms targets and the names reported by Lean as equal exact sets at 266. AST guard/boundary mutation suite: 157/157 mutants killed (100%), 0 survivors, null mutant passes. Both Python files PASS in all three isolated modes (-I -B, -I -O -B, -I -B -W error) with 0 bare asserts and no float arithmetic; 7 R5 must-fail controls are refused by the real checkers. Squash-merged to main as 43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd at 2026-12-01T09:11:18Z after an approving review; all CI checks green on the audited pull-request head.

**Law-4 novelty and scope.** N1. Cholesky/LDL^T diagonal-dominance certificates, Berry-curvature associator algebra and the 2x2 PT-symmetric phase diagram are established prior art; the contribution is an exact arithmetic formalization over Z and Z[i] in pure Init with every guard mutation-killed, plus explicit degenerate witnesses (non-PSD real and Hermitian matrices, a range-inclusion failure, and the EP2 metric kernel). Scope is finite-dimensional exact algebra: no analytic infinite-dimensional Krein-space theory and no numerical spectrum claims. No N2 claim is made.

**Key files at the originating commit.**

- [`packages/kahler-schur-ptkrein/ATTRIBUTION.md`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/ATTRIBUTION.md)
- [`packages/kahler-schur-ptkrein/KahlerSchurPTKrein.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/KahlerSchurPTKrein.lean)
- [`packages/kahler-schur-ptkrein/KahlerSchurPTKrein/CholeskyDD.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/CholeskyDD.lean)
- [`packages/kahler-schur-ptkrein/KahlerSchurPTKrein/GaussInt.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/GaussInt.lean)
- [`packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/KahlerSchur.lean)
- [`packages/kahler-schur-ptkrein/KahlerSchurPTKrein/PTKrein.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/PTKrein.lean)
- [`packages/kahler-schur-ptkrein/KahlerSchurPTKrein/SingularAssociator.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/KahlerSchurPTKrein/SingularAssociator.lean)
- [`packages/kahler-schur-ptkrein/LICENSE`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/LICENSE)
- [`packages/kahler-schur-ptkrein/VERIFICATION_RECEIPT.md`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/VERIFICATION_RECEIPT.md)
- [`packages/kahler-schur-ptkrein/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/VerifyAxioms.lean)
- [`packages/kahler-schur-ptkrein/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/lake-manifest.json)
- [`packages/kahler-schur-ptkrein/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/lakefile.toml)
- [`packages/kahler-schur-ptkrein/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/lean-toolchain)
- [`packages/kahler-schur-ptkrein/test_kahler_schur_ptkrein_r5.py`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/test_kahler_schur_ptkrein_r5.py)
- [`packages/kahler-schur-ptkrein/verify_kahler_schur_ptkrein.py`](https://github.com/Foundation-0/continuum/blob/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd/packages/kahler-schur-ptkrein/verify_kahler_schur_ptkrein.py)

---


Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
