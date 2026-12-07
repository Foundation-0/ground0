# Steklov-Schur and Spectral Galois Descent

> Topic `03-steklov-schur-and-spectral-galois-descent` of [Ground Zero](https://github.com/Foundation-0/ground0). 8 verified public entries.

Steklov and Schur-complement analysis, spectral inertia envelopes, and the algebraic Galois-descent classification of odd-harmonic coupling rings.

Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.

**Pure-Init Lean 4.36.0 theorems in this topic: 420.**

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [R_opt projected-inertia envelope and Stieltjes-Hankel indefinite bounds](#spectral-inertia-ropt-envelope) | `2026-11-21T00:01:39Z` | `N2` | `exact-Q` |
| 2 | [OptiFab Schur metrology closure audit](#optifab-schur-metrology-closure) | `2026-11-24T14:08:13Z` | `N1` | `exact-Q` |
| 3 | [Schur-Hagedorn cutoff counterterm identity](#continuum-schur-hagedorn-counterterm) | `2026-11-29T23:42:06Z` | `N1` | `exact-Q` |
| 4 | [Cave-shadow gauge obstruction theorem](#cave-shadow-gauge-obstruction) | `2026-12-01T01:16:05Z` | `N2` | `Lean4` |
| 5 | [Two-loop omitted-variable Schur defect and orthogonal gauge invariance](#continuum-schur-omitted-gauge-invariance) | `2026-12-01T01:36:43Z` | `N2` | `Lean4` |
| 6 | [Taylor-tower AD Schur inertia challenge](#continuum-taylor-ad-schur-inertia) | `2026-12-01T01:52:01Z` | `N1` | `Lean4` |
| 7 | [All-even-N Schur-Steklov-pi Galois descent (230 pure-Init Lean 4.36.0 theorems)](#schur-steklov-galois) | `2026-12-01T09:10:31Z` | `N1` | `Lean4` |
| 8 | [Unconditional constructive-real CReal analytic upgrades of SchurSteklov Galois descent and LatticeIsotropy V120/V600/V720 angles (190 pure-Init Lean 4.36.0 declarations)](#schur-lattice-creal-upgrade) (pending merge) | `2026-12-02T17:45:52Z` | `N1` | `Lean4` |

---

## R_opt projected-inertia envelope and Stieltjes-Hankel indefinite bounds

- **Slug:** `spectral-inertia-ropt-envelope`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-21T00:01:39Z`
- **Author date (UTC):** `2026-11-21T00:01:39Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-21T00:01:39Z`
- **Originating commit:** [`1dc18e495b1ecd018bb8d819d6b61f8441eb6586`](https://github.com/Foundation-0/spectral-inertia/commit/1dc18e495b1ecd018bb8d819d6b61f8441eb6586)
- **Preservation tag:** [`preserve/ground0/spectral-inertia-ropt-envelope`](https://github.com/Foundation-0/spectral-inertia/releases/tag/preserve/ground0/spectral-inertia-ropt-envelope)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/spectral-inertia`](https://github.com/Foundation-0/spectral-inertia) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Proves a guarded scale-invariant two-regime envelope bounding projected positive inertia (R_opt) and exact rational Stieltjes-Hankel indefinite bounds for arbitrary non-commuting Hermitian sums. Verified by a zero-float Fraction library with independent replay; Theorem A1 confirmed N2.

**Verification.** Proves a guarded scale-invariant two-regime envelope bounding projected positive inertia (R_opt) and exact rational Stieltjes-Hankel indefinite bounds for arbitrary non-commuting Hermitian sums. Verified by a zero-float Fraction library with independent replay; Theorem A1 confirmed N2.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Foundation-0/spectral-inertia/blob/1dc18e495b1ecd018bb8d819d6b61f8441eb6586/README.md)
- [`lean/README.md`](https://github.com/Foundation-0/spectral-inertia/blob/1dc18e495b1ecd018bb8d819d6b61f8441eb6586/lean/README.md)
- [`lean/SpectralInertia/Basic.lean`](https://github.com/Foundation-0/spectral-inertia/blob/1dc18e495b1ecd018bb8d819d6b61f8441eb6586/lean/SpectralInertia/Basic.lean)

---

## OptiFab Schur metrology closure audit

- **Slug:** `optifab-schur-metrology-closure`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-24T14:08:13Z`
- **Author date (UTC):** `2026-11-24T14:08:13Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-24T14:08:13Z`
- **Originating commit:** [`a42f5af47f3de4c1d2bf2f831078b1e4442735ca`](https://github.com/aska-physical/optifab/commit/a42f5af47f3de4c1d2bf2f831078b1e4442735ca)
- **Preservation tag:** [`preserve/ground0/optifab-schur-metrology-closure`](https://github.com/aska-physical/optifab/releases/tag/preserve/ground0/optifab-schur-metrology-closure)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`aska-physical/optifab`](https://github.com/aska-physical/optifab) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `NOASSERTION`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Closes a Schur-complement metrology loop for the optifab checked stack with an exact certificate and oracle. Verified by an R5 audit replay and certificate checks.

**Verification.** Closes a Schur-complement metrology loop for the optifab checked stack with an exact certificate and oracle. Verified by an R5 audit replay and certificate checks.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/schur-metrology-closure/OPTIFAB_SCHUR_METROLOGY_REPORT.md`](https://github.com/aska-physical/optifab/blob/a42f5af47f3de4c1d2bf2f831078b1e4442735ca/studies/schur-metrology-closure/OPTIFAB_SCHUR_METROLOGY_REPORT.md)
- [`studies/schur-metrology-closure/optifab_schur_metrology_audit.py`](https://github.com/aska-physical/optifab/blob/a42f5af47f3de4c1d2bf2f831078b1e4442735ca/studies/schur-metrology-closure/optifab_schur_metrology_audit.py)
- [`studies/schur-metrology-closure/optifab_schur_metrology_certificate.json`](https://github.com/aska-physical/optifab/blob/a42f5af47f3de4c1d2bf2f831078b1e4442735ca/studies/schur-metrology-closure/optifab_schur_metrology_certificate.json)
- [`studies/schur-metrology-closure/optifab_schur_metrology_oracle.py`](https://github.com/aska-physical/optifab/blob/a42f5af47f3de4c1d2bf2f831078b1e4442735ca/studies/schur-metrology-closure/optifab_schur_metrology_oracle.py)
- [`studies/schur-metrology-closure/test_optifab_schur_metrology_r5.py`](https://github.com/aska-physical/optifab/blob/a42f5af47f3de4c1d2bf2f831078b1e4442735ca/studies/schur-metrology-closure/test_optifab_schur_metrology_r5.py)

---

## Schur-Hagedorn cutoff counterterm identity

- **Slug:** `continuum-schur-hagedorn-counterterm`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-29T23:42:06Z`
- **Author date (UTC):** `2026-11-29T23:42:06Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-29T23:42:06Z`
- **Originating commit:** [`74f20b6b8b46a00e13f22138232d90f760000538`](https://github.com/Foundation-0/continuum/commit/74f20b6b8b46a00e13f22138232d90f760000538)
- **Preservation tag:** [`preserve/ground0/continuum-schur-hagedorn-counterterm`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/continuum-schur-hagedorn-counterterm)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Derives and certifies an exact Schur-complement Hagedorn cutoff counterterm identity. Verified by a pure int/Fraction certificate and standalone test replay.

**Verification.** Derives and certifies an exact Schur-complement Hagedorn cutoff counterterm identity. Verified by a pure int/Fraction certificate and standalone test replay.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/schur-hagedorn-cutoff-counterterm/README.md`](https://github.com/Foundation-0/continuum/blob/74f20b6b8b46a00e13f22138232d90f760000538/studies/schur-hagedorn-cutoff-counterterm/README.md)
- [`studies/schur-hagedorn-cutoff-counterterm/REPORT.md`](https://github.com/Foundation-0/continuum/blob/74f20b6b8b46a00e13f22138232d90f760000538/studies/schur-hagedorn-cutoff-counterterm/REPORT.md)
- [`studies/schur-hagedorn-cutoff-counterterm/schur_hagedorn_certificate.json`](https://github.com/Foundation-0/continuum/blob/74f20b6b8b46a00e13f22138232d90f760000538/studies/schur-hagedorn-cutoff-counterterm/schur_hagedorn_certificate.json)
- [`studies/schur-hagedorn-cutoff-counterterm/test_schur_hagedorn.py`](https://github.com/Foundation-0/continuum/blob/74f20b6b8b46a00e13f22138232d90f760000538/studies/schur-hagedorn-cutoff-counterterm/test_schur_hagedorn.py)
- [`studies/schur-hagedorn-cutoff-counterterm/verify_schur_hagedorn.py`](https://github.com/Foundation-0/continuum/blob/74f20b6b8b46a00e13f22138232d90f760000538/studies/schur-hagedorn-cutoff-counterterm/verify_schur_hagedorn.py)

---

## Cave-shadow gauge obstruction theorem

- **Slug:** `cave-shadow-gauge-obstruction`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T01:16:05Z`
- **Author date (UTC):** `2026-12-01T01:16:05Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T01:16:05Z`
- **Originating commit:** [`d3a539234f5d245c1f3ec18d4faca2ecb80066b6`](https://github.com/Foundation-0/cave-expedition/commit/d3a539234f5d245c1f3ec18d4faca2ecb80066b6)
- **Preservation tag:** [`preserve/ground0/cave-shadow-gauge-obstruction`](https://github.com/Foundation-0/cave-expedition/releases/tag/preserve/ground0/cave-shadow-gauge-obstruction)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/cave-expedition`](https://github.com/Foundation-0/cave-expedition) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Proves a gauge-shadow obstruction for cave-shadow tomography in Lean with a crosscheck oracle. Verified by kernel-checked proofs plus an independent exact crosscheck.

**Verification.** Proves a gauge-shadow obstruction for cave-shadow tomography in Lean with a crosscheck oracle. Verified by kernel-checked proofs plus an independent exact crosscheck.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/cave-shadow-gauge-obstruction/GaugeShadow.lean`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/GaugeShadow.lean)
- [`studies/cave-shadow-gauge-obstruction/README.md`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/README.md)
- [`studies/cave-shadow-gauge-obstruction/cave_shadow_gauge_crosscheck.py`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/cave_shadow_gauge_crosscheck.py)
- [`studies/cave-shadow-gauge-obstruction/cave_shadow_gauge_oracle.py`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/cave_shadow_gauge_oracle.py)
- [`studies/cave-shadow-gauge-obstruction/lake-manifest.json`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/lake-manifest.json)
- [`studies/cave-shadow-gauge-obstruction/lakefile.toml`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/lakefile.toml)
- [`studies/cave-shadow-gauge-obstruction/lean-toolchain`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/lean-toolchain)
- [`studies/cave-shadow-gauge-obstruction/test_cave_shadow_gauge.py`](https://github.com/Foundation-0/cave-expedition/blob/d3a539234f5d245c1f3ec18d4faca2ecb80066b6/studies/cave-shadow-gauge-obstruction/test_cave_shadow_gauge.py)

---

## Two-loop omitted-variable Schur defect and orthogonal gauge invariance

- **Slug:** `continuum-schur-omitted-gauge-invariance`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T01:36:43Z`
- **Author date (UTC):** `2026-12-01T01:36:43Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T01:36:43Z`
- **Originating commit:** [`40c5a6ee8e0d467a3efbc15a226673f866544a13`](https://github.com/Foundation-0/continuum/commit/40c5a6ee8e0d467a3efbc15a226673f866544a13)
- **Preservation tag:** [`preserve/ground0/continuum-schur-omitted-gauge-invariance`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/continuum-schur-omitted-gauge-invariance)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Proves orthogonal gauge invariance of the two-loop omitted-variable Schur-complement defect in pure-Init Lean 4.36 (propext, Quot.sound only, zero Classical.choice/sorryAx). Verified by constructive kernel proofs and exact pure-Q witnesses.

**Verification.** Proves orthogonal gauge invariance of the two-loop omitted-variable Schur-complement defect in pure-Init Lean 4.36 (propext, Quot.sound only, zero Classical.choice/sorryAx). Verified by constructive kernel proofs and exact pure-Q witnesses.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/schur-omitted-gauge-invariance/GaugeShadow.lean`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/GaugeShadow.lean)
- [`studies/schur-omitted-gauge-invariance/README.md`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/README.md)
- [`studies/schur-omitted-gauge-invariance/SchurOmitted.lean`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/SchurOmitted.lean)
- [`studies/schur-omitted-gauge-invariance/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/lake-manifest.json)
- [`studies/schur-omitted-gauge-invariance/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/lakefile.toml)
- [`studies/schur-omitted-gauge-invariance/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/lean-toolchain)
- [`studies/schur-omitted-gauge-invariance/schur_omitted_gauge_verifier.py`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/schur_omitted_gauge_verifier.py)
- [`studies/schur-omitted-gauge-invariance/test_schur_omitted_gauge.py`](https://github.com/Foundation-0/continuum/blob/40c5a6ee8e0d467a3efbc15a226673f866544a13/studies/schur-omitted-gauge-invariance/test_schur_omitted_gauge.py)

---

## Taylor-tower AD Schur inertia challenge

- **Slug:** `continuum-taylor-ad-schur-inertia`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T01:52:01Z`
- **Author date (UTC):** `2026-12-01T01:52:01Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T01:52:01Z`
- **Originating commit:** [`eec07fc48c2ace5c7c0ef52526c70aa4925bdccc`](https://github.com/Foundation-0/continuum/commit/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc)
- **Preservation tag:** [`preserve/ground0/continuum-taylor-ad-schur-inertia`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/continuum-taylor-ad-schur-inertia)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Formalizes a Taylor-tower almost-definite Schur inertia challenge in pure-Init Lean with an exact witness verifier. Verified by kernel-checked proofs and a standalone replay.

**Verification.** Formalizes a Taylor-tower almost-definite Schur inertia challenge in pure-Init Lean with an exact witness verifier. Verified by kernel-checked proofs and a standalone replay.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/taylor-tower-ad-schur-inertia/README.md`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/README.md)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD.lean)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD/Challenge.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD/Challenge.lean)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD/EpochRegion.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD/EpochRegion.lean)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD/GuwHessian.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD/GuwHessian.lean)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD/RecipPow.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD/RecipPow.lean)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD/SchurInertia.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD/SchurInertia.lean)
- [`studies/taylor-tower-ad-schur-inertia/TaylorAD/TaylorRing.lean`](https://github.com/Foundation-0/continuum/blob/eec07fc48c2ace5c7c0ef52526c70aa4925bdccc/studies/taylor-tower-ad-schur-inertia/TaylorAD/TaylorRing.lean)

---

## All-even-N Schur-Steklov-pi Galois descent (230 pure-Init Lean 4.36.0 theorems)

- **Slug:** `schur-steklov-galois`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T09:10:31Z`
- **Author date (UTC):** `2026-12-01T09:10:31Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T09:10:31Z`
- **Originating commit:** [`d12fcf82f43f3469941b46ed742c32fb6355cc4a`](https://github.com/Foundation-0/continuum/commit/d12fcf82f43f3469941b46ed742c32fb6355cc4a)
- **Preservation tag:** [`preserve/ground0/schur-steklov-galois`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/schur-steklov-galois)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 230

**Discovery.** Constructive pure-Init formalization of odd-harmonic polynomial identities and closed-form Schur matrix entries for every even N=2M; the exact algebraic rationality classification S_{2M} rational iff M in {1,2,3,4,6}, odd-coupling rationality iff M in {1,2,3}, and strict Galois descent iff N in {8,12}; concrete torsion-free cyclotomic rings with the derived row S_12 = [109/21, -8/7, -8/21, -2/7, -8/21, -8/7] and an explicit N=10 (sqrt 5) obstruction; a QRat Steklov defect-ratio sandwich and an all-K Euler odd-Basel Archimedes bracket; a counterexample family and constructive continuity repair at u=1; and a first-principles order-7 jet / coupled 7-step Picard ODE derivation with an exact fixed-point theorem.

**Verification.** Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build RC=0, 16 jobs, 0 warnings, 0 errors. VerifyAxioms.lean RC=0 auditing 230/230 exported theorems: 41 axiom-free, 44 [propext], 145 [propext, Quot.sound]; 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool, 0 custom axioms. Independent exact-Q verifier (fractions.Fraction and int only, 0 float, 0 bare assert) matches all 230 theorem names as an exact set, runs a 19-pattern banned-token scan, and rejects 10/10 domain-valid negative perturbation controls with distinct named error codes. Byte-identical PASS under python3 -I -B, -I -O -B and -I -B -W error. No mutation-kill percentage is reported for this package. Squash-merged to main as d12fcf82f43f3469941b46ed742c32fb6355cc4a at 2026-12-01T09:10:32Z after an approving review; all CI checks green on the audited pull-request head.

**Law-4 novelty and scope.** N1. The package's own receipt states that no component claims novelty beyond independent constructive formalization of credited prior art: the DFT triangle-wave and csc^2 sum rules, Niven's theorem, Cauchy's Basel method, Euler's pi^2/8 series and Archimedes' 223/71 < pi < 22/7 are classical. The local advances are the all-M generalization in pure-Init CRing, the matrix-level rationality iff, the constructive counterexample-and-repair pair, and the first-principles 7-jet derivation. Honest boundary: specializing the algebraic primitive root to a complex transcendental lies outside pure Init and is checked algebraically over Q[x]/(Phi_N(x)) for even N <= 24; pi bounds are over rational pi_Q in [223/71, 22/7] and finite partial sums, not an axiomatized real pi. No N2 claim is made.

**Key files at the originating commit.**

- [`packages/schur-steklov-galois/ATTRIBUTION.md`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/ATTRIBUTION.md)
- [`packages/schur-steklov-galois/LICENSE`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/LICENSE)
- [`packages/schur-steklov-galois/README.md`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/README.md)
- [`packages/schur-steklov-galois/SchurSteklov.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov.lean)
- [`packages/schur-steklov-galois/SchurSteklov/AquariusA2.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov/AquariusA2.lean)
- [`packages/schur-steklov-galois/SchurSteklov/ConcreteRings.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov/ConcreteRings.lean)
- [`packages/schur-steklov-galois/SchurSteklov/GaloisDescent.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov/GaloisDescent.lean)
- [`packages/schur-steklov-galois/SchurSteklov/PolyIdentity.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov/PolyIdentity.lean)
- [`packages/schur-steklov-galois/SchurSteklov/SteklovEnvelope.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov/SteklovEnvelope.lean)
- [`packages/schur-steklov-galois/SchurSteklov/TaylorJet7A12.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/SchurSteklov/TaylorJet7A12.lean)
- [`packages/schur-steklov-galois/VERIFICATION_RECEIPT.md`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/VERIFICATION_RECEIPT.md)
- [`packages/schur-steklov-galois/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/VerifyAxioms.lean)
- [`packages/schur-steklov-galois/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/lake-manifest.json)
- [`packages/schur-steklov-galois/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/lakefile.toml)
- [`packages/schur-steklov-galois/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/lean-toolchain)
- [`packages/schur-steklov-galois/test_schur_steklov_controls.py`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/test_schur_steklov_controls.py)
- [`packages/schur-steklov-galois/verify_schur_steklov.py`](https://github.com/Foundation-0/continuum/blob/d12fcf82f43f3469941b46ed742c32fb6355cc4a/packages/schur-steklov-galois/verify_schur_steklov.py)

---

## Unconditional constructive-real CReal analytic upgrades of SchurSteklov Galois descent and LatticeIsotropy V120/V600/V720 angles (190 pure-Init Lean 4.36.0 declarations)

- **Slug:** `schur-lattice-creal-upgrade`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-02T17:45:52Z`
- **Author date (UTC):** `2026-12-02T17:45:52Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-02T17:45:52Z`
- **Originating commit:** [`ec784af154808d1e60025fa59396956e346e78ea`](https://github.com/Foundation-0/continuum/commit/ec784af154808d1e60025fa59396956e346e78ea)
- **Preservation tag:** [`preserve/ground0/schur-lattice-creal-upgrade`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/schur-lattice-creal-upgrade)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** pending merge ([`Foundation-0/continuum#35`](https://github.com/Foundation-0/continuum/pull/35), ref `pull/35/head`)
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 190

**Discovery.** Unconditional pure-Init Lean 4.36.0 constructive-real (TrigCReal.CReal) analytic upgrade across three modules (CRealComplexCore 64 [49 theorems], SchurUpgrade 70 [57 theorems], LatticeUpgrade 56 [47 theorems]; 190 public declarations including 153 theorems): builds positive CReal reciprocal crealInvPos, continuity-lifted sinCReal Taylor sandwiches and positivity on (0, pi), and constructive complex ring CComplex with De Moivre's theorem; upgrades schur-steklov-galois (d12fcf82f43f3469941b46ed742c32fb6355cc4a) unconditionally across GaloisDescent (10 theorems), ConcreteRings (10 theorems, including constructive irrationality of S_10(0,1)), and SteklovEnvelope (8 theorems via Archimedes pi brackets); and embeds ZPhi and ZPhiSqrt2 injectively and order-preservingly into CReal to upgrade companion lattice-isotropy-v120-four-design (ec784af154808d1e60025fa59396956e346e78ea) with exact arccosCReal angles, theta_pack(V120) = pi/10, theta_cov(V120) + theta_pack(V600) = pi/6, unconditional Niven irrationality (~IsRealPiRational) for theta_cov(V120), theta_pack(V600), and theta_cov(V720), and CReal lifting of the V720 chamber cone covering bound.

**Verification.** Lean 4.36.0 pure Init (lake-manifest.json packages: [], referencing SHA-256-pinned read-only local source mirrors deps/trig-creal and deps/schur-steklov-galois plus sibling LatticeIsotropy via srcDir with zero external Lake downloads); isolated temporary-directory lake build RC=0 (55/55 jobs, 0 errors, 0 warnings). VerifyAxioms.lean runs a live 1-for-1 #print axioms sweep across all 190 SchurLatticeUpgrade public declarations: 1 [propext] and 189 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Upgrades schur-steklov-galois (d12fcf82f43f3469941b46ed742c32fb6355cc4a) and companion lattice-isotropy-v120-four-design (ec784af154808d1e60025fa59396956e346e78ea) without altering prior anchors. Pinned at open pull-request head Foundation-0/continuum#35 (ec784af154808d1e60025fa59396956e346e78ea); pending merge.

**Law-4 novelty and scope.** Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Classical Steklov-Schur complements (Steklov 1902; Schur 1917), Archimedes pi brackets, Bishop constructive reals (Bishop 1967; Bishop & Bridges 1985), De Moivre's theorem, Taylor series, Niven's theorem (1956), classical Mathlib/Mizar/Isabelle/Coq formalizations, and the prior anchored algebraic packages schur-steklov-galois (d12fcf82f43f3469941b46ed742c32fb6355cc4a), trig-creal-niven-engine (0994c4c7fe93b0b28c472fd537c94f9ef9f7736c), and companion lattice-isotropy-v120-four-design (ec784af154808d1e60025fa59396956e346e78ea) are credited prior art. Honest boundaries: upgrades SchurSteklov and LatticeIsotropy to unconditional constructive CReal theorems without mutating prior anchors; read-only SHA-pinned upstream source mirrors in deps/trig-creal/ (9 files) and deps/schur-steklov-galois/ (7 files) are bundled strictly for standalone builds and excluded from the 190-declaration count (zero double-counting). No N2 claim is made.

**Key files at the originating commit.**

- [`packages/lattice-isotropy-upgrade/ATTRIBUTION.md`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/ATTRIBUTION.md)
- [`packages/lattice-isotropy-upgrade/LICENSE`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/LICENSE)
- [`packages/lattice-isotropy-upgrade/README.md`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/README.md)
- [`packages/lattice-isotropy-upgrade/SchurLatticeUpgrade.lean`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/SchurLatticeUpgrade.lean)
- [`packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/CRealComplexCore.lean`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/CRealComplexCore.lean)
- [`packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/LatticeUpgrade.lean`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/LatticeUpgrade.lean)
- [`packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/SchurUpgrade.lean`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/SchurLatticeUpgrade/SchurUpgrade.lean)
- [`packages/lattice-isotropy-upgrade/VERIFICATION_RECEIPT.md`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/VERIFICATION_RECEIPT.md)
- [`packages/lattice-isotropy-upgrade/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/VerifyAxioms.lean)
- [`packages/lattice-isotropy-upgrade/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/lake-manifest.json)
- [`packages/lattice-isotropy-upgrade/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/lakefile.toml)
- [`packages/lattice-isotropy-upgrade/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/lean-toolchain)
- [`packages/lattice-isotropy-upgrade/test_lattice_isotropy.py`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/test_lattice_isotropy.py)
- [`packages/lattice-isotropy-upgrade/verify_lattice_isotropy.py`](https://github.com/Foundation-0/continuum/blob/ec784af154808d1e60025fa59396956e346e78ea/packages/lattice-isotropy-upgrade/verify_lattice_isotropy.py)

---


Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
