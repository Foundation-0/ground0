# Hyperspheric Geometry and Quantization

> Topic `07-hyperspheric-geometry-and-quantization` of [Ground Zero](https://github.com/Foundation-0/ground0). 6 verified public entries.

Spherical and hyperspherical equilibrium geometry, charge certification, lattice quantization and rotation parameterizations.

Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [384-bit Krawczyk-Bareiss certification of n=7 and n=8 charge equilibria](#point-charges-n7-n8-certification) | `2026-10-18T19:26:45Z` | `N2` | `exact-Q` |
| 2 | [Existence certificates for central configurations of 8, 9 and 10 equal masses](#relative-equilibria-equal-mass-existence) (pending merge) | `2026-11-15T10:04:59Z` | `N1` | `exact-Q` |
| 3 | [Four point charges with eleven equilibria, above Maxwell's bound of nine](#point-charges-four-charges-eleven) (pending merge) | `2026-11-15T15:03:56Z` | `N1` | `exact-Q` |
| 4 | [A_16 [16,11,4] SECDED lattice quantization with proved rounding bounds](#siliquant-a16-lattice-quantization) | `2026-11-15T21:22:52Z` | `N1` | `exact-Q` |
| 5 | [Single-step Cayley SO(3) full-cover theorem](#holosphere-cayley-so3-full-cover) | `2026-11-25T22:37:41Z` | `N2` | `Lean4` |
| 6 | [Juno JIRAM PJ4 polar vortex polygons versus spherical Riesz equilibria](#juno-polar-vortex-riesz) | `2026-11-28T22:50:05Z` | `N1` | `exact-Q` |

---

## 384-bit Krawczyk-Bareiss certification of n=7 and n=8 charge equilibria

- **Slug:** `point-charges-n7-n8-certification`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-18T19:26:45Z`
- **Author date (UTC):** `2026-10-18T19:26:45Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-18T19:26:45Z`
- **Originating commit:** [`51b9a0e54c93f849ddd6e0d0260a4bfc9c660722`](https://github.com/Foundation-0/point-charges/commit/51b9a0e54c93f849ddd6e0d0260a4bfc9c660722)
- **Preservation tag:** [`preserve/ground0/point-charges-n7-n8-certification`](https://github.com/Foundation-0/point-charges/releases/tag/preserve/ground0/point-charges-n7-n8-certification)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/point-charges`](https://github.com/Foundation-0/point-charges) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Certifies 44/44 equilibria for n=7 and 51>49 for n=8 via 384-bit Krawczyk and Bareiss exact arithmetic with an axial Milnor-8 flat-point unfolding, isolating the float64 cancellation collapse. Verified by pure Z/Q certification with independent replay.

**Verification.** Certifies 44/44 equilibria for n=7 and 51>49 for n=8 via 384-bit Krawczyk and Bareiss exact arithmetic with an axial Milnor-8 flat-point unfolding, isolating the float64 cancellation collapse. Verified by pure Z/Q certification with independent replay.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`certificates/n3-triangle.json`](https://github.com/Foundation-0/point-charges/blob/51b9a0e54c93f849ddd6e0d0260a4bfc9c660722/certificates/n3-triangle.json)
- [`certificates/n4-triangle-plus-centre.json`](https://github.com/Foundation-0/point-charges/blob/51b9a0e54c93f849ddd6e0d0260a4bfc9c660722/certificates/n4-triangle-plus-centre.json)
- [`certificates/n5-abk-bipyramid.json`](https://github.com/Foundation-0/point-charges/blob/51b9a0e54c93f849ddd6e0d0260a4bfc9c660722/certificates/n5-abk-bipyramid.json)
- [`certificates/n6-abk-plus-centre.json`](https://github.com/Foundation-0/point-charges/blob/51b9a0e54c93f849ddd6e0d0260a4bfc9c660722/certificates/n6-abk-plus-centre.json)

---

## Existence certificates for central configurations of 8, 9 and 10 equal masses

- **Slug:** `relative-equilibria-equal-mass-existence`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-15T10:04:59Z`
- **Author date (UTC):** `2026-11-15T10:04:59Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-15T10:04:59Z`
- **Originating commit:** [`d1fb6e713b08b45c3ec3687adb0109cf6eb6a257`](https://github.com/Foundation-0/relative-equilibria/commit/d1fb6e713b08b45c3ec3687adb0109cf6eb6a257)
- **Preservation tag:** [`preserve/ground0/relative-equilibria-equal-mass-existence`](https://github.com/Foundation-0/relative-equilibria/releases/tag/preserve/ground0/relative-equilibria-equal-mass-existence) (to be created when this registration is approved; see the overview)
- **Preservation label:** `preservation-critical` (`#B60205`) (applied with the tag)
- **Origin repository:** [`Foundation-0/relative-equilibria`](https://github.com/Foundation-0/relative-equilibria) (public)
- **Publication state:** pending: head of open pull request [Foundation-0/relative-equilibria#16](https://github.com/Foundation-0/relative-equilibria/pull/16), not merged
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** A draft pull request gives existence certificates for at least 20, 42 and 67 classes of central configurations of 8, 9 and 10 equal masses. Completeness is not proved; by the pull request's account the lists match published numerical ones.

**Verification.** An exact-rational verifier in the pull request accepts each certificate, and corruption tests are included. The pull request labels each result claimed. No person has reviewed it; it is a draft, and it is not merged.

**Law-4 novelty and scope.** Tier N1 is the catalogue's floor tier, set at registration; no prior-art audit was made for this registration. The work is the head of an open pull request and is not merged. Scope is exactly the artifacts pinned at that commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`certificates/cc-a1-n10.json`](https://github.com/Foundation-0/relative-equilibria/blob/d1fb6e713b08b45c3ec3687adb0109cf6eb6a257/certificates/cc-a1-n10.json)
- [`certificates/cc-a1-n8.json`](https://github.com/Foundation-0/relative-equilibria/blob/d1fb6e713b08b45c3ec3687adb0109cf6eb6a257/certificates/cc-a1-n8.json)
- [`certificates/cc-a1-n9.json`](https://github.com/Foundation-0/relative-equilibria/blob/d1fb6e713b08b45c3ec3687adb0109cf6eb6a257/certificates/cc-a1-n9.json)
- [`results/cc-equal-masses/README.md`](https://github.com/Foundation-0/relative-equilibria/blob/d1fb6e713b08b45c3ec3687adb0109cf6eb6a257/results/cc-equal-masses/README.md)
- [`results/cc-equal-masses/verify_rational.py`](https://github.com/Foundation-0/relative-equilibria/blob/d1fb6e713b08b45c3ec3687adb0109cf6eb6a257/results/cc-equal-masses/verify_rational.py)

---

## Four point charges with eleven equilibria, above Maxwell's bound of nine

- **Slug:** `point-charges-four-charges-eleven`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-15T15:03:56Z`
- **Author date (UTC):** `2026-11-15T15:03:56Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-15T15:03:56Z`
- **Originating commit:** [`da0aaa4f44780e27eef1ca44d80f4d743592095a`](https://github.com/Foundation-0/point-charges/commit/da0aaa4f44780e27eef1ca44d80f4d743592095a)
- **Preservation tag:** [`preserve/ground0/point-charges-four-charges-eleven`](https://github.com/Foundation-0/point-charges/releases/tag/preserve/ground0/point-charges-four-charges-eleven) (to be created when this registration is approved; see the overview)
- **Preservation label:** `preservation-critical` (`#B60205`) (applied with the tag)
- **Origin repository:** [`Foundation-0/point-charges`](https://github.com/Foundation-0/point-charges) (public)
- **Publication state:** pending: head of open pull request [Foundation-0/point-charges#22](https://github.com/Foundation-0/point-charges/pull/22), not merged
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** A draft pull request adds configurations of four positive point charges with exactly 11 non-degenerate equilibria, against Maxwell's bound of 9, built by two different methods. It also adds certificates for eight charges with exactly 49 equilibria and nine with exactly 64, which meet the bound and do not beat it.

**Verification.** Each certificate is in the repository's format and, by the pull request's account, is accepted by its interval-arithmetic verifier, by a separately written counter, and by a checker that proves at least 11. The pull request states that the status is claimed and that both examples are very narrow: a relative change of 1e-5 destroys them. It is a draft, and it is not merged.

**Law-4 novelty and scope.** Tier N1 is the catalogue's floor tier, set at registration; no prior-art audit was made for this registration. The work is the head of an open pull request and is not merged. Scope is exactly the artifacts pinned at that commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`certificates/n4-eleven-flat.json`](https://github.com/Foundation-0/point-charges/blob/da0aaa4f44780e27eef1ca44d80f4d743592095a/certificates/n4-eleven-flat.json)
- [`certificates/n4-eleven-jet.json`](https://github.com/Foundation-0/point-charges/blob/da0aaa4f44780e27eef1ca44d80f4d743592095a/certificates/n4-eleven-jet.json)
- [`certificates/n4-eleven-short.json`](https://github.com/Foundation-0/point-charges/blob/da0aaa4f44780e27eef1ca44d80f4d743592095a/certificates/n4-eleven-short.json)
- [`certificates/n4-second-family.json`](https://github.com/Foundation-0/point-charges/blob/da0aaa4f44780e27eef1ca44d80f4d743592095a/certificates/n4-second-family.json)

---

## A_16 [16,11,4] SECDED lattice quantization with proved rounding bounds

- **Slug:** `siliquant-a16-lattice-quantization`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-15T21:22:52Z`
- **Author date (UTC):** `2026-11-15T21:22:52Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-15T21:22:52Z`
- **Originating commit:** [`e1284e9d41632d30f2c554edaa7b9de261d0a465`](https://github.com/Moissanite-Labs/siliquant/commit/e1284e9d41632d30f2c554edaa7b9de261d0a465)
- **Preservation tag:** [`preserve/ground0/siliquant-a16-lattice-quantization`](https://github.com/Moissanite-Labs/siliquant/releases/tag/preserve/ground0/siliquant-a16-lattice-quantization)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/siliquant`](https://github.com/Moissanite-Labs/siliquant) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Develops A_16 extended-Hamming [16,11,4] SECDED lattice quantization with proved rounding floors/ceilings (Shannon floor, best scalar quantiser, lattice-cell shape worth), QuadLPT, zero-drift gauges and MXFP8 cliff protection. Verified by exact bound computations, held-out certificates and Lean proofs.

**Verification.** Develops A_16 extended-Hamming [16,11,4] SECDED lattice quantization with proved rounding floors/ceilings (Shannon floor, best scalar quantiser, lattice-cell shape worth), QuadLPT, zero-drift gauges and MXFP8 cliff protection. Verified by exact bound computations, held-out certificates and Lean proofs.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/siliquant/blob/e1284e9d41632d30f2c554edaa7b9de261d0a465/README.md)

---

## Single-step Cayley SO(3) full-cover theorem

- **Slug:** `holosphere-cayley-so3-full-cover`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-25T22:37:41Z`
- **Author date (UTC):** `2026-11-25T22:37:41Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-25T22:37:41Z`
- **Originating commit:** [`895b0ccd79c9fdbd553ed00a862e25606d80d152`](https://github.com/Moissanite-Labs/holosphere/commit/895b0ccd79c9fdbd553ed00a862e25606d80d152)
- **Preservation tag:** [`preserve/ground0/holosphere-cayley-so3-full-cover`](https://github.com/Moissanite-Labs/holosphere/releases/tag/preserve/ground0/holosphere-cayley-so3-full-cover)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Proves that one Cayley step on ||omega||<=1 covers 100% of SO(3) and A_5 with zero 180-degree pole, since the rotation angle is phi=4*arctan||omega|| and every involution sits at finite ||omega||=1. Verified as a pure-Init Lean 4.36 theorem with a +/-I-invariant adjoint readout.

**Verification.** Proves that one Cayley step on ||omega||<=1 covers 100% of SO(3) and A_5 with zero 180-degree pole, since the rotation angle is phi=4*arctan||omega|| and every involution sits at finite ||omega||=1. Verified as a pure-Init Lean 4.36 theorem with a +/-I-invariant adjoint readout.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`lean/HoloSphereInvariants.lean`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/HoloSphereInvariants.lean)
- [`lean/README.md`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/README.md)
- [`lean/holosphere_lean_certificate.json`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/holosphere_lean_certificate.json)
- [`lean/holosphere_lean_oracle.py`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/holosphere_lean_oracle.py)
- [`lean/lakefile.toml`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/lakefile.toml)
- [`lean/lean-toolchain`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/lean-toolchain)
- [`lean/test_holosphere_lean_r5.py`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/test_holosphere_lean_r5.py)
- [`lean/verify_holosphere_lean.py`](https://github.com/Moissanite-Labs/holosphere/blob/895b0ccd79c9fdbd553ed00a862e25606d80d152/lean/verify_holosphere_lean.py)

---

## Juno JIRAM PJ4 polar vortex polygons versus spherical Riesz equilibria

- **Slug:** `juno-polar-vortex-riesz`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T22:50:05Z`
- **Author date (UTC):** `2026-11-28T22:50:05Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T22:50:05Z`
- **Originating commit:** [`f692e15cca6fd70134c0b09631355504900235c5`](https://github.com/Foundation-0/point-charges/commit/f692e15cca6fd70134c0b09631355504900235c5)
- **Preservation tag:** [`preserve/ground0/juno-polar-vortex-riesz`](https://github.com/Foundation-0/point-charges/releases/tag/preserve/ground0/juno-polar-vortex-riesz)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/point-charges`](https://github.com/Foundation-0/point-charges) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Cross-checks NASA Juno JIRAM PJ4 circumpolar vortex polygons against spherical Riesz E_1 and Fekete equilibria. Verified by pure-Q S^2(Q) Euler/symmetry verification.

**Verification.** Cross-checks NASA Juno JIRAM PJ4 circumpolar vortex polygons against spherical Riesz E_1 and Fekete equilibria. Verified by pure-Q S^2(Q) Euler/symmetry verification.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/jupiter-polar-vortex-riesz-equilibria/REPORT.md`](https://github.com/Foundation-0/point-charges/blob/f692e15cca6fd70134c0b09631355504900235c5/studies/jupiter-polar-vortex-riesz-equilibria/REPORT.md)
- [`studies/jupiter-polar-vortex-riesz-equilibria/juno_pj4_swath_fixture.json`](https://github.com/Foundation-0/point-charges/blob/f692e15cca6fd70134c0b09631355504900235c5/studies/jupiter-polar-vortex-riesz-equilibria/juno_pj4_swath_fixture.json)
- [`studies/jupiter-polar-vortex-riesz-equilibria/juno_polar_vortex_riesz_certificate.json`](https://github.com/Foundation-0/point-charges/blob/f692e15cca6fd70134c0b09631355504900235c5/studies/jupiter-polar-vortex-riesz-equilibria/juno_polar_vortex_riesz_certificate.json)
- [`studies/jupiter-polar-vortex-riesz-equilibria/juno_riesz_oracle.py`](https://github.com/Foundation-0/point-charges/blob/f692e15cca6fd70134c0b09631355504900235c5/studies/jupiter-polar-vortex-riesz-equilibria/juno_riesz_oracle.py)
- [`studies/jupiter-polar-vortex-riesz-equilibria/test_juno_polar_vortex_riesz_r5.py`](https://github.com/Foundation-0/point-charges/blob/f692e15cca6fd70134c0b09631355504900235c5/studies/jupiter-polar-vortex-riesz-equilibria/test_juno_polar_vortex_riesz_r5.py)
- [`studies/jupiter-polar-vortex-riesz-equilibria/verify_juno_riesz.py`](https://github.com/Foundation-0/point-charges/blob/f692e15cca6fd70134c0b09631355504900235c5/studies/jupiter-polar-vortex-riesz-equilibria/verify_juno_riesz.py)

---


Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).

---

Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
