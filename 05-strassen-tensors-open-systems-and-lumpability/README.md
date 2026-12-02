# Strassen Tensors, Open Systems and Lumpability

> Topic `05-strassen-tensors-open-systems-and-lumpability` of [Ground Zero](https://github.com/Foundation-0/ground0). 6 verified public entries.

Tensor and asymptotic-spectrum certificates, open-system and lumpability obstructions, recurrent loop dynamics, and exact weight-space invariants.

Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.

**Pure-Init Lean 4.36.0 theorems in this topic: 695.**

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [Weft v2 pure-Init weight-space invariants](#weft-v2-weight-invariants) | `2026-11-11T10:44:30Z` | `N1` | `Lean4` |
| 2 | [Zero-KV recurrent looping, Riccati-Cayley damping and ultrametric MoE cache](#sililoop-loop-dynamics) | `2026-11-28T11:48:15Z` | `N1` | `C11` |
| 3 | [Ultrametric, 2-adic and tensor-rank exact witnesses](#math0-ultrametric-tensor-rank-witnesses) | `2026-11-28T20:30:25Z` | `N2` | `exact-Q` |
| 4 | [Exact Boltzmann 2-block Markov lumpability, polymatroid fibring and formal axiom-firewall certificates (212 pure-Init Lean 4.36.0 theorems)](#boltzmann-lumpability-metashield) | `2026-12-01T09:10:36Z` | `N1` | `Lean4` |
| 5 | [Strassen asymptotic spectrum certificates and discrete spectral-invariant open-system bath obstructions (292 pure-Init Lean 4.36.0 declarations)](#strassen-spectrum-dsi) | `2026-12-01T09:43:29Z` | `N1` | `Lean4` |
| 6 | [Pure-Init neural DAG cumulant sign laws, bilinear gated curl and gauge obstructions (191 pure-Init Lean 4.36.0 declarations)](#transverse-dag-smooth-theory) (pending merge) | `2026-12-02T16:09:06Z` | `N1` | `Lean4` |

---

## Weft v2 pure-Init weight-space invariants

- **Slug:** `weft-v2-weight-invariants`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-11T10:44:30Z`
- **Author date (UTC):** `2026-11-11T10:44:30Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-11T16:56:03Z`
- **Originating commit:** [`67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0`](https://github.com/Moissanite-Labs/weft-loom/commit/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0)
- **Preservation tag:** [`preserve/ground0/weft-v2-weight-invariants`](https://github.com/Moissanite-Labs/weft-loom/releases/tag/preserve/ground0/weft-v2-weight-invariants)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Formalizes pure-Init Lean invariants for the Weft v2 weight-space transport experiment. Verified by kernel-checked invariants alongside the recorded experiment.

**Verification.** Formalizes pure-Init Lean invariants for the Weft v2 weight-space transport experiment. Verified by kernel-checked invariants alongside the recorded experiment.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`weft-v2-gemini-carbon-2026-11/PROVENANCE.md`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/PROVENANCE.md)
- [`weft-v2-gemini-carbon-2026-11/README.md`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/README.md)
- [`weft-v2-gemini-carbon-2026-11/SHA256SUMS`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/SHA256SUMS)
- [`weft-v2-gemini-carbon-2026-11/WeftInvariants.lean`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/WeftInvariants.lean)
- [`weft-v2-gemini-carbon-2026-11/c11_conformance_report.json`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/c11_conformance_report.json)
- [`weft-v2-gemini-carbon-2026-11/certificates.json`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/certificates.json)
- [`weft-v2-gemini-carbon-2026-11/plot_figures.py`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/plot_figures.py)
- [`weft-v2-gemini-carbon-2026-11/test_weft_v2_c11.c`](https://github.com/Moissanite-Labs/weft-loom/blob/67c0359d38bc82aafda9f6d96eb7a59e55cfb6e0/weft-v2-gemini-carbon-2026-11/test_weft_v2_c11.c)

---

## Zero-KV recurrent looping, Riccati-Cayley damping and ultrametric MoE cache

- **Slug:** `sililoop-loop-dynamics`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T11:48:15Z`
- **Author date (UTC):** `2026-11-28T11:48:15Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T11:48:15Z`
- **Originating commit:** [`bfad53c5f93808063878ecdd92c2bedfa09cd909`](https://github.com/Moissanite-Labs/sililoop/commit/bfad53c5f93808063878ecdd92c2bedfa09cd909)
- **Preservation tag:** [`preserve/ground0/sililoop-loop-dynamics`](https://github.com/Moissanite-Labs/sililoop/releases/tag/preserve/ground0/sililoop-loop-dynamics)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Moissanite-Labs/sililoop`](https://github.com/Moissanite-Labs/sililoop) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `C11` - compiled and executed C11 reference implementation

**Discovery.** Packages 0-byte-KV upper-layer recurrent looping, a contractive Riccati-Cayley orbit damper (rho<phi^-1), norm-gated adaptive halting and a HYST_2 ultrametric MoE cache with Kirchhoff conservation. Verified by cross-language 0-ULP C11/C++20/Python parity and 3-mode isolated CPU tests.

**Verification.** Packages 0-byte-KV upper-layer recurrent looping, a contractive Riccati-Cayley orbit damper (rho<phi^-1), norm-gated adaptive halting and a HYST_2 ultrametric MoE cache with Kirchhoff conservation. Verified by cross-language 0-ULP C11/C++20/Python parity and 3-mode isolated CPU tests.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/README.md)
- [`include/sililoop_c_abi.h`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/include/sililoop_c_abi.h)
- [`include/sililoop_core.hpp`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/include/sililoop_core.hpp)
- [`sililoop/__init__.py`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/sililoop/__init__.py)
- [`sililoop/__main__.py`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/sililoop/__main__.py)
- [`sililoop/cli.py`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/sililoop/cli.py)
- [`sililoop/errors.py`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/sililoop/errors.py)
- [`sililoop/halting.py`](https://github.com/Moissanite-Labs/sililoop/blob/bfad53c5f93808063878ecdd92c2bedfa09cd909/sililoop/halting.py)

---

## Ultrametric, 2-adic and tensor-rank exact witnesses

- **Slug:** `math0-ultrametric-tensor-rank-witnesses`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T20:30:25Z`
- **Author date (UTC):** `2026-11-28T20:30:25Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T20:30:25Z`
- **Originating commit:** [`58dfe2710f6a68ceed9642595564ab405cacd4f9`](https://github.com/Foundation-0/math0/commit/58dfe2710f6a68ceed9642595564ab405cacd4f9)
- **Preservation tag:** [`preserve/ground0/math0-ultrametric-tensor-rank-witnesses`](https://github.com/Foundation-0/math0/releases/tag/preserve/ground0/math0-ultrametric-tensor-rank-witnesses)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/math0`](https://github.com/Foundation-0/math0) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Establishes a finite-n tensor-rank floor R^4>=n^9, Monna ball-slab contiguity, Kozyrev-Haar wavelets, a Tutte-Coxeter SPFA witness and a triple-independent Dyck refutation of Gao-Gu Conjecture 4.12. Verified by exact Z/Q witnesses and 12 pure-Init Lean 4.36 theorems.

**Verification.** Establishes a finite-n tensor-rank floor R^4>=n^9, Monna ball-slab contiguity, Kozyrev-Haar wavelets, a Tutte-Coxeter SPFA witness and a triple-independent Dyck refutation of Gao-Gu Conjecture 4.12. Verified by exact Z/Q witnesses and 12 pure-Init Lean 4.36 theorems.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/ultrametric-tensor-rank-witnesses/README.md`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/README.md)
- [`studies/ultrametric-tensor-rank-witnesses/REPORT.md`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/REPORT.md)
- [`studies/ultrametric-tensor-rank-witnesses/UltrametricExactCompanion.lean`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/UltrametricExactCompanion.lean)
- [`studies/ultrametric-tensor-rank-witnesses/lake-manifest.json`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/lake-manifest.json)
- [`studies/ultrametric-tensor-rank-witnesses/lakefile.toml`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/lakefile.toml)
- [`studies/ultrametric-tensor-rank-witnesses/lean-toolchain`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/lean-toolchain)
- [`studies/ultrametric-tensor-rank-witnesses/safe_io.py`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/safe_io.py)
- [`studies/ultrametric-tensor-rank-witnesses/small_index_mirage_detector.py`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/ultrametric-tensor-rank-witnesses/small_index_mirage_detector.py)

---

## Strassen asymptotic spectrum certificates and discrete spectral-invariant open-system bath obstructions (292 pure-Init Lean 4.36.0 declarations)

- **Slug:** `strassen-spectrum-dsi`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T09:43:29Z`
- **Author date (UTC):** `2026-12-01T09:43:29Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T09:43:29Z`
- **Originating commit:** [`df559baf3167ea8a11d01676673445474a88f3d9`](https://github.com/Foundation-0/math0/commit/df559baf3167ea8a11d01676673445474a88f3d9)
- **Preservation tag:** [`preserve/ground0/strassen-spectrum-dsi`](https://github.com/Foundation-0/math0/releases/tag/preserve/ground0/strassen-spectrum-dsi)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/math0`](https://github.com/Foundation-0/math0) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 292

**Discovery.** Exact-rational pure-Init formalization of soundness results around Strassen preordered semirings and asymptotic-spectrum certificates (including catalyst comparison and explicit finite-horizon limits), a chi^2 data-processing inequality with exact drop, a rational polymatroid fibring identity, three classes of classical doubly-stochastic channels with block-swap marginal invariance, a finite Ville bound on betting trees, and periodic linear recurrences.

**Verification.** Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake env lean VerifyAxioms.lean exit 0 with 292/292 declarations within [propext, Quot.sound]: 85 axiom-free, 69 [propext], 1 [Quot.sound], 137 [propext, Quot.sound]. Private declarations, where-auxiliary lemmas, structure projections and deriving instances are covered through the public declarations that use them. Exact-rational verifier and 22 test groups pass in all three isolated modes (-I -B, -I -O -B, -I -B -W error); AST mutation testing kills 175/175 mutants (100%) with the null mutant passing; 9/9 R5 must-fail controls are refused with their exact codes. Squash-merged to main as df559baf3167ea8a11d01676673445474a88f3d9 at 2026-12-01T09:43:31Z after an approving review; all CI checks green on the audited pull-request head.

**Law-4 novelty and scope.** N1. Strassen's asymptotic spectrum of preordered semirings, the chi^2 data-processing inequality, polymatroid identities, doubly-stochastic channel classes and Ville's inequality are credited prior art. The contribution is exact-rational constructive formalization with explicit obstruction witnesses: a zero-catalyst failure, an unbounded a' case, a finite-horizon-only bound that fails at an explicit n, non-stochastic and negative-entry chi^2 inflations, a non-submodular h(A)=|A|^2 giving I_h=-2, a non-contracting identity channel, a submartingale drift violation and a non-periodic surrogate. These are statements about classical channels and exact rational objects, not about quantum channels or measured open-system dynamics. No N2 claim is made.

**Key files at the originating commit.**

- [`packages/strassen-spectrum-dsi/ATTRIBUTION.md`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/ATTRIBUTION.md)
- [`packages/strassen-spectrum-dsi/LICENSE`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/LICENSE)
- [`packages/strassen-spectrum-dsi/StrassenSpectrumDSI.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/StrassenSpectrumDSI.lean)
- [`packages/strassen-spectrum-dsi/StrassenSpectrumDSI/Chi2DPIPolymatroid.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/StrassenSpectrumDSI/Chi2DPIPolymatroid.lean)
- [`packages/strassen-spectrum-dsi/StrassenSpectrumDSI/RatBetTreeDSI.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/StrassenSpectrumDSI/RatBetTreeDSI.lean)
- [`packages/strassen-spectrum-dsi/StrassenSpectrumDSI/RatQ.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/StrassenSpectrumDSI/RatQ.lean)
- [`packages/strassen-spectrum-dsi/StrassenSpectrumDSI/StrassenSpectrum.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/StrassenSpectrumDSI/StrassenSpectrum.lean)
- [`packages/strassen-spectrum-dsi/StrassenSpectrumDSI/ThreeRegimeChannels.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/StrassenSpectrumDSI/ThreeRegimeChannels.lean)
- [`packages/strassen-spectrum-dsi/VERIFICATION_RECEIPT.md`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/VERIFICATION_RECEIPT.md)
- [`packages/strassen-spectrum-dsi/VerifyAxioms.lean`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/VerifyAxioms.lean)
- [`packages/strassen-spectrum-dsi/lake-manifest.json`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/lake-manifest.json)
- [`packages/strassen-spectrum-dsi/lakefile.toml`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/lakefile.toml)
- [`packages/strassen-spectrum-dsi/lean-toolchain`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/lean-toolchain)
- [`packages/strassen-spectrum-dsi/test_strassen_spectrum_dsi_r5.py`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/test_strassen_spectrum_dsi_r5.py)
- [`packages/strassen-spectrum-dsi/verify_strassen_spectrum_dsi.py`](https://github.com/Foundation-0/math0/blob/df559baf3167ea8a11d01676673445474a88f3d9/packages/strassen-spectrum-dsi/verify_strassen_spectrum_dsi.py)

---

## Exact Boltzmann 2-block Markov lumpability, polymatroid fibring and formal axiom-firewall certificates (212 pure-Init Lean 4.36.0 theorems)

- **Slug:** `boltzmann-lumpability-metashield`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T09:10:36Z`
- **Author date (UTC):** `2026-12-01T09:10:36Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T09:10:36Z`
- **Originating commit:** [`6b1347dd72201e31c724f8684cba6c341bae793b`](https://github.com/Foundation-0/formal-claims-audit/commit/6b1347dd72201e31c724f8684cba6c341bae793b)
- **Preservation tag:** [`preserve/ground0/boltzmann-lumpability-metashield`](https://github.com/Foundation-0/formal-claims-audit/releases/tag/preserve/ground0/boltzmann-lumpability-metashield)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/formal-claims-audit`](https://github.com/Foundation-0/formal-claims-audit) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 212

**Discovery.** Pure-Init formalization of exact two-block Markov lumpability conditions and their Boltzmann entropy accounting, a Harder-Narasimhan polygon construction with its slope filtration properties, and a meta-observer shield: formal axiom-firewall certificates that reject self-assumption, explicit False premises, duplicate premises and related degenerate proof obligations.

**Verification.** Lean 4.36.0 pure Init (no Mathlib; lake-manifest.json lists no packages); lake build RC=0, 16 jobs, 0 warnings, 0 errors. VerifyAxioms.lean RC=0 printing 212/212 public theorems: 158 [propext, Quot.sound], 28 [propext], 26 axiom-free; 0 outside [propext, Quot.sound]. Python verifier and test suite give identical output (OK: 12 test groups passed) under all three isolated modes. AST mutation of the verifier with no mutant cap: 151/151 mutants killed (100%), 0 survivors, null mutant passes. The self-contained must-fail suite feeds domain-valid failing inputs to the real exported checkers and requires exact refusal codes for all 30 refusals. Squash-merged to main as 6b1347dd72201e31c724f8684cba6c341bae793b at 2026-12-01T09:10:38Z after an approving review; all CI checks green on the audited pull-request head.

**Law-4 novelty and scope.** N1. Markov chain lumpability, Boltzmann entropy, Harder-Narasimhan filtrations and polymatroid identities are classical prior art. The contribution is an exact finite-state constructive formalization plus a machine-checked axiom-firewall that refuses degenerate proof obligations, with every refusal guard mutation-killed. Scope is finite exact rational arithmetic; the bundle cites no external repository, commit or file as verified, and makes no claim about continuous-time or infinite-state dynamics. No N2 claim is made.

**Key files at the originating commit.**

- [`packages/boltzmann-lumpability-metashield/ATTRIBUTION.md`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/ATTRIBUTION.md)
- [`packages/boltzmann-lumpability-metashield/BoltzmannLumpability.lean`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/BoltzmannLumpability.lean)
- [`packages/boltzmann-lumpability-metashield/HarderNarasimhanPolygon.lean`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/HarderNarasimhanPolygon.lean)
- [`packages/boltzmann-lumpability-metashield/LICENSE`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/LICENSE)
- [`packages/boltzmann-lumpability-metashield/MetaObserverShield.lean`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/MetaObserverShield.lean)
- [`packages/boltzmann-lumpability-metashield/RatQ.lean`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/RatQ.lean)
- [`packages/boltzmann-lumpability-metashield/VERIFICATION_RECEIPT.md`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/VERIFICATION_RECEIPT.md)
- [`packages/boltzmann-lumpability-metashield/VerifyAxioms.lean`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/VerifyAxioms.lean)
- [`packages/boltzmann-lumpability-metashield/lake-manifest.json`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/lake-manifest.json)
- [`packages/boltzmann-lumpability-metashield/lakefile.toml`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/lakefile.toml)
- [`packages/boltzmann-lumpability-metashield/lean-toolchain`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/lean-toolchain)
- [`packages/boltzmann-lumpability-metashield/test_boltzmann_hn_shield_r5.py`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/test_boltzmann_hn_shield_r5.py)
- [`packages/boltzmann-lumpability-metashield/verify_boltzmann_hn_shield.py`](https://github.com/Foundation-0/formal-claims-audit/blob/6b1347dd72201e31c724f8684cba6c341bae793b/packages/boltzmann-lumpability-metashield/verify_boltzmann_hn_shield.py)

---


## Pure-Init neural DAG cumulant sign laws, bilinear gated curl and gauge obstructions (191 pure-Init Lean 4.36.0 declarations)

- **Slug:** `transverse-dag-smooth-theory`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-02T16:09:06Z`
- **Author date (UTC):** `2026-12-02T16:09:06Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-02T16:09:06Z`
- **Originating commit:** [`0994c4c7fe93b0b28c472fd537c94f9ef9f7736c`](https://github.com/Foundation-0/continuum/commit/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c)
- **Preservation tag:** [`preserve/ground0/transverse-dag-smooth-theory`](https://github.com/Foundation-0/continuum/releases/tag/preserve/ground0/transverse-dag-smooth-theory)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/continuum`](https://github.com/Foundation-0/continuum) (public)
- **Publication state:** pending merge ([`Foundation-0/continuum#33`](https://github.com/Foundation-0/continuum/pull/33), ref `pull/33/head`)
- **Originating license (SPDX):** `MIT`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel
- **Theorems indexed:** 191

**Discovery.** Pure-Init formalization of algebraic neural-DAG invariants and gauge obstructions across four modules (FieldQ, DirectedDAGCumulant, BilinearCurl, GaugeObstructions): arbitrary-depth/width structural-induction proofs on recursive series-parallel neural DAGs (SPNeuralDAG) establishing series kappa_2 <= 0 versus parallel kappa_2 >= 0, strict series-vs-parallel separation, clone-splitting invariance, and a constructive acyclic FiniteDAG (-1, 0, +1) triple witness; arbitrary-dimension Fin n antisymmetric Jacobian curl (jacCurl) with exact algebraic directional-derivative and 2nd-difference cross-Hessian derivations for bilinear gated blocks (SwiGLU/GeGLU), collinearity collapse necessity, non-collinear hyperplane non-vanishing, and a 3D separating witness against tied zero-curl MLPs; plus exact clone-splitting, SwiGLU value-vs-gate rescaling, and projective/RMSNorm Euler radial annihilation obstructions.

**Verification.** Lean 4.36.0 pure Init (lake-manifest.json packages: []); lake build RC=0 with 0 errors and 0 warnings. VerifyAxioms.lean runs a live #print axioms audit across all 191 explicit source declarations: 151 axiom-free, 6 [propext], and 34 [propext, Quot.sound] (0 Classical.choice, 0 sorryAx, 0 compiler-trust axioms). Pinned at open pull-request head Foundation-0/continuum#33 (0994c4c7fe93b0b28c472fd537c94f9ef9f7736c); pending merge.

**Law-4 novelty and scope.** Tier N1 under Law 4 (honest novelty and mechanism-first prior art). Neural identifiability and bent-hyperplane theory (Rolnick & Kording 2020; Phuong & Lampert 2020; Carlini et al. 2020; Grigsby & Lindsey 2022/2023), single-block SwiGLU Hessian extraction (Shi & Fu 2026), scalar-loss HVP attribution (Zhang & Wang 2026), Transformer Wilson loops (Chang & Chang 2025), residual-stream Jacobian non-normality (Fernando & Guitchounts 2026), r=2 resistive LLM circuits (Chen et al. 2025; Jin et al. 2026), and wall-breaker-adelic-dtn are credited prior art. Honest boundary: scope is purely algebraic/constructive over finite Lists and recursive series-parallel DAGs with stipulated smooth derivative/quotient formulas; no general non-series-parallel DAG enumeration theorem or empirical LLM benchmark claim is made inside this formal package. No N2 claim.

**Key files at the originating commit.**

- [`packages/transverse-dag-theory/LICENSE`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/LICENSE)
- [`packages/transverse-dag-theory/README.md`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/README.md)
- [`packages/transverse-dag-theory/TransverseDAG.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/TransverseDAG.lean)
- [`packages/transverse-dag-theory/TransverseDAG/BilinearCurl.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/TransverseDAG/BilinearCurl.lean)
- [`packages/transverse-dag-theory/TransverseDAG/DirectedDAGCumulant.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/TransverseDAG/DirectedDAGCumulant.lean)
- [`packages/transverse-dag-theory/TransverseDAG/FieldQ.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/TransverseDAG/FieldQ.lean)
- [`packages/transverse-dag-theory/TransverseDAG/GaugeObstructions.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/TransverseDAG/GaugeObstructions.lean)
- [`packages/transverse-dag-theory/VerifyAxioms.lean`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/VerifyAxioms.lean)
- [`packages/transverse-dag-theory/lake-manifest.json`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/lake-manifest.json)
- [`packages/transverse-dag-theory/lakefile.toml`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/lakefile.toml)
- [`packages/transverse-dag-theory/lean-toolchain`](https://github.com/Foundation-0/continuum/blob/0994c4c7fe93b0b28c472fd537c94f9ef9f7736c/packages/transverse-dag-theory/lean-toolchain)

---
Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
