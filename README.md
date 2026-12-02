# Ground Zero

**A permanent, cryptographically anchored ledger of verified theorems, formal proofs, architectures and discoveries.**

Ground Zero hosts no research of its own. It indexes work that is already public, and pins every indexed result to the exact originating commit that first published it in the repository where that work actually lives. Each anchor is a full 40-character commit SHA with its original UTC timestamps, an annotated Git tag, a repository label and a commit comment - so a result can be found, cited and re-verified long after branches move.

## At a glance

| Measure | Count |
| --- | ---: |
| Verified public breakthroughs indexed | **86** |
| Pure-Init Lean 4.36.0 theorems indexed | **1,203** |
| Topic directories | 11 |
| Originating public repositories | 56 |
| Originating organizations | 6 |
| Annotated preservation tags | 78 created, 8 to be created (see below) |
| Novelty tiers | `N1` x 73, `N2` x 13 |

The 1,203 indexed theorems are kernel-checked in Lean 4.36.0 with **no Mathlib and no external Lean packages**: every declaration depends on at most `[propext, Quot.sound]`, with zero `sorryAx` and zero `Classical.choice`. They are distributed across five packages:

- **212** - [`boltzmann-lumpability-metashield`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/formal-claims-audit`
- **266** - [`kahler-schur-ptkrein`](04-kahler-geometry-bregman-and-pt-krein/README.md) in `Foundation-0/continuum`
- **203** - [`pi-packing-covering-dichotomy`](01-pi-base-polytopes-and-lattices/README.md) in `Foundation-0/continuum`
- **230** - [`schur-steklov-galois`](03-steklov-schur-and-spectral-galois-descent/README.md) in `Foundation-0/continuum`
- **292** - [`strassen-spectrum-dsi`](05-strassen-tensors-open-systems-and-lumpability/README.md) in `Foundation-0/math0`

### Publication state of the theorem packages

All five theorem packages are **squash-merged to `main`** in their originating repositories, each landing as one clean commit after an approving review and green CI. Every package is anchored at its merged `main` commit, whose package tree is byte-identical to the audited pull-request head. The audited heads remain reachable at `refs/pull/<n>/head` in each repository; the first four keep their original anchor comments there, while the `pi-packing-covering-dichotomy` anchor comment sits on its merged commit. 81 of the 86 entries are published on their repository's `main` branch; the other 5 are pinned at the head of an open pull request and are marked pending.

| Package | Pull request | Merged main commit |
| --- | --- | --- |
| `boltzmann-lumpability-metashield` | [Foundation-0/formal-claims-audit#21](https://github.com/Foundation-0/formal-claims-audit/pull/21) | [`6b1347dd72201e31c724f8684cba6c341bae793b`](https://github.com/Foundation-0/formal-claims-audit/commit/6b1347dd72201e31c724f8684cba6c341bae793b) |
| `kahler-schur-ptkrein` | [Foundation-0/continuum#31](https://github.com/Foundation-0/continuum/pull/31) | [`43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd`](https://github.com/Foundation-0/continuum/commit/43f4e0a8e83d2ccb0096b3efd0e8438bacec78dd) |
| `pi-packing-covering-dichotomy` | [Foundation-0/continuum#32](https://github.com/Foundation-0/continuum/pull/32) | [`d02c95b9885e0f3af26aae043f353433c181da2f`](https://github.com/Foundation-0/continuum/commit/d02c95b9885e0f3af26aae043f353433c181da2f) |
| `schur-steklov-galois` | [Foundation-0/continuum#30](https://github.com/Foundation-0/continuum/pull/30) | [`d12fcf82f43f3469941b46ed742c32fb6355cc4a`](https://github.com/Foundation-0/continuum/commit/d12fcf82f43f3469941b46ed742c32fb6355cc4a) |
| `strassen-spectrum-dsi` | [Foundation-0/math0#74](https://github.com/Foundation-0/math0/pull/74) | [`df559baf3167ea8a11d01676673445474a88f3d9`](https://github.com/Foundation-0/math0/commit/df559baf3167ea8a11d01676673445474a88f3d9) |

Each merge was a squash, so the annotated `preserve/ground0/<slug>` tags pin the merged `main` commits recorded above. The first four tags were re-pointed once from the audited pull-request head; the `pi-packing-covering-dichotomy` tag was created directly on its merged commit. The audited heads stay reachable through GitHub's pull-request refs, so both the audited artifact and its published form are permanently recoverable.

### Entries registered on 2 December 2026, anchors still to be created

8 entries were added on 2 December 2026 from a reading of every public Foundation-0 repository. Their Layer 1 and Layer 4 records are complete: full commit SHA, UTC timestamps, key-file permalinks, manifest and checksums. Their Layer 2 and Layer 3 anchors do not exist yet: the annotated tag `preserve/ground0/<slug>`, the `preservation-critical` label on four repositories new to this ledger, and the `PRESERVATION ANCHOR` commit comment. Those are writes to the originating repositories and are made when the registration is approved. Until then the tag links for these entries do not resolve.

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
| [`01-pi-base-polytopes-and-lattices`](01-pi-base-polytopes-and-lattices/README.md)<br>**Pi-Base Polytopes and Lattices** | Exact packing, rigidity and access-geometry results for polytopes, contact frameworks and lattice constructions, each pinned to a replayable certificate. | 8 | 203 |
| [`02-continuum-foundations-and-constructive-limits`](02-continuum-foundations-and-constructive-limits/README.md)<br>**Continuum Foundations and Constructive Limits** | Foundational continuum results and their constructive limits: invariant tables, shadow dualities, curvature-triad crossovers and exact positive-definiteness certificates. | 5 | - |
| [`03-steklov-schur-and-spectral-galois-descent`](03-steklov-schur-and-spectral-galois-descent/README.md)<br>**Steklov-Schur and Spectral Galois Descent** | Steklov and Schur-complement analysis, spectral inertia envelopes, and the algebraic Galois-descent classification of odd-harmonic coupling rings. | 7 | 230 |
| [`04-kahler-geometry-bregman-and-pt-krein`](04-kahler-geometry-bregman-and-pt-krein/README.md)<br>**Kahler Geometry, Bregman and PT-Krein** | Kahler and Bregman geometry, exact Hermitian positivity certificates, and PT-symmetric Krein-space phase structure. | 2 | 266 |
| [`05-strassen-tensors-open-systems-and-lumpability`](05-strassen-tensors-open-systems-and-lumpability/README.md)<br>**Strassen Tensors, Open Systems and Lumpability** | Tensor and asymptotic-spectrum certificates, open-system and lumpability obstructions, recurrent loop dynamics, and exact weight-space invariants. | 5 | 504 |
| [`06-combinatorics-quotient-lp-and-formal-mathematics`](06-combinatorics-quotient-lp-and-formal-mathematics/README.md)<br>**Combinatorics, Quotient LP and Formal Mathematics** | Certified combinatorial bounds, quotient and Delsarte linear programs, code bounds, and kernel-checked formal mathematics corpora. | 16 | - |
| [`07-hyperspheric-geometry-and-quantization`](07-hyperspheric-geometry-and-quantization/README.md)<br>**Hyperspheric Geometry and Quantization** | Spherical and hyperspherical equilibrium geometry, charge certification, lattice quantization and rotation parameterizations. | 6 | - |
| [`08-inference-kernels-and-silicon-architectures`](08-inference-kernels-and-silicon-architectures/README.md)<br>**Inference Kernels and Silicon Architectures** | Measured inference kernels, quantized model releases, verified compilers and the silicon and telemetry constraints that bound them. | 11 | - |
| [`09-verification-epistemology-and-audit-methods`](09-verification-epistemology-and-audit-methods/README.md)<br>**Verification Epistemology and Audit Methods** | The verification method itself: claim ledgers, adversarial audit protocols, certificate compilers and honest novelty accounting. | 11 | - |
| [`10-historical-mathematics-and-heritage-bridges`](10-historical-mathematics-and-heritage-bridges/README.md)<br>**Historical Mathematics and Heritage Bridges** | Exact structural reconstructions of historical mathematics and classical heritage operator traditions, treated as mathematics rather than as attribution claims. | 2 | - |
| [`11-bio-digital-swarms-and-collaborative-fabrics`](11-bio-digital-swarms-and-collaborative-fabrics/README.md)<br>**Bio-Digital Swarms and Collaborative Fabrics** | Biological and bio-hybrid measurement, identifiability proofs, structural engineering certificates, and the agent and collaboration substrates that carry the work. | 13 | - |

## The 4-layer Commit Preservation Protocol

Every entry is protected by four independent layers. Losing any one of them still leaves the result recoverable from the other three.

**Layer 1 - The immutable originating commit.** Each entry records the full 40-character SHA of the commit that first published the result, together with its author and committer timestamps in ISO-8601 UTC. All permalinks resolve against that SHA, never against a moving branch name.

**Layer 2 - The annotated preservation tag.** A Git tag object `preserve/ground0/<slug>` is created through the GitHub Git Data API and pointed at that exact commit. Being annotated, it carries its own message, tagger and date, and it keeps the commit reachable even if every branch that contained it is deleted or rewritten.

**Layer 3 - Repository-level signalling.** Every originating repository carries the `preservation-critical` label (`#B60205`), and every originating commit carries a `PRESERVATION ANCHOR` comment naming this ledger and the tags that depend on it. A maintainer rewriting history sees the warning at the point of action.

**Layer 4 - This ledger, content-addressed.** `PROVENANCE_MANIFEST.json` and the per-topic `PROVENANCE.json` files hold the machine-readable record; `SHA256SUMS` fixes the bytes of every tracked file; and `scripts/verify_ground0.py` re-checks the whole structure deterministically in CI. Any drift - a changed timestamp, a truncated SHA, a broken parity - fails the build.

See [`PRESERVATION_POLICY.md`](PRESERVATION_POLICY.md) for the full policy and the reasons originating commits must never be squashed, rewritten or pruned.

## Reading the record

- [`INDEX.md`](INDEX.md) - master chronological and topical index.
- [`PROVENANCE_MANIFEST.json`](PROVENANCE_MANIFEST.json) - canonical sorted union of all 86 entries.
- `<topic>/PROVENANCE.json` - per-topic machine-readable metadata.
- `<topic>/README.md` - per-result narrative, verification detail and key-file permalinks.

### Oracle badges

| Badge | Meaning |
| --- | --- |
| `C11` | compiled and executed C11 reference implementation (4 entries) |
| `CUDA` | measured on GPU hardware (5 entries) |
| `Lean4` | machine-checked by the Lean kernel (27 entries) |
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

The five theorem packages ship their own `LICENSE` inside the package directory, and the first four also ship an `ATTRIBUTION.md`; those files, pinned at the originating commit, govern the packages.

## Verification

```bash
python3 -I -B scripts/verify_ground0.py
sha256sum -c SHA256SUMS
```

The verifier is stdlib-only, contains no bare `assert`, and emits byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error`. It checks topic structure, ISO-8601 UTC timestamps, 40-character hex SHAs, tag and permalink consistency, manifest/topic parity, checksum parity, and that every referenced GitHub repository appears in the vetted public allowlist. Both commands run on every push and pull request.
