# Combinatorics, Quotient LP and Formal Mathematics

> Topic `06-combinatorics-quotient-lp-and-formal-mathematics` of [Ground Zero](https://github.com/Foundation-0/ground0). 16 verified public entries.

Certified combinatorial bounds, quotient and Delsarte linear programs, code bounds, and kernel-checked formal mathematics corpora.

Every result below is published in its own originating public repository. Ground Zero stores no copy of the research; it records the exact commit that first published it and the preservation tag that pins that commit permanently.

## Contents

| # | Result | First published (UTC) | Tier | Oracle |
| ---: | --- | --- | --- | --- |
| 1 | [153 kernel-checked Lean results consolidating OEIS and formal-conjectures](#math0-lean-oeis-corpus) | `2026-10-17T14:54:22Z` | `N1` | `Lean4` |
| 2 | [Certified minimum-distance bounds for GF(7)/GF(9) linear codes](#gfq-code-bounds) | `2026-10-25T05:24:15Z` | `N1` | `exact-Q` |
| 3 | [Finite certificates for eleven published array recurrences](#finite-state-recurrence-proofs) | `2026-10-25T05:26:50Z` | `N1` | `exact-Q` |
| 4 | [RFC 3339 date-time parser proved against specification](#proven-commons-rfc3339-verified) | `2026-10-25T09:02:40Z` | `N1` | `Lean4` |
| 5 | [UTF-8 validator proved against its written specification](#proven-commons-utf8-verified) | `2026-10-25T14:50:21Z` | `N1` | `Lean4` |
| 6 | [Proven Commons Lean anthology audit](#proven-commons-anthology) | `2026-10-26T16:05:28Z` | `N1` | `Lean4` |
| 7 | [Domain-general formal-systems verified-bar MCP server](#soko-verified-mcp) | `2026-11-11T23:01:46Z` | `N1` | `C11` |
| 8 | [Delsarte upper bounds across the open GF(7), GF(8) and GF(9) code-table entries](#gfq-delsarte-table-scan) (pending merge) | `2026-11-15T09:54:19Z` | `N1` | `exact-Q` |
| 9 | [Finite certificates for 211 more OEIS array recurrences, and a square-law theorem](#finite-state-oeis-recurrence-sweep) (pending merge) | `2026-11-15T10:07:02Z` | `N1` | `exact-Q` |
| 10 | [Certified quotient-LP and monotone-deficit synthesizer](#quotient-lp-duality) | `2026-11-19T21:25:34Z` | `N2` | `exact-Q` |
| 11 | [Exact permutation-sum certificates through n=20](#permutation-sums-certificates) | `2026-11-20T11:25:04Z` | `N1` | `exact-Q` |
| 12 | [Exact Farkas-Delsarte Krawtchouk LP benchmark](#exact-farkas-delsarte-bench) | `2026-11-26T14:13:00Z` | `N1` | `exact-Q` |
| 13 | [Sharp time-cut duality threshold N_min=18](#timecut-duality-threshold) | `2026-11-26T14:57:32Z` | `N2` | `Lean4` |
| 14 | [Sub-million affine AG(4,q) Z-polynomial log-concavity counterexamples](#math0-ag4q-z-polynomial-counterexamples) | `2026-11-27T03:55:13Z` | `N2` | `Lean4` |
| 15 | [Minimal P4-blowup spectral refuters and chromatic log-concavity failures](#math0-spectral-combinatorial-witnesses) | `2026-11-28T20:30:25Z` | `N2` | `exact-Q` |
| 16 | [Formal open-problem atlas with axiom verification](#formal-open-problem-atlas) | `2026-12-01T02:02:08Z` | `N1` | `Lean4` |

---

## 153 kernel-checked Lean results consolidating OEIS and formal-conjectures

- **Slug:** `math0-lean-oeis-corpus`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-17T14:54:22Z`
- **Author date (UTC):** `2026-10-17T14:54:22Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-17T14:54:22Z`
- **Originating commit:** [`626fb5c71ed6ddef81ed99b07cfdfaff92873ef2`](https://github.com/Foundation-0/math0/commit/626fb5c71ed6ddef81ed99b07cfdfaff92873ef2)
- **Preservation tag:** [`preserve/ground0/math0-lean-oeis-corpus`](https://github.com/Foundation-0/math0/releases/tag/preserve/ground0/math0-lean-oeis-corpus)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/math0`](https://github.com/Foundation-0/math0) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Consolidates 153 Lean-kernel-checked results: 74 conjectures settled, 55 first formal proofs, 17 independent formal proofs and 7 misformalizations found, each against a frozen statement. Verified by the Lean kernel with an independent difficulty assessor per result.

**Verification.** Consolidates 153 Lean-kernel-checked results: 74 conjectures settled, 55 first formal proofs, 17 independent formal proofs and 7 misformalizations found, each against a frozen statement. Verified by the Lean kernel with an independent difficulty assessor per result.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`lean/Math0.lean`](https://github.com/Foundation-0/math0/blob/626fb5c71ed6ddef81ed99b07cfdfaff92873ef2/lean/Math0.lean)

---

## Certified minimum-distance bounds for GF(7)/GF(9) linear codes

- **Slug:** `gfq-code-bounds`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-25T05:24:15Z`
- **Author date (UTC):** `2026-10-25T05:24:15Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-25T05:24:15Z`
- **Originating commit:** [`4ca1e192f3f388a51b3a2a1e5e621f24d272ec8d`](https://github.com/Foundation-0/gfq-codes/commit/4ca1e192f3f388a51b3a2a1e5e621f24d272ec8d)
- **Preservation tag:** [`preserve/ground0/gfq-code-bounds`](https://github.com/Foundation-0/gfq-codes/releases/tag/preserve/ground0/gfq-code-bounds)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/gfq-codes`](https://github.com/Foundation-0/gfq-codes) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Certifies minimum-distance bounds for open entries in the best-known linear-code tables over GF(7) and GF(9), each with a replayable PROOF.md and recomputable generator matrices. Verified by exact finite-field arithmetic and independent certificate replay.

**Verification.** Certifies minimum-distance bounds for open entries in the best-known linear-code tables over GF(7) and GF(9), each with a replayable PROOF.md and recomputable generator matrices. Verified by exact finite-field arithmetic and independent certificate replay.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`results/gf7-upper-bounds/PROOF.md`](https://github.com/Foundation-0/gfq-codes/blob/4ca1e192f3f388a51b3a2a1e5e621f24d272ec8d/results/gf7-upper-bounds/PROOF.md)
- [`results/gf7-upper-bounds/certificate.json`](https://github.com/Foundation-0/gfq-codes/blob/4ca1e192f3f388a51b3a2a1e5e621f24d272ec8d/results/gf7-upper-bounds/certificate.json)
- [`results/gf7-upper-bounds/sources.json`](https://github.com/Foundation-0/gfq-codes/blob/4ca1e192f3f388a51b3a2a1e5e621f24d272ec8d/results/gf7-upper-bounds/sources.json)

---

## Finite certificates for eleven published array recurrences

- **Slug:** `finite-state-recurrence-proofs`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-25T05:26:50Z`
- **Author date (UTC):** `2026-10-25T05:26:50Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-25T05:26:50Z`
- **Originating commit:** [`f9e541ef056413e965271bd471e19b76e8f30627`](https://github.com/Foundation-0/finite-state-proofs/commit/f9e541ef056413e965271bd471e19b76e8f30627)
- **Preservation tag:** [`preserve/ground0/finite-state-recurrence-proofs`](https://github.com/Foundation-0/finite-state-proofs/releases/tag/preserve/ground0/finite-state-recurrence-proofs)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/finite-state-proofs`](https://github.com/Foundation-0/finite-state-proofs) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Supplies finite certificates for eleven published recurrences counting binary rectangular arrays with exactly/at most one occupied horizontal or antidiagonal edge, widths 2-7. Verified by exact integer code and small exhaustive enumeration; proofs of existing formulas, not new sequences.

**Verification.** Supplies finite certificates for eleven published recurrences counting binary rectangular arrays with exactly/at most one occupied horizontal or antidiagonal edge, widths 2-7. Verified by exact integer code and small exhaustive enumeration; proofs of existing formulas, not new sequences.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`PROOF.md`](https://github.com/Foundation-0/finite-state-proofs/blob/f9e541ef056413e965271bd471e19b76e8f30627/PROOF.md)

---

## RFC 3339 date-time parser proved against specification

- **Slug:** `proven-commons-rfc3339-verified`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-25T09:02:40Z`
- **Author date (UTC):** `2026-10-25T09:02:40Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-25T09:02:40Z`
- **Originating commit:** [`9a5bfe81b6bf6595801e8625f4e5982a37e0dc2d`](https://github.com/Proven-Commons/rfc/commit/9a5bfe81b6bf6595801e8625f4e5982a37e0dc2d)
- **Preservation tag:** [`preserve/ground0/proven-commons-rfc3339-verified`](https://github.com/Proven-Commons/rfc/releases/tag/preserve/ground0/proven-commons-rfc3339-verified)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Proven-Commons/rfc`](https://github.com/Proven-Commons/rfc) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Rewrites the RFC 3339 date-time parser in Lean with 252 theorems and 32/32 named specification proofs. Verified by kernel-checked proofs and CI replay.

**Verification.** Rewrites the RFC 3339 date-time parser in Lean with 252 theorems and 32/32 named specification proofs. Verified by kernel-checked proofs and CI replay.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`Main.lean`](https://github.com/Proven-Commons/rfc/blob/9a5bfe81b6bf6595801e8625f4e5982a37e0dc2d/Main.lean)

---

## UTF-8 validator proved against its written specification

- **Slug:** `proven-commons-utf8-verified`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-25T14:50:21Z`
- **Author date (UTC):** `2026-10-25T14:50:21Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-25T14:50:21Z`
- **Originating commit:** [`b78b71a885b8e108b4b969d40e81d528df393e51`](https://github.com/Proven-Commons/utf/commit/b78b71a885b8e108b4b969d40e81d528df393e51)
- **Preservation tag:** [`preserve/ground0/proven-commons-utf8-verified`](https://github.com/Proven-Commons/utf/releases/tag/preserve/ground0/proven-commons-utf8-verified)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Proven-Commons/utf`](https://github.com/Proven-Commons/utf) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Rewrites UTF-8 validation in Lean and proves the code follows its written specification (35/35 named spec theorems). Verified by kernel-checked proofs and CI replay under the Proven Commons verified bar.

**Verification.** Rewrites UTF-8 validation in Lean and proves the code follows its written specification (35/35 named spec theorems). Verified by kernel-checked proofs and CI replay under the Proven Commons verified bar.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`Main.lean`](https://github.com/Proven-Commons/utf/blob/b78b71a885b8e108b4b969d40e81d528df393e51/Main.lean)
- [`Utf8.lean`](https://github.com/Proven-Commons/utf/blob/b78b71a885b8e108b4b969d40e81d528df393e51/Utf8.lean)

---

## Proven Commons Lean anthology audit

- **Slug:** `proven-commons-anthology`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-10-26T16:05:28Z`
- **Author date (UTC):** `2026-10-26T16:05:28Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-10-26T16:05:28Z`
- **Originating commit:** [`3a2099c7cb78d7aaaca8ef1011c2aec326ae2233`](https://github.com/Foundation-0/proven-commons/commit/3a2099c7cb78d7aaaca8ef1011c2aec326ae2233)
- **Preservation tag:** [`preserve/ground0/proven-commons-anthology`](https://github.com/Foundation-0/proven-commons/releases/tag/preserve/ground0/proven-commons-anthology)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/proven-commons`](https://github.com/Foundation-0/proven-commons) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Collects Lean builds of 18 Proven-Commons protocol/codec packages with 1,200+ kernel-checked theorems and zero sorry, recording proved/named specification ratios. Verified by a whole-anthology audit.json and per-package Lean builds.

**Verification.** Collects Lean builds of 18 Proven-Commons protocol/codec packages with 1,200+ kernel-checked theorems and zero sorry, recording proved/named specification ratios. Verified by a whole-anthology audit.json and per-package Lean builds.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`Anthology.lean`](https://github.com/Foundation-0/proven-commons/blob/3a2099c7cb78d7aaaca8ef1011c2aec326ae2233/Anthology.lean)

---

## Domain-general formal-systems verified-bar MCP server

- **Slug:** `soko-verified-mcp`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-11T23:01:46Z`
- **Author date (UTC):** `2026-11-11T23:01:46Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-11T23:01:46Z`
- **Originating commit:** [`bea6478d96973629d60cb38bd6cc77b92eff5da6`](https://github.com/ahrazzle/soko/commit/bea6478d96973629d60cb38bd6cc77b92eff5da6)
- **Preservation tag:** [`preserve/ground0/soko-verified-mcp`](https://github.com/ahrazzle/soko/releases/tag/preserve/ground0/soko-verified-mcp)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`ahrazzle/soko`](https://github.com/ahrazzle/soko) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `C11` - compiled and executed C11 reference implementation

**Discovery.** An MCP server and C++20 verification/search/prover toolkit implementing the Proven-Commons verified bar across arbitrary discrete state systems, certifying all 66 original PuzzleScript rooms. Verified by dated certificate evidence and trilogy corpus-parity replay.

**Verification.** An MCP server and C++20 verification/search/prover toolkit implementing the Proven-Commons verified bar across arbitrary discrete state systems, certifying all 66 original PuzzleScript rooms. Verified by dated certificate evidence and trilogy corpus-parity replay.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`README.md`](https://github.com/ahrazzle/soko/blob/bea6478d96973629d60cb38bd6cc77b92eff5da6/README.md)

---

## Delsarte upper bounds across the open GF(7), GF(8) and GF(9) code-table entries

- **Slug:** `gfq-delsarte-table-scan`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-15T09:54:19Z`
- **Author date (UTC):** `2026-11-15T09:54:19Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-15T09:54:19Z`
- **Originating commit:** [`7310a39ef5b010e0834999dd68049fe4e2099214`](https://github.com/Foundation-0/gfq-codes/commit/7310a39ef5b010e0834999dd68049fe4e2099214)
- **Preservation tag:** [`preserve/ground0/gfq-delsarte-table-scan`](https://github.com/Foundation-0/gfq-codes/releases/tag/preserve/ground0/gfq-delsarte-table-scan) (to be created when this registration is approved; see the overview)
- **Preservation label:** `preservation-critical` (`#B60205`) (applied with the tag)
- **Origin repository:** [`Foundation-0/gfq-codes`](https://github.com/Foundation-0/gfq-codes) (public)
- **Publication state:** pending: head of open pull request [Foundation-0/gfq-codes#19](https://github.com/Foundation-0/gfq-codes/pull/19), not merged
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** A scan in an open pull request runs the classical Delsarte linear-programming bound over the open entries of the GF(7), GF(8) and GF(9) tables of linear codes. It reports 94, 1,408 and 916 improved upper bounds, backed by 1,519 exact certificates, with three GF(9) entries settled. No code is constructed.

**Verification.** The pull request states that every certificate is accepted by five exact checkers and that the entry lists pass a bookkeeping check. It labels the scan a claimed research result with human review pending. Nothing has been sent to the table's maintainer, and it is not merged.

**Law-4 novelty and scope.** Tier N1 is the catalogue's floor tier, set at registration; no prior-art audit was made for this registration. The work is the head of an open pull request and is not merged. Scope is exactly the artifacts pinned at that commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`results/gf789-delsarte-table-scan/PROOF.md`](https://github.com/Foundation-0/gfq-codes/blob/7310a39ef5b010e0834999dd68049fe4e2099214/results/gf789-delsarte-table-scan/PROOF.md)
- [`results/gf789-delsarte-table-scan/certificate.json`](https://github.com/Foundation-0/gfq-codes/blob/7310a39ef5b010e0834999dd68049fe4e2099214/results/gf789-delsarte-table-scan/certificate.json)
- [`results/gf789-delsarte-table-scan/improved_cells.csv`](https://github.com/Foundation-0/gfq-codes/blob/7310a39ef5b010e0834999dd68049fe4e2099214/results/gf789-delsarte-table-scan/improved_cells.csv)
- [`results/gf789-delsarte-table-scan/summary.json`](https://github.com/Foundation-0/gfq-codes/blob/7310a39ef5b010e0834999dd68049fe4e2099214/results/gf789-delsarte-table-scan/summary.json)
- [`results/gf789-delsarte-table-scan/verify.py`](https://github.com/Foundation-0/gfq-codes/blob/7310a39ef5b010e0834999dd68049fe4e2099214/results/gf789-delsarte-table-scan/verify.py)

---

## Finite certificates for 211 more OEIS array recurrences, and a square-law theorem

- **Slug:** `finite-state-oeis-recurrence-sweep`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-15T10:07:02Z`
- **Author date (UTC):** `2026-11-15T10:07:02Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-15T10:07:02Z`
- **Originating commit:** [`dd810d4078e9b3969a9ed9c2abf272bbbbf69015`](https://github.com/Foundation-0/finite-state-proofs/commit/dd810d4078e9b3969a9ed9c2abf272bbbbf69015)
- **Preservation tag:** [`preserve/ground0/finite-state-oeis-recurrence-sweep`](https://github.com/Foundation-0/finite-state-proofs/releases/tag/preserve/ground0/finite-state-oeis-recurrence-sweep) (to be created when this registration is approved; see the overview)
- **Preservation label:** `preservation-critical` (`#B60205`) (applied with the tag)
- **Origin repository:** [`Foundation-0/finite-state-proofs`](https://github.com/Foundation-0/finite-state-proofs) (public)
- **Publication state:** pending: head of open pull request [Foundation-0/finite-state-proofs#5](https://github.com/Foundation-0/finite-state-proofs/pull/5), not merged
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** A pull request runs the repository's finite-certificate method over OEIS sequences A268622 to A270054: 211 certificates, of which 200 are new and 11 redo the main branch's own recurrences as controls, plus a square-law theorem with a written proof that brings the total to 238 computer-assisted proofs. These are proofs of existing empirical formulas, not new sequences.

**Verification.** Exact integer certificates checked by the repository's verifiers. The pull request also reports that the zero-vector test on the main branch is sufficient and not necessary. It states that independent human review is pending, and it is not merged.

**Law-4 novelty and scope.** Tier N1 is the catalogue's floor tier, set at registration; no prior-art audit was made for this registration. The work is the head of an open pull request and is not merged. Scope is exactly the artifacts pinned at that commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`FIRST-PASS-211.md`](https://github.com/Foundation-0/finite-state-proofs/blob/dd810d4078e9b3969a9ed9c2abf272bbbbf69015/FIRST-PASS-211.md)
- [`README.md`](https://github.com/Foundation-0/finite-state-proofs/blob/dd810d4078e9b3969a9ed9c2abf272bbbbf69015/README.md)
- [`SQUARE-LAW.md`](https://github.com/Foundation-0/finite-state-proofs/blob/dd810d4078e9b3969a9ed9c2abf272bbbbf69015/SQUARE-LAW.md)

---

## Certified quotient-LP and monotone-deficit synthesizer

- **Slug:** `quotient-lp-duality`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-19T21:25:34Z`
- **Author date (UTC):** `2026-11-19T21:25:34Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-19T21:39:11Z`
- **Originating commit:** [`689e82c6fa191b3349b556298a4be79e0855d9a8`](https://github.com/Foundation-0/quotient-lp-bounds/commit/689e82c6fa191b3349b556298a4be79e0855d9a8)
- **Preservation tag:** [`preserve/ground0/quotient-lp-duality`](https://github.com/Foundation-0/quotient-lp-bounds/releases/tag/preserve/ground0/quotient-lp-duality)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/quotient-lp-bounds`](https://github.com/Foundation-0/quotient-lp-bounds) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Synthesizes globally 1-step-consistent lower bounds on discrete transition systems via quotient-LP duality with zero duality gap on three instances (155, 717/2, 80) and 11 floor-rounding proofs. Verified by two independent pure-Fraction checkers with SHA256SUMS-pinned certificates.

**Verification.** Synthesizes globally 1-step-consistent lower bounds on discrete transition systems via quotient-LP duality with zero duality gap on three instances (155, 717/2, 80) and 11 floor-rounding proofs. Verified by two independent pure-Fraction checkers with SHA256SUMS-pinned certificates.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`PROOF.md`](https://github.com/Foundation-0/quotient-lp-bounds/blob/689e82c6fa191b3349b556298a4be79e0855d9a8/PROOF.md)
- [`verify.py`](https://github.com/Foundation-0/quotient-lp-bounds/blob/689e82c6fa191b3349b556298a4be79e0855d9a8/verify.py)
- [`verify_independent.py`](https://github.com/Foundation-0/quotient-lp-bounds/blob/689e82c6fa191b3349b556298a4be79e0855d9a8/verify_independent.py)

---

## Exact permutation-sum certificates through n=20

- **Slug:** `permutation-sums-certificates`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-20T11:25:04Z`
- **Author date (UTC):** `2026-11-20T11:25:04Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-20T11:25:04Z`
- **Originating commit:** [`0281b7db578fdb9255e6697f6dbf2d27a578d61a`](https://github.com/Foundation-0/permutation-sums/commit/0281b7db578fdb9255e6697f6dbf2d27a578d61a)
- **Preservation tag:** [`preserve/ground0/permutation-sums-certificates`](https://github.com/Foundation-0/permutation-sums/releases/tag/preserve/ground0/permutation-sums-certificates)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/permutation-sums`](https://github.com/Foundation-0/permutation-sums) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `NOASSERTION`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Recomputes derangement counts, menage numbers, three rook boards and a 3x3 rational unitary, exiting 0 only when the certificate matches. Verified by Python-stdlib replay under -O with a false-check test.

**Verification.** Recomputes derangement counts, menage numbers, three rook boards and a 3x3 rational unitary, exiting 0 only when the certificate matches. Verified by Python-stdlib replay under -O with a false-check test.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`PROOF.md`](https://github.com/Foundation-0/permutation-sums/blob/0281b7db578fdb9255e6697f6dbf2d27a578d61a/PROOF.md)
- [`results/certificate.json`](https://github.com/Foundation-0/permutation-sums/blob/0281b7db578fdb9255e6697f6dbf2d27a578d61a/results/certificate.json)
- [`verify.py`](https://github.com/Foundation-0/permutation-sums/blob/0281b7db578fdb9255e6697f6dbf2d27a578d61a/verify.py)

---

## Exact Farkas-Delsarte Krawtchouk LP benchmark

- **Slug:** `exact-farkas-delsarte-bench`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-26T14:13:00Z`
- **Author date (UTC):** `2026-11-26T14:13:00Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-26T21:15:36Z`
- **Originating commit:** [`a5245bd7f065553eda6e25fff73d46d922311e7b`](https://github.com/Foundation-0/quotient-lp-bounds/commit/a5245bd7f065553eda6e25fff73d46d922311e7b)
- **Preservation tag:** [`preserve/ground0/exact-farkas-delsarte-bench`](https://github.com/Foundation-0/quotient-lp-bounds/releases/tag/preserve/ground0/exact-farkas-delsarte-bench)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/quotient-lp-bounds`](https://github.com/Foundation-0/quotient-lp-bounds) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Benchmarks binary Delsarte Krawtchouk LPs (n,d)=(2m,m) for 16..40, an N=48 quotient LP (535/4) and a 355/113 four-node Farkas cone. Verified by AST-guarded pure Z/Q arithmetic with a pinned certificate SHA-256.

**Verification.** Benchmarks binary Delsarte Krawtchouk LPs (n,d)=(2m,m) for 16..40, an N=48 quotient LP (535/4) and a 355/113 four-node Farkas cone. Verified by AST-guarded pure Z/Q arithmetic with a pinned certificate SHA-256.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/exact_farkas_delsarte_bench/README.md`](https://github.com/Foundation-0/quotient-lp-bounds/blob/a5245bd7f065553eda6e25fff73d46d922311e7b/studies/exact_farkas_delsarte_bench/README.md)
- [`studies/exact_farkas_delsarte_bench/REPORT.md`](https://github.com/Foundation-0/quotient-lp-bounds/blob/a5245bd7f065553eda6e25fff73d46d922311e7b/studies/exact_farkas_delsarte_bench/REPORT.md)
- [`studies/exact_farkas_delsarte_bench/exact_farkas_delsarte_certificate.json`](https://github.com/Foundation-0/quotient-lp-bounds/blob/a5245bd7f065553eda6e25fff73d46d922311e7b/studies/exact_farkas_delsarte_bench/exact_farkas_delsarte_certificate.json)
- [`studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py`](https://github.com/Foundation-0/quotient-lp-bounds/blob/a5245bd7f065553eda6e25fff73d46d922311e7b/studies/exact_farkas_delsarte_bench/test_exact_farkas_delsarte_r5.py)
- [`studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py`](https://github.com/Foundation-0/quotient-lp-bounds/blob/a5245bd7f065553eda6e25fff73d46d922311e7b/studies/exact_farkas_delsarte_bench/verify_exact_farkas_delsarte.py)
- [`studies/exact_farkas_delsarte_bench/wallclock_benchmark_receipt.json`](https://github.com/Foundation-0/quotient-lp-bounds/blob/a5245bd7f065553eda6e25fff73d46d922311e7b/studies/exact_farkas_delsarte_bench/wallclock_benchmark_receipt.json)

---

## Sharp time-cut duality threshold N_min=18

- **Slug:** `timecut-duality-threshold`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-26T14:57:32Z`
- **Author date (UTC):** `2026-11-26T14:57:32Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-26T20:52:48Z`
- **Originating commit:** [`341cb8aa927765592450fa3a3678e9935945e3ae`](https://github.com/Foundation-0/quotient-lp-bounds/commit/341cb8aa927765592450fa3a3678e9935945e3ae)
- **Preservation tag:** [`preserve/ground0/timecut-duality-threshold`](https://github.com/Foundation-0/quotient-lp-bounds/releases/tag/preserve/ground0/timecut-duality-threshold)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/quotient-lp-bounds`](https://github.com/Foundation-0/quotient-lp-bounds) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `UNDECLARED`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Proves P_N=T_N for 2<=N<=17 with a sharp threshold N_min=18 (P_18=D_18=107/3>35, 71 crossing pairs) and an N=19 integer gap 38>37. Verified by 30 pure-Init Lean 4.36 theorems and a pure-Q simplex certificate.

**Verification.** Proves P_N=T_N for 2<=N<=17 with a sharp threshold N_min=18 (P_18=D_18=107/3>35, 71 crossing pairs) and an N=19 integer gap 38>37. Verified by 30 pure-Init Lean 4.36 theorems and a pure-Q simplex certificate.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`timecut_duality/README.md`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/README.md)
- [`timecut_duality/lean/AxiomAudit.lean`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/lean/AxiomAudit.lean)
- [`timecut_duality/lean/CleanRoomTimeCutDuality.lean`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/lean/CleanRoomTimeCutDuality.lean)
- [`timecut_duality/lean/lake-manifest.json`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/lean/lake-manifest.json)
- [`timecut_duality/lean/lakefile.toml`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/lean/lakefile.toml)
- [`timecut_duality/lean/lean-toolchain`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/lean/lean-toolchain)
- [`timecut_duality/test_timecut_duality_r5.py`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/test_timecut_duality_r5.py)
- [`timecut_duality/timecut_duality_certificate.json`](https://github.com/Foundation-0/quotient-lp-bounds/blob/341cb8aa927765592450fa3a3678e9935945e3ae/timecut_duality/timecut_duality_certificate.json)

---

## Sub-million affine AG(4,q) Z-polynomial log-concavity counterexamples

- **Slug:** `math0-ag4q-z-polynomial-counterexamples`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-27T03:55:13Z`
- **Author date (UTC):** `2026-11-27T03:55:13Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-27T03:55:13Z`
- **Originating commit:** [`7f380701a2d37548b9bc3ae4db55b049849ae355`](https://github.com/Foundation-0/math0/commit/7f380701a2d37548b9bc3ae4db55b049849ae355)
- **Preservation tag:** [`preserve/ground0/math0-ag4q-z-polynomial-counterexamples`](https://github.com/Foundation-0/math0/releases/tag/preserve/ground0/math0-ag4q-z-polynomial-counterexamples)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/math0`](https://github.com/Foundation-0/math0) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Disproves Proudfoot-Xu-Young Z-polynomial log-concavity down to |E|=782,242 via an explicit 651-spread parallelism of PG(3,25). Verified by pure Z/Q arithmetic and a 62-theorem pure-Init Lean 4.36 suite.

**Verification.** Disproves Proudfoot-Xu-Young Z-polynomial log-concavity down to |E|=782,242 via an explicit 651-spread parallelism of PG(3,25). Verified by pure Z/Q arithmetic and a 62-theorem pure-Init Lean 4.36 suite.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/affine-zpoly-counterexample/README.md`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/README.md)
- [`studies/affine-zpoly-counterexample/REPORT.md`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/REPORT.md)
- [`studies/affine-zpoly-counterexample/ZPolyCounterexample.lean`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/ZPolyCounterexample.lean)
- [`studies/affine-zpoly-counterexample/lake-manifest.json`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/lake-manifest.json)
- [`studies/affine-zpoly-counterexample/lakefile.toml`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/lakefile.toml)
- [`studies/affine-zpoly-counterexample/lean-toolchain`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/lean-toolchain)
- [`studies/affine-zpoly-counterexample/s161_z123_zpoly_certificate.json`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/s161_z123_zpoly_certificate.json)
- [`studies/affine-zpoly-counterexample/s161_z123_zpoly_oracle.py`](https://github.com/Foundation-0/math0/blob/7f380701a2d37548b9bc3ae4db55b049849ae355/studies/affine-zpoly-counterexample/s161_z123_zpoly_oracle.py)

---

## Minimal P4-blowup spectral refuters and chromatic log-concavity failures

- **Slug:** `math0-spectral-combinatorial-witnesses`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-11-28T20:30:25Z`
- **Author date (UTC):** `2026-11-28T20:30:25Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-11-28T20:30:25Z`
- **Originating commit:** [`58dfe2710f6a68ceed9642595564ab405cacd4f9`](https://github.com/Foundation-0/math0/commit/58dfe2710f6a68ceed9642595564ab405cacd4f9)
- **Preservation tag:** [`preserve/ground0/math0-spectral-combinatorial-witnesses`](https://github.com/Foundation-0/math0/releases/tag/preserve/ground0/math0-spectral-combinatorial-witnesses)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/math0`](https://github.com/Foundation-0/math0) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N2` &nbsp;|&nbsp; **Oracle:** `exact-Q` - exact rational / integer certificate, no floating point

**Discovery.** Constructs a minimal 102-vertex rank-4 lambda_2=17 refuter with 97/98-vertex asymmetric/symmetric minimals, a Vandermonde Fourier minor witness and 58/58 even-cycle chromatic log-concavity failures at 9/4. Verified by exact integer search and 12 pure-Init Lean 4.36 theorems.

**Verification.** Constructs a minimal 102-vertex rank-4 lambda_2=17 refuter with 97/98-vertex asymmetric/symmetric minimals, a Vandermonde Fourier minor witness and 58/58 even-cycle chromatic log-concavity failures at 9/4. Verified by exact integer search and 12 pure-Init Lean 4.36 theorems.

**Law-4 novelty and scope.** Tier N2 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/spectral-combinatorial-exact-witnesses/LuminaBenchPureInitCompanion.lean`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/LuminaBenchPureInitCompanion.lean)
- [`studies/spectral-combinatorial-exact-witnesses/README.md`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/README.md)
- [`studies/spectral-combinatorial-exact-witnesses/REPORT.md`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/REPORT.md)
- [`studies/spectral-combinatorial-exact-witnesses/lake-manifest.json`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/lake-manifest.json)
- [`studies/spectral-combinatorial-exact-witnesses/lakefile.toml`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/lakefile.toml)
- [`studies/spectral-combinatorial-exact-witnesses/lean-toolchain`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/lean-toolchain)
- [`studies/spectral-combinatorial-exact-witnesses/spectral_combinatorial_certificate.json`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/spectral_combinatorial_certificate.json)
- [`studies/spectral-combinatorial-exact-witnesses/spectral_combinatorial_oracles.py`](https://github.com/Foundation-0/math0/blob/58dfe2710f6a68ceed9642595564ab405cacd4f9/studies/spectral-combinatorial-exact-witnesses/spectral_combinatorial_oracles.py)

---

## Formal open-problem atlas with axiom verification

- **Slug:** `formal-open-problem-atlas`
- **Original Published Date & Time (ISO-8601 UTC):** `2026-12-01T02:02:08Z`
- **Author date (UTC):** `2026-12-01T02:02:08Z` &nbsp;|&nbsp; **Committer date (UTC):** `2026-12-01T02:02:08Z`
- **Originating commit:** [`4ae533e541440c2a7551d7a9cb44c7a08dc2c44b`](https://github.com/Foundation-0/cave-expedition/commit/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b)
- **Preservation tag:** [`preserve/ground0/formal-open-problem-atlas`](https://github.com/Foundation-0/cave-expedition/releases/tag/preserve/ground0/formal-open-problem-atlas)
- **Preservation label:** `preservation-critical` (`#B60205`)
- **Origin repository:** [`Foundation-0/cave-expedition`](https://github.com/Foundation-0/cave-expedition) (public)
- **Publication state:** published on `main`
- **Originating license (SPDX):** `Apache-2.0`
- **Novelty tier:** `N1` &nbsp;|&nbsp; **Oracle:** `Lean4` - machine-checked by the Lean kernel

**Discovery.** Builds a Lean atlas of open problems with a typed taxonomy, atlas graph and axiom-verification module. Verified by kernel-checked proofs and a standalone atlas verifier.

**Verification.** Builds a Lean atlas of open problems with a typed taxonomy, atlas graph and axiom-verification module. Verified by kernel-checked proofs and a standalone atlas verifier.

**Law-4 novelty and scope.** Tier N1 as assigned by the public provenance catalog under Law 4 (honest novelty and mechanism-first prior art). Scope is exactly the artifacts pinned at the originating commit; no claim is extended beyond them.

**Key files at the originating commit.**

- [`studies/formal-open-problem-atlas/README.md`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/README.md)
- [`studies/formal-open-problem-atlas/lean/.gitignore`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/.gitignore)
- [`studies/formal-open-problem-atlas/lean/FormalAtlas.lean`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/FormalAtlas.lean)
- [`studies/formal-open-problem-atlas/lean/FormalAtlas/AtlasGraph.lean`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/FormalAtlas/AtlasGraph.lean)
- [`studies/formal-open-problem-atlas/lean/FormalAtlas/AtlasTaxonomy.lean`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/FormalAtlas/AtlasTaxonomy.lean)
- [`studies/formal-open-problem-atlas/lean/FormalAtlas/Challenge.lean`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/FormalAtlas/Challenge.lean)
- [`studies/formal-open-problem-atlas/lean/VerifyAxioms.lean`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/VerifyAxioms.lean)
- [`studies/formal-open-problem-atlas/lean/lake-manifest.json`](https://github.com/Foundation-0/cave-expedition/blob/4ae533e541440c2a7551d7a9cb44c7a08dc2c44b/studies/formal-open-problem-atlas/lean/lake-manifest.json)

---


Machine-readable metadata for every entry above: [`PROVENANCE.json`](PROVENANCE.json).

Back to the [master index](../INDEX.md).
