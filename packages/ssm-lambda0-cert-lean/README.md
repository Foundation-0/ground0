<!-- SPDX-License-Identifier: Apache-2.0 -->
# Exact Reset Algebra (`λ = 0`) and Two-Hop Retrieval Boundary for State-Space Sequences (Pure-`Init` Lean `4.36.0`)

`SSMLambda0Cert.lean` formalises the exact affine monoid laws of reset state-space recurrence across document boundaries, certifying `101/101` public theorems with `[]` empty axioms in Pure-`Init` Lean `4.36.0`.

## What the Lean Kernel Certifies

- **Affine monoid decomposition & zero cross-talk:** `runDoc_affine`, `runCorpus_append`, `corpus_difference`, `runCorpus_zero_last`, `zero_cross_talk_perturbation`, `runCorpusVec_zero_last`, and `vec_zero_cross_talk` hold with zero spectral-radius assumptions when inter-document decay is reset (`λ = 0`).
- **Geometric tail & exponential distractor leakage vs. permutation invariance:** `two_hop_correction`, `three_hop_correction`, `explosive_leakage_two_pow` ($2^m \neq 0$ at $\lambda = 1$ vs. $0$ at $\lambda = 0$), `concrete_leakage_witness` ($4096$ vs. $0$ at $m = 12$), `cleanSum_perm` (`ListPerm`), and `canonical_top_k_prefix_invariance` contrasted with `unreset_not_perm_invariant`.
- **Two-hop erasure & bridge restoration:** `reset_kills_cross_doc_chain` proves exact erasure of cross-document two-hop chains under bare reset, while `bridgeNote_correct` and `summary_bridge_restores_chain` certify recovery under an explicit summary bridge token.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package ssm-lambda0-cert-lean --build
```
