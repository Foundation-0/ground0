<!-- SPDX-License-Identifier: Apache-2.0 -->
# Sequential Frame Commutation, Prefix-Glob Overlap, Acyclic Validator Failure, and CAS Epoch Guards (Pure-`Init` Lean `4.36.0`)

`DAGGuardCert.lean` certifies `118/118` public theorems with `[]` empty axioms in Pure-`Init` Lean `4.36.0` (`VerifyAxioms.lean` and `leanchecker --fresh`).

## What the Lean Kernel Certifies

- **Sequential state-dependent framing:** `FramedWorker` enforces genuine read-footprint invariance (`AgreeOn`) and write-footprint containment (`WritesWithin`); `framed_worker_sequential_commutation` and `execWave_permutation` prove sequential execution commutation across arbitrary `ListPerm` wave permutations when write footprints are disjoint.
- **Prefix-glob soundness & clean-room `PlanNode` validator defect:** `nonoverlap_exclusive`, `overlap_has_common_extension`, and `overlap_sequential_order_collision` establish sound and complete prefix overlap and shared-key divergence. `witness_naive_success_guarded_failure_collision` exhibits an explicit clean-room `PlanNode` witness accepted by `naiveValid` yet rejected by `guardedValid` with `prefixOverlap [0] [0] = true` and state-order divergence.
- **DAG acyclicity, control lattice, CAS epoch fencing, and scaling:** `pathPlus_irreflexive_of_rank`, `cycle3_has_no_topo_rank`, `steps_discrete_ivt`, `ctrl_merge_algebra`, `ctrlFold_permutation`, `resumeAt_correctness`, `concurrent_stale_head_rejected_no_lost_update`, `zombie_epoch_lt_rejected`, `retry_budget_ceiling`, `linear_scaling_8x_le_9x`, `quadratic_scaling_64x_gt_9x`, and the exact $O(n\log n)$ biconditional `nlogn_scaling_8x_le_9x_iff`.

## Scope Boundaries

- `PlanNode`, `naiveValid`, `guardedValid`, and `witnessPlan` are clean-room Lean definitions built independently under an AGPL-3.0 clean-room wall against `novaspivack/eos`; no external TypeScript source is copied, and no formal TypeScript-to-Lean semantic equivalence theorem is claimed.

## Verification

```bash
python3 -I -B ../../scripts/verify_lean_packages.py --package dag-guard-cert-lean --build
```
