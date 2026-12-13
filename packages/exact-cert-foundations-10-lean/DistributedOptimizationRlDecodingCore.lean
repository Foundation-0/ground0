-- SPDX-License-Identifier: Apache-2.0
import QuantizationRotationCodebookCore

/-!
# Sharding, policy optimization, contrastive scores and decoding

All fractions use integer numerators with explicit scales. Comparisons
of fractions are cleared at positive denominators. The finite return
keeps the terminal bootstrap. The exponential family uses a common
base on a logit lattice, so no real-valued primitives are required.
-/

namespace ExactCert10.Distributed

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem weak {x y : Int} (h : x < y) : x ≤ y :=
  ile_of_sub_nonneg (pos_nonneg (gap_pos h))

private theorem complement {x y : Int} (h : ¬ x ≤ y) : y ≤ x :=
  (ile_total x y).resolve_left h

private theorem sub_order {x y : Int} (h : x ≤ y) (a : Int) : a-y ≤ a-x := by
  apply ile_of_sub_nonneg
  have gap : a-x-(a-y) = y-x := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg,
      iadd_four_swap, iadd_neg_right, izero_add, iadd_comm]
    rfl
  rw [gap]
  exact isub_nonneg_of_le h

private theorem unscale_order {x y a : Int} (ha : 0 < a) (h : a*x ≤ a*y) : x ≤ y := by
  rcases ile_total x y with g|g
  · exact g
  have e := imul_cancel_ne_zero_af (pos_ne ha) (ile_antisymm h (imul_le_left (pos_nonneg ha) g))
  rw [e]
  exact ile_refl_af _

private theorem nneg_add {a b : Int} (h : 0 ≤ b) : a ≤ a+b := by
  have k := iadd_le_iadd_af (ile_refl_af a) h
  rw [iadd_zero] at k
  exact k

private theorem strict_add {a b : Int} (h : 0 < b) : a < a+b := by
  apply lt_of_gap
  rw [Int.sub_eq_add_neg, iadd_comm a, iadd_assoc, iadd_neg_right, iadd_zero]
  exact h

/-! ## Sharded training states

Each parameter has a two-byte model copy, two-byte gradient, four-byte
master, and two four-byte moments. For n ranks holding q parameters each,
n*q is the global parameter count. State sizes exclude transient buffers.
-/

def param (p : Int) := 2*p

def grad (p : Int) := 2*p

def master (p : Int) := 4*p

def moments (p : Int) := 8*p

def optim (p : Int) := master p + moments p

def replicated (p : Int) := param p + grad p + optim p

def stageOne (n q : Int) := param (n*q) + grad (n*q) + optim q

def stageTwo (n q : Int) := param (n*q) + grad q + optim q

def stageThree (q : Int) := param q + grad q + optim q

def remote (n q : Int) := (n - 1)*q

theorem optimizer_bytes (p : Int) :
    optim p = 12*p :=
  poly_eq_of_norm (values [p])
    (4*var 0 + (8*var 0))
    (12*var 0) rfl

theorem replica_bytes (n p : Int) :
    n*replicated p = 16*n*p :=
  poly_eq_of_norm (values [n, p])
    (var 0*(2*var 1 + (2*var 1) + (4*var 1 + (8*var 1))))
    (16*var 0*var 1) rfl

theorem stage_one_bytes (n q : Int) :
    stageOne n q = 4*(n*q) + (12*q) :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*var 1 + (8*var 1)))
    (4*(var 0*var 1) + (12*var 1)) rfl

theorem stage_two_bytes (n q : Int) :
    stageTwo n q = 2*(n*q) + (14*q) :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*var 1) + (4*var 1 + (8*var 1)))
    (2*(var 0*var 1) + (14*var 1)) rfl

theorem stage_three_bytes (q : Int) :
    stageThree q = 16*q :=
  poly_eq_of_norm (values [q])
    (2*var 0 + (2*var 0) + (4*var 0 + (8*var 0)))
    (16*var 0) rfl

theorem model_partition (n q : Int) :
    n*param q = param (n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*(2*var 1))
    (2*(var 0*var 1)) rfl

theorem gradient_partition (n q r : Int) :
    n*grad q + grad r = grad (n*q + r) :=
  poly_eq_of_norm (values [n, q, r])
    (var 0*(2*var 1) + (2*var 2))
    (2*(var 0*var 1 + var 2)) rfl

theorem master_partition (n q : Int) :
    n*master q = master (n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*(4*var 1))
    (4*(var 0*var 1)) rfl

theorem moments_partition (n q : Int) :
    n*moments q = moments (n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*(8*var 1))
    (8*(var 0*var 1)) rfl

theorem stage_one_aggregate (n q : Int) :
    n*stageOne n q = n*(4*(n*q)) + optim (n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*(2*(var 0*var 1) + (2*(var 0*var 1)) + (4*var 1 + (8*var 1))))
    (var 0*(4*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1)))) rfl

theorem stage_two_aggregate (n q : Int) :
    n*stageTwo n q = n*param (n*q) + (14*(n*q)) :=
  poly_eq_of_norm (values [n, q])
    (var 0*(2*(var 0*var 1) + (2*var 1) + (4*var 1 + (8*var 1))))
    (var 0*(2*(var 0*var 1)) + (14*(var 0*var 1))) rfl

theorem stage_three_aggregate (n q : Int) :
    n*stageThree q = replicated (n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*(2*var 1 + (2*var 1) + (4*var 1 + (8*var 1))))
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1)))) rfl

theorem local_and_remote (q n : Int) :
    q + remote n q = n*q :=
  poly_eq_of_norm (values [q, n])
    (var 0 + ((var 1 - 1)*var 0))
    (var 1*var 0) rfl

theorem optimizer_saving (n q : Int) :
    replicated (n*q) - stageOne n q = optim (remote n q) :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1))) - (2*(var 0*var 1) +
      (2*(var 0*var 1)) + (4*var 1 + (8*var 1))))
    (4*((var 0 - 1)*var 1) + (8*((var 0 - 1)*var 1))) rfl

theorem gradient_saving (n q : Int) :
    stageOne n q - stageTwo n q = grad (remote n q) :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*var 1 + (8*var 1)) - (2*(var 0*var 1) + (2*var 1) + (4*var
      1 + (8*var 1))))
    (2*((var 0 - 1)*var 1)) rfl

theorem parameter_saving (n q : Int) :
    stageTwo n q - stageThree q = param (remote n q) :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*var 1) + (4*var 1 + (8*var 1)) - (2*var 1 + (2*var 1) + (4*var 1 + (8*var
      1))))
    (2*((var 0 - 1)*var 1)) rfl

theorem total_saving (n q : Int) :
    replicated (n*q) - stageThree q = (n - 1)*stageThree q :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1))) - (2*var 1 + (2*var 1)
      + (4*var 1 + (8*var 1))))
    ((var 0 - 1)*(2*var 1 + (2*var 1) + (4*var 1 + (8*var 1)))) rfl

theorem midpoint_memory (n q : Int) :
    stageOne n q + stageThree q = 2*stageTwo n q :=
  poly_eq_of_norm (values [n, q])
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*var 1 + (8*var 1)) + (2*var 1 + (2*var 1) + (4*var 1 +
      (8*var 1))))
    (2*(2*(var 0*var 1) + (2*var 1) + (4*var 1 + (8*var 1)))) rfl

theorem optimizer_share (n q : Int) :
    4*(replicated (n*q) - stageOne n q) = 3*(replicated (n*q) - stageThree q) :=
  poly_eq_of_norm (values [n, q])
    (4*(2*(var 0*var 1) + (2*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1))) - (2*(var 0*var 1) +
      (2*(var 0*var 1)) + (4*var 1 + (8*var 1)))))
    (3*(2*(var 0*var 1) + (2*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1))) - (2*var 1 + (2*var
      1) + (4*var 1 + (8*var 1))))) rfl

theorem single_rank_one (q : Int) :
    stageOne 1 q = replicated q :=
  poly_eq_of_norm (values [q])
    (2*(1*var 0) + (2*(1*var 0)) + (4*var 0 + (8*var 0)))
    (2*var 0 + (2*var 0) + (4*var 0 + (8*var 0))) rfl

theorem single_rank_two (q : Int) :
    stageTwo 1 q = replicated q :=
  poly_eq_of_norm (values [q])
    (2*(1*var 0) + (2*var 0) + (4*var 0 + (8*var 0)))
    (2*var 0 + (2*var 0) + (4*var 0 + (8*var 0))) rfl

theorem shard_unique {q r n : Int} (hn : 0 < n) (h : n*q = n*r) : q = r :=
  imul_cancel_ne_zero_af (pos_ne hn) h

theorem remote_positive {n q : Int} (hn : 1 < n) (hq : 0 < q) : 0 < remote n q :=
  imul_pos_af (gap_pos hn) hq

theorem stage_one_strict {n q : Int} (hn : 1 < n) (hq : 0 < q) :
    stageOne n q < replicated (n*q) := by
  apply lt_of_gap
  rw [optimizer_saving, optimizer_bytes]
  exact imul_pos_af (by decide) (remote_positive hn hq)

theorem stage_two_strict {n q : Int} (hn : 1 < n) (hq : 0 < q) :
    stageTwo n q < stageOne n q := by
  apply lt_of_gap
  rw [gradient_saving]
  exact imul_pos_af (by decide) (remote_positive hn hq)

theorem stage_three_strict {n q : Int} (hn : 1 < n) (hq : 0 < q) :
    stageThree q < stageTwo n q := by
  apply lt_of_gap
  rw [parameter_saving]
  exact imul_pos_af (by decide) (remote_positive hn hq)

theorem fsdp_fits {n q cap : Int} (hn : 0 < n) :
    stageThree q ≤ cap ↔ replicated (n*q) ≤ n*cap := by
  rw [← stage_three_aggregate]
  constructor
  · exact imul_le_left (pos_nonneg hn)
  · intro h
    rcases ile_total (stageThree q) cap with hc|hc
    · exact hc
    · have e := ile_antisymm h (imul_le_left (pos_nonneg hn) hc)
      exact (shard_unique hn e) ▸ ile_refl_af cap

theorem stage_savings_criterion {n q : Int} (hq : 0 < q) :
    stageThree q < stageTwo n q ↔ 1 < n := by
  constructor
  · intro h
    have g := gap_pos h
    rw [parameter_saving, param, remote, imul_comm (n-1)] at g
    have right : 2*(q*0) < 2*(q*(n-1)) := by rw [imul_zero, imul_zero]; exact g
    exact lt_of_gap (unscale_lt hq (unscale_lt (by decide) right))
  · exact fun hn => stage_three_strict hn hq

/-! ### Refinement and imbalance

For a fixed model, splitting each shard into k subshards shrinks the
local state. In the uneven case r ranks receive one extra parameter.
-/

theorem refine_one (n k q : Int) :
    stageOne n (k*q) - stageOne (n*k) q = 12*remote k q :=
  poly_eq_of_norm (values [n, k, q])
    (2*(var 0*(var 1*var 2)) + (2*(var 0*(var 1*var 2))) + (4*(var 1*var 2) + (8*(var 1*var 2))) -
      (2*(var 0*var 1*var 2) + (2*(var 0*var 1*var 2)) + (4*var 2 + (8*var 2))))
    (12*((var 1 - 1)*var 2)) rfl

theorem refine_two (n k q : Int) :
    stageTwo n (k*q) - stageTwo (n*k) q = 14*remote k q :=
  poly_eq_of_norm (values [n, k, q])
    (2*(var 0*(var 1*var 2)) + (2*(var 1*var 2)) + (4*(var 1*var 2) + (8*(var 1*var 2))) - (2*(var 0*var
      1*var 2) + (2*var 2) + (4*var 2 + (8*var 2))))
    (14*((var 1 - 1)*var 2)) rfl

theorem refine_three (k q : Int) :
    stageThree (k*q) - stageThree q = 16*remote k q :=
  poly_eq_of_norm (values [k, q])
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*(var 0*var 1) + (8*(var 0*var 1))) - (2*var 1 + (2*var 1)
      + (4*var 1 + (8*var 1))))
    (16*((var 0 - 1)*var 1)) rfl

theorem hierarchical_remote (n k q : Int) :
    remote (n*k) q = remote n (k*q) + remote k q :=
  poly_eq_of_norm (values [n, k, q])
    ((var 0*var 1 - 1)*var 2)
    ((var 0 - 1)*(var 1*var 2) + ((var 1 - 1)*var 2)) rfl

theorem uneven_total (r q n : Int) :
    r*(q + 1) + ((n - r)*q) = n*q + r :=
  poly_eq_of_norm (values [r, q, n])
    (var 0*(var 1 + 1) + ((var 2 - var 0)*var 1))
    (var 2*var 1 + var 0) rfl

theorem uneven_aggregate (r q n : Int) :
    r*stageThree (q + 1) + ((n - r)*stageThree q) = replicated (n*q + r) :=
  poly_eq_of_norm (values [r, q, n])
    (var 0*(2*(var 1 + 1) + (2*(var 1 + 1)) + (4*(var 1 + 1) + (8*(var 1 + 1)))) + ((var 2 - var
      0)*(2*var 1 + (2*var 1) + (4*var 1 + (8*var 1)))))
    (2*(var 2*var 1 + var 0) + (2*(var 2*var 1 + var 0)) + (4*(var 2*var 1 + var 0) + (8*(var 2*var 1 +
      var 0)))) rfl

theorem uneven_peak (q : Int) :
    stageThree (q + 1) - stageThree q = 16 :=
  poly_eq_of_norm (values [q])
    (2*(var 0 + 1) + (2*(var 0 + 1)) + (4*(var 0 + 1) + (8*(var 0 + 1))) - (2*var 0 + (2*var 0) + (4*var
      0 + (8*var 0))))
    16 rfl

theorem padding_count (n q r : Int) :
    n*(q + 1) - (n*q + r) = n - r :=
  poly_eq_of_norm (values [n, q, r])
    (var 0*(var 1 + 1) - (var 0*var 1 + var 2))
    (var 0 - var 2) rfl

theorem padding_overhead (n q r : Int) :
    n*stageThree (q + 1) - replicated (n*q + r) = 16*(n - r) :=
  poly_eq_of_norm (values [n, q, r])
    (var 0*(2*(var 1 + 1) + (2*(var 1 + 1)) + (4*(var 1 + 1) + (8*(var 1 + 1)))) - (2*(var 0*var 1 + var
      2) + (2*(var 0*var 1 + var 2)) + (4*(var 0*var 1 + var 2) + (8*(var 0*var 1 + var 2)))))
    (16*(var 0 - var 2)) rfl

theorem refine_one_strict (n : Int) {k q : Int} (hk : 1 < k) (hq : 0 < q) :
    stageOne (n*k) q < stageOne n (k*q) := by
  apply lt_of_gap
  rw [refine_one]
  exact imul_pos_af (by decide) (remote_positive hk hq)

theorem refine_two_strict (n : Int) {k q : Int} (hk : 1 < k) (hq : 0 < q) :
    stageTwo (n*k) q < stageTwo n (k*q) := by
  apply lt_of_gap
  rw [refine_two]
  exact imul_pos_af (by decide) (remote_positive hk hq)

theorem refine_three_strict {k q : Int} (hk : 1 < k) (hq : 0 < q) :
    stageThree q < stageThree (k*q) := by
  apply lt_of_gap
  rw [refine_three]
  exact imul_pos_af (by decide) (remote_positive hk hq)

theorem padding_strict {n r : Int} (hr : r < n) (q : Int) :
    replicated (n*q+r) < n*stageThree (q+1) := by
  apply lt_of_gap
  rw [padding_overhead]
  exact imul_pos_af (by decide) (gap_pos hr)

/-! ### Collective payloads

Count elements sent per rank. A full pass is one model. A ring pass
omits the rank's own chunk. The third stage gathers for both traversals
and scatters gradients. Retaining weights across the backward traversal
can remove one gather but consumes that buffer.
-/

def reduceScatter (n q : Int) := remote n q

def gather (n q : Int) := remote n q

def allReduce (n q : Int) := reduceScatter n q + gather n q

def reshard (n q : Int) := gather n q + gather n q + reduceScatter n q

def prefetch (n q b : Int) := stageThree q + param (b*remote n q)

theorem all_reduce_payload (n q : Int) :
    allReduce n q = 2*remote n q :=
  poly_eq_of_norm (values [n, q])
    ((var 0 - 1)*var 1 + ((var 0 - 1)*var 1))
    (2*((var 0 - 1)*var 1)) rfl

theorem reshard_payload (n q : Int) :
    reshard n q = 3*remote n q :=
  poly_eq_of_norm (values [n, q])
    ((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + ((var 0 - 1)*var 1))
    (3*((var 0 - 1)*var 1)) rfl

theorem two_pass_volume (n q : Int) :
    allReduce n q + (2*q) = 2*(n*q) :=
  poly_eq_of_norm (values [n, q])
    ((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + (2*var 1))
    (2*(var 0*var 1)) rfl

theorem three_pass_volume (n q : Int) :
    reshard n q + (3*q) = 3*(n*q) :=
  poly_eq_of_norm (values [n, q])
    ((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + ((var 0 - 1)*var 1) + (3*var 1))
    (3*(var 0*var 1)) rfl

theorem payload_ratio (n q : Int) :
    2*reshard n q = 3*allReduce n q :=
  poly_eq_of_norm (values [n, q])
    (2*((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + ((var 0 - 1)*var 1)))
    (3*((var 0 - 1)*var 1 + ((var 0 - 1)*var 1))) rfl

theorem reshard_premium (n q : Int) :
    reshard n q - allReduce n q = gather n q :=
  poly_eq_of_norm (values [n, q])
    ((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + ((var 0 - 1)*var 1) - ((var 0 - 1)*var 1 + ((var 0 -
      1)*var 1)))
    ((var 0 - 1)*var 1) rfl

theorem cluster_gather (n q : Int) :
    n*gather n q = (n - 1)*(n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*((var 0 - 1)*var 1))
    ((var 0 - 1)*(var 0*var 1)) rfl

theorem cluster_reduce (n q : Int) :
    n*allReduce n q = 2*(n - 1)*(n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*((var 0 - 1)*var 1 + ((var 0 - 1)*var 1)))
    (2*(var 0 - 1)*(var 0*var 1)) rfl

theorem cluster_reshard (n q : Int) :
    n*reshard n q = 3*(n - 1)*(n*q) :=
  poly_eq_of_norm (values [n, q])
    (var 0*((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + ((var 0 - 1)*var 1)))
    (3*(var 0 - 1)*(var 0*var 1)) rfl

theorem communication_saving_exchange (n q : Int) :
    2*(reshard n q - allReduce n q) = stageTwo n q - stageThree q :=
  poly_eq_of_norm (values [n, q])
    (2*((var 0 - 1)*var 1 + ((var 0 - 1)*var 1) + ((var 0 - 1)*var 1) - ((var 0 - 1)*var 1 + ((var 0 -
      1)*var 1))))
    (2*(var 0*var 1) + (2*var 1) + (4*var 1 + (8*var 1)) - (2*var 1 + (2*var 1) + (4*var 1 + (8*var
      1)))) rfl

theorem local_only (q : Int) :
    reshard 1 q = 0 :=
  poly_eq_of_norm (values [q])
    ((1 - 1)*var 0 + ((1 - 1)*var 0) + ((1 - 1)*var 0))
    0 rfl

theorem one_buffer_peak (n q : Int) :
    prefetch n q 1 = stageTwo n q :=
  poly_eq_of_norm (values [n, q])
    (2*var 1 + (2*var 1) + (4*var 1 + (8*var 1)) + (2*(1*((var 0 - 1)*var 1))))
    (2*(var 0*var 1) + (2*var 1) + (4*var 1 + (8*var 1))) rfl

theorem two_buffer_peak (n q : Int) :
    prefetch n q 2 = stageOne n q :=
  poly_eq_of_norm (values [n, q])
    (2*var 1 + (2*var 1) + (4*var 1 + (8*var 1)) + (2*(2*((var 0 - 1)*var 1))))
    (2*(var 0*var 1) + (2*(var 0*var 1)) + (4*var 1 + (8*var 1))) rfl

theorem buffer_increment (n q b t : Int) :
    prefetch n q (b + t) - prefetch n q b = param (t*remote n q) :=
  poly_eq_of_norm (values [n, q, b, t])
    (2*var 1 + (2*var 1) + (4*var 1 + (8*var 1)) + (2*((var 2 + var 3)*((var 0 - 1)*var 1))) - (2*var 1
      + (2*var 1) + (4*var 1 + (8*var 1)) + (2*(var 2*((var 0 - 1)*var 1)))))
    (2*(var 3*((var 0 - 1)*var 1))) rfl

theorem accumulated_reshard (k n q : Int) :
    k*reshard n q - (2*k*gather n q + reduceScatter n q) = (k - 1)*reduceScatter n q :=
  poly_eq_of_norm (values [k, n, q])
    (var 0*((var 1 - 1)*var 2 + ((var 1 - 1)*var 2) + ((var 1 - 1)*var 2)) - (2*var 0*((var 1 - 1)*var
      2) + ((var 1 - 1)*var 2)))
    ((var 0 - 1)*((var 1 - 1)*var 2)) rfl

theorem coalesced_gather (n x y : Int) :
    gather n (x + y) = gather n x + gather n y :=
  poly_eq_of_norm (values [n, x, y])
    ((var 0 - 1)*(var 1 + var 2))
    ((var 0 - 1)*var 1 + ((var 0 - 1)*var 2)) rfl

theorem microbatch_retention (k n q : Int) :
    k*reshard n q - (gather n q + (k*reduceScatter n q)) = (2*k - 1)*gather n q :=
  poly_eq_of_norm (values [k, n, q])
    (var 0*((var 1 - 1)*var 2 + ((var 1 - 1)*var 2) + ((var 1 - 1)*var 2)) - ((var 1 - 1)*var 2 + (var
      0*((var 1 - 1)*var 2))))
    ((2*var 0 - 1)*((var 1 - 1)*var 2)) rfl

theorem reshard_strict {n q : Int} (hn : 1 < n) (hq : 0 < q) :
    allReduce n q < reshard n q := by
  apply lt_of_gap
  rw [reshard_premium]
  exact remote_positive hn hq

theorem accumulation_reduces {n q k : Int} (hn : 1 < n) (hq : 0 < q) (hk : 1 < k) :
    2*k*gather n q + reduceScatter n q < k*reshard n q := by
  apply lt_of_gap
  rw [accumulated_reshard]
  exact imul_pos_af (gap_pos hk) (remote_positive hn hq)

theorem ring_avoids_local {q : Int} (hq : 0 < q) (n : Int) : reshard n q < 3*(n*q) := by
  rw [← three_pass_volume]
  exact strict_add (imul_pos_af (by decide) hq)

theorem overlap_cost {n q b t : Int} (hn : 1 < n) (hq : 0 < q) (ht : 0 < t) :
    prefetch n q b < prefetch n q (b+t) := by
  apply lt_of_gap
  rw [buffer_increment]
  exact imul_pos_af (by decide) (imul_pos_af ht (remote_positive hn hq))

/-! ## PPO in ratio units d

The numerator r denotes a likelihood ratio r/d. Put l = d-e and
u = d+e for radius e/d. All sign cases also allow a general ordered
interval. Plateau statements quantify over *every* pair of ratios on
the active side, so their finite difference is identically zero.
-/

def lesser (x y : Int) := if x ≤ y then x else y
def greater (x y : Int) := if x ≤ y then y else x

private theorem lo_left {x y : Int} (h : x ≤ y) : lesser x y = x := ite_eq_left h

private theorem lo_right {x y : Int} (h : y ≤ x) : lesser x y = y := by
  by_cases g : x ≤ y
  · exact (lo_left g).trans (ile_antisymm g h)
  · exact ite_eq_right g

private theorem hi_left {x y : Int} (h : y ≤ x) : greater x y = x := by
  by_cases g : x ≤ y
  · exact (Eq.trans (ite_eq_left (t := y) (e := x) g) (ile_antisymm h g))
  · exact ite_eq_right g

private theorem hi_right {x y : Int} (h : x ≤ y) : greater x y = y := ite_eq_left h

private theorem lesser_left (x y : Int) : lesser x y ≤ x := by
  rcases ile_total x y with h|h
  · rw [lo_left h]; exact ile_refl_af _
  · rw [lo_right h]; exact h

private theorem lesser_right (x y : Int) : lesser x y ≤ y := by
  rcases ile_total x y with h|h
  · rw [lo_left h]; exact h
  · rw [lo_right h]; exact ile_refl_af _

private theorem bound_lesser {x y z : Int} (h : z ≤ x) (g : z ≤ y) : z ≤ lesser x y := by
  rcases ile_total x y with e|e
  · rw [lo_left e]; exact h
  · rw [lo_right e]; exact g

private theorem mul_decreasing {a x y : Int} (ha : a ≤ 0) (h : x ≤ y) : y*a ≤ x*a := by
  apply ile_of_sub_nonneg
  have gap : x*a-y*a = (y-x)*(0-a) := poly_eq_of_norm (values [x, a, y])
      (var 0*var 1 - (var 2*var 1))
      ((var 2 - var 0)*(0 - var 1)) rfl
  rw [gap]
  exact imul_nonneg_af (isub_nonneg_of_le h) (isub_nonneg_of_le ha)

def clip (l u r : Int) := lesser (greater l r) u
def surrogate (l u r a : Int) := lesser (r*a) (clip l u r*a)
def ppo (d e r a : Int) := surrogate (d-e) (d+e) r a

theorem radius_order (d : Int) {e : Int} (he : 0 ≤ e) : d-e ≤ d+e := by
  apply ile_of_sub_nonneg
  have gap : d+e-(d-e) = e+e := poly_eq_of_norm (values [d, e])
      (var 0 + var 1 - (var 0 - var 1))
      (var 1 + var 1) rfl
  rw [gap]
  exact ile_add_nonneg he he

theorem clip_below {l u r : Int} (h : l ≤ u) (g : r ≤ l) : clip l u r = l := by
  unfold clip
  rw [hi_left g, lo_left h]

theorem clip_above {l u r : Int} (h : u ≤ r) : clip l u r = u := by
  unfold clip
  apply lo_right
  rcases ile_total l r with g|g
  · rw [hi_right g]; exact h
  · rw [hi_left g]; exact ile_trans_af h g

theorem clip_inside {l u r : Int} (hl : l ≤ r) (hu : r ≤ u) : clip l u r = r := by
  unfold clip
  rw [hi_right hl, lo_left hu]

theorem clip_upper (l u r : Int) : clip l u r ≤ u := lesser_right _ _

theorem clip_lower {l u : Int} (h : l ≤ u) (r : Int) : l ≤ clip l u r := by
  apply bound_lesser _ h
  rcases ile_total l r with g|g
  · rw [hi_right g]; exact g
  · rw [hi_left g]; exact ile_refl_af _

theorem clip_project {l u : Int} (h : l ≤ u) (r : Int) :
    clip l u (clip l u r) = clip l u r :=
  clip_inside (clip_lower h r) (clip_upper _ _ _)

theorem clip_fixed {l u r : Int} (h : l ≤ u) :
    clip l u r = r ↔ l ≤ r ∧ r ≤ u := by
  constructor
  · intro eq
    exact ⟨eq ▸ clip_lower h r, eq ▸ clip_upper l u r⟩
  · intro g
    exact clip_inside g.1 g.2

theorem clip_mono {l u r s : Int} (h : l ≤ u) (g : r ≤ s) : clip l u r ≤ clip l u s := by
  rcases ile_total r l with hl|hl
  · rw [clip_below h hl]; exact clip_lower h _
  rcases ile_total u s with hu|hu
  · rw [clip_above hu]; exact clip_upper _ _ _
  rw [clip_inside hl (ile_trans_af g hu), clip_inside (ile_trans_af hl g) hu]
  exact g

theorem clip_identity {e : Int} (he : 0 ≤ e) (d : Int) : clip (d-e) (d+e) d = d := by
  apply clip_inside _ (nneg_add he)
  have g := sub_order he d
  rw [show d-0 = d from poly_eq_of_norm (values [d])
    (var 0 - 0)
    (var 0) rfl] at g
  exact g

theorem pessimism (l u r a : Int) : surrogate l u r a ≤ r*a := lesser_left _ _

theorem ppo_lower_bound (d e r a : Int) : ppo d e r a ≤ r*a :=
  pessimism _ _ _ _

theorem bounded_by_clipped (l u r a : Int) : surrogate l u r a ≤ clip l u r*a :=
  lesser_right _ _

theorem lower_envelope {l u r a x : Int} :
    x ≤ surrogate l u r a ↔ x ≤ r*a ∧ x ≤ clip l u r*a :=
  ⟨fun h => ⟨ile_trans_af h (pessimism _ _ _ _), ile_trans_af h (bounded_by_clipped _ _ _ _)⟩,
   fun h => bound_lesser h.1 h.2⟩

theorem inside_objective {l u r : Int} (hl : l ≤ r) (hu : r ≤ u) (a : Int) :
    surrogate l u r a = r*a := by
  unfold surrogate
  rw [clip_inside hl hu, lo_left (ile_refl_af _)]

theorem no_advantage (l u r : Int) : surrogate l u r 0 = 0 := by
  unfold surrogate
  rw [imul_zero, imul_zero, lo_left (ile_refl_af _)]

theorem upper_plateau {u r a : Int} (hu : u ≤ r) (ha : 0 ≤ a) (l : Int) :
    surrogate l u r a = u*a := by
  unfold surrogate
  rw [clip_above hu, lo_right (imul_le_right ha hu)]

theorem lower_plateau {l u r a : Int} (h : l ≤ u) (hl : r ≤ l) (ha : a ≤ 0) :
    surrogate l u r a = l*a := by
  unfold surrogate
  rw [clip_below h hl, lo_right (mul_decreasing ha hl)]

theorem positive_linear {u r a : Int} (hu : r ≤ u) (ha : 0 ≤ a) (l : Int) :
    surrogate l u r a = r*a := by
  apply lo_left
  apply imul_le_right ha
  apply bound_lesser _ hu
  rcases ile_total l r with g|g
  · rw [hi_right g]; exact ile_refl_af _
  · rw [hi_left g]; exact g

theorem negative_linear {l r a : Int} (hl : l ≤ r) (ha : a ≤ 0) (u : Int) :
    surrogate l u r a = r*a := by
  apply lo_left
  apply mul_decreasing ha
  unfold clip
  rw [hi_right hl]
  exact lesser_left _ _

theorem positive_form {a : Int} (ha : 0 ≤ a) (l u r : Int) :
    surrogate l u r a = lesser r u*a := by
  rcases ile_total r u with h|h
  · rw [positive_linear h ha, lo_left h]
  · rw [upper_plateau h ha, lo_right h]

theorem negative_form {l u a : Int} (h : l ≤ u) (ha : a ≤ 0) (r : Int) :
    surrogate l u r a = greater l r*a := by
  rcases ile_total l r with g|g
  · rw [negative_linear g ha, hi_right g]
  · rw [lower_plateau h g ha, hi_left g]

theorem positive_active {d e a r : Int} (ha : 0 < a) (hu : d+e < r) :
    ppo d e r a < r*a := by
  unfold ppo
  rw [upper_plateau (weak hu) (pos_nonneg ha), imul_comm, imul_comm r]
  exact scale_lt ha hu

theorem negative_active {d e a r : Int} (he : 0 ≤ e) (ha : a < 0) (hl : r < d-e) :
    ppo d e r a < r*a := by
  unfold ppo
  rw [lower_plateau (radius_order d he) (weak hl) (weak ha)]
  apply lt_of_gap
  have gap : r*a-(d-e)*a = (d-e-r)*(0-a) := poly_eq_of_norm (values [r, a, d, e])
      (var 0*var 1 - ((var 2 - var 3)*var 1))
      ((var 2 - var 3 - var 0)*(0 - var 1)) rfl
  rw [gap]
  exact imul_pos_af (gap_pos hl) (gap_pos ha)

theorem positive_active_iff {d e a r : Int} (ha : 0 < a) :
    ppo d e r a < r*a ↔ d+e < r := by
  constructor
  · intro h
    unfold ppo at h
    rw [positive_form (pos_nonneg ha), imul_comm, imul_comm r] at h
    rcases ile_total r (d+e) with hu|hu
    · rw [lo_left hu] at h
      exact False.elim (exclude_le h (ile_refl_af _))
    · rw [lo_right hu] at h
      exact unscale_lt ha h
  · exact positive_active ha

theorem negative_active_iff {d e a r : Int} (he : 0 ≤ e) (ha : a < 0) :
    ppo d e r a < r*a ↔ r < d-e := by
  constructor
  · intro h
    unfold ppo at h
    rcases ile_total (d-e) r with hl|hl
    · rw [negative_linear hl (weak ha)] at h
      exact False.elim (exclude_le h (ile_refl_af _))
    · rw [lower_plateau (radius_order d he) hl (weak ha)] at h
      have g : 0-a > 0 := gap_pos ha
      apply unscale_lt g
      have gap : (0-a)*(d-e)-(0-a)*r = r*a-(d-e)*a :=
        poly_eq_of_norm (values [a, d, e, r])
        ((0 - var 0)*(var 1 - var 2) - ((0 - var 0)*var 3))
        (var 3*var 0 - ((var 1 - var 2)*var 0)) rfl
      apply lt_of_gap
      rw [gap]
      exact gap_pos h
  · exact negative_active he ha

theorem upper_zero_gradient {d e a r s : Int} (ha : 0 ≤ a)
    (hr : d+e ≤ r) (hs : d+e ≤ s) : ppo d e s a - ppo d e r a = 0 := by
  unfold ppo
  rw [upper_plateau hr ha, upper_plateau hs ha, isub_self]

theorem lower_zero_gradient {d e a r s : Int} (he : 0 ≤ e) (ha : a ≤ 0)
    (hr : r ≤ d-e) (hs : s ≤ d-e) : ppo d e s a - ppo d e r a = 0 := by
  unfold ppo
  rw [lower_plateau (radius_order d he) hr ha, lower_plateau (radius_order d he) hs ha, isub_self]

theorem positive_secant {u r s a : Int} (ha : 0 ≤ a) (hr : r ≤ u) (hs : s ≤ u) (l : Int) :
    surrogate l u s a - surrogate l u r a = (s-r)*a := by
  rw [positive_linear hr ha, positive_linear hs ha, isub_mul]

theorem negative_secant {l r s a : Int} (ha : a ≤ 0) (hr : l ≤ r) (hs : l ≤ s) (u : Int) :
    surrogate l u s a - surrogate l u r a = (s-r)*a := by
  rw [negative_linear hr ha, negative_linear hs ha, isub_mul]

theorem upper_penalty {u r a : Int} (ha : 0 ≤ a) (hr : u ≤ r) (l : Int) :
    r*a - surrogate l u r a = (r-u)*a := by
  rw [upper_plateau hr ha, isub_mul]

theorem lower_penalty {l u r a : Int} (h : l ≤ u) (ha : a ≤ 0) (hr : r ≤ l) :
    r*a - surrogate l u r a = (l-r)*(0-a) := by
  rw [lower_plateau h hr ha]
  exact poly_eq_of_norm (values [r, a, l])
    (var 0*var 1 - (var 2*var 1))
    ((var 2 - var 0)*(0 - var 1)) rfl

theorem positive_monotone {r s a : Int} (ha : 0 ≤ a) (h : r ≤ s) (l u : Int) :
    surrogate l u r a ≤ surrogate l u s a := by
  rw [positive_form ha, positive_form ha]
  exact imul_le_right ha
    (bound_lesser (ile_trans_af (lesser_left _ _) h) (lesser_right _ _))

private theorem greater_left (x y : Int) : x ≤ greater x y := by
  rcases ile_total x y with h|h
  · rw [hi_right h]; exact h
  · rw [hi_left h]; exact ile_refl_af _

private theorem greater_right (x y : Int) : y ≤ greater x y := by
  rcases ile_total x y with h|h
  · rw [hi_right h]; exact ile_refl_af _
  · rw [hi_left h]; exact h

private theorem bound_greater {x y z : Int} (h : x ≤ z) (g : y ≤ z) : greater x y ≤ z := by
  rcases ile_total x y with e|e
  · rw [hi_right e]; exact g
  · rw [hi_left e]; exact h

theorem negative_antitone {l u r s a : Int} (hl : l ≤ u) (ha : a ≤ 0) (h : r ≤ s) :
    surrogate l u s a ≤ surrogate l u r a := by
  rw [negative_form hl ha, negative_form hl ha]
  exact mul_decreasing ha
    (bound_greater (greater_left _ _) (ile_trans_af h (greater_right _ _)))

theorem interval_inclusion {l u x y : Int} (hl : x ≤ l) (h : l ≤ u) (hu : u ≤ y)
    (r a : Int) : surrogate l u r a ≤ surrogate x y r a := by
  rcases ile_total 0 a with ha|ha
  · rw [positive_form ha, positive_form ha]
    exact imul_le_right ha
      (bound_lesser (lesser_left _ _) (ile_trans_af (lesser_right _ _) hu))
  · rw [negative_form h ha, negative_form (ile_trans_af hl (ile_trans_af h hu)) ha]
    exact mul_decreasing ha
      (bound_greater (ile_trans_af hl (greater_left _ _)) (greater_right _ _))

theorem radius_monotone {e f : Int} (he : 0 ≤ e) (h : e ≤ f) (d r a : Int) :
    ppo d e r a ≤ ppo d f r a :=
  interval_inclusion (sub_order h d) (radius_order d he) (iadd_le_iadd_af (ile_refl_af d) h) _ _

theorem zero_radius (d r a : Int) : ppo d 0 r a = lesser (r*a) (d*a) := by
  unfold ppo surrogate
  have g := clip_lower (radius_order d (ile_refl_af 0)) r
  have h := clip_upper (d-0) (d+0) r
  have e : d-0 = d+0 := rfl
  rw [e] at g h ⊢
  rw [ile_antisymm h g, iadd_zero]

theorem unchanged_policy {e : Int} (he : 0 ≤ e) (d a : Int) : ppo d e d a = d*a := by
  unfold ppo surrogate
  rw [clip_identity he, lo_left (ile_refl_af _)]

theorem clipping_cost (l u r a : Int) : 0 ≤ r*a - surrogate l u r a :=
  isub_nonneg_of_le (pessimism _ _ _ _)

theorem superadditive_advantage (l u r a b : Int) :
    surrogate l u r a + surrogate l u r b ≤ surrogate l u r (a+b) := by
  apply lower_envelope.mpr
  rw [imul_add, imul_add]
  exact ⟨iadd_le_iadd_af (pessimism _ _ _ _) (pessimism _ _ _ _),
    iadd_le_iadd_af (bounded_by_clipped _ _ _ _) (bounded_by_clipped _ _ _ _)⟩

theorem opposite_advantages (l u r a : Int) :
    surrogate l u r a + surrogate l u r (-a) ≤ 0 := by
  have g := superadditive_advantage l u r a (-a)
  rw [iadd_neg_right, no_advantage] at g
  exact g

private theorem lesser_scale {k : Int} (hk : 0 ≤ k) (x y : Int) :
    lesser (k*x) (k*y) = k*lesser x y := by
  rcases ile_total x y with h|h
  · rw [lo_left h, lo_left (imul_le_left hk h)]
  · rw [lo_right h, lo_right (imul_le_left hk h)]

theorem clip_scale {k : Int} (hk : 0 ≤ k) (l u r : Int) :
    clip (k*l) (k*u) (k*r) = k*clip l u r := by
  unfold clip
  rcases ile_total l r with h|h
  · rw [hi_right h, hi_right (imul_le_left hk h), lesser_scale hk]
  · rw [hi_left h, hi_left (imul_le_left hk h), lesser_scale hk]

theorem ratio_units {k : Int} (hk : 0 ≤ k) (d e r a : Int) :
    ppo (k*d) (k*e) (k*r) a = k*ppo d e r a := by
  unfold ppo surrogate
  rw [← imul_sub, ← imul_add, clip_scale hk, imul_assoc, imul_assoc, lesser_scale hk]

theorem advantage_units {k : Int} (hk : 0 ≤ k) (d e r a : Int) :
    ppo d e r (k*a) = k*ppo d e r a := by
  unfold ppo surrogate
  rw [← imul_assoc, imul_comm r k, imul_assoc, ← imul_assoc (clip _ _ _) k a,
    imul_comm (clip _ _ _) k, imul_assoc k (clip _ _ _) a, lesser_scale hk]

theorem batch_pessimism {I : Type} (is : List I) (d e : Int) (r a : I → Int) :
    total is (fun i => ppo d e (r i) (a i)) ≤ dot is r a :=
  total_mono is (fun _ => ppo_lower_bound _ _ _ _)

theorem weighted_batch_pessimism {I : Type} (is : List I) (d e : Int)
    (r a w : I → Int) (hw : ∀ i, 0 ≤ w i) :
    dot is w (fun i => ppo d e (r i) (a i)) ≤ dot is w (fun i => r i*a i) :=
  total_mono is (fun i => imul_le_left (hw i) (ppo_lower_bound _ _ _ _))

theorem batch_balance {I : Type} (is : List I) (d e : Int) (r a : I → Int) :
    total is (fun i => ppo d e (r i) (a i)) +
      total is (fun i => r i*a i - ppo d e (r i) (a i)) = dot is r a := by
  rw [← total_add]
  apply total_congr
  intro i
  rw [Int.sub_eq_add_neg, iadd_comm (r i * a i), ← iadd_assoc, iadd_neg_right, izero_add]

theorem batch_radius_order {I : Type} (is : List I) (d : Int) {e f : Int}
    (he : 0 ≤ e) (h : e ≤ f) (r a : I → Int) :
    total is (fun i => ppo d e (r i) (a i)) ≤ total is (fun i => ppo d f (r i) (a i)) :=
  total_mono is (fun _ => radius_monotone he h _ _ _)

theorem batch_interior {I : Type} (is : List I) (d e : Int) (r a : I → Int)
    (hl : ∀ i, d-e ≤ r i) (hu : ∀ i, r i ≤ d+e) :
    total is (fun i => ppo d e (r i) (a i)) = dot is r a :=
  total_congr is (fun i => inside_objective (hl i) (hu i) _)

/-! ## Finite generalized advantage estimation

With discount a/d, the n-step sum has denominator dⁿ. The time origin
is index zero. A finite horizon permits any terminal value. Setting it
to zero recovers a terminated trajectory. We represent λ by l/c and
γ by g/d, combining their denominators before taking powers.
-/

def power (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => a*power a n

theorem power_split (a : Int) (m n : Nat) :
    power a (m+n) = power a m * power a n := by
  induction n with
  | zero => exact (imul_one _).symm
  | succ n ih =>
    change a*power a (m+n) = power a m * (a*power a n)
    rw [ih, ← imul_assoc, imul_comm a, imul_assoc]

theorem power_product (a b : Int) (n : Nat) :
    power (a*b) n = power a n * power b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a*b*power (a*b) n = a*power a n*(b*power b n)
    rw [ih, imul_four_swap]

theorem power_positive {a : Int} (ha : 0 < a) (n : Nat) : 0 < power a n := by
  induction n with
  | zero => exact (show (0 : Int) < 1 by decide)
  | succ n ih => exact imul_pos_af ha ih

theorem power_nonnegative {a : Int} (ha : 0 ≤ a) (n : Nat) : 0 ≤ power a n := by
  induction n with
  | zero => exact (show (0 : Int) ≤ 1 by decide)
  | succ n ih => exact imul_nonneg_af ha ih

theorem power_unit (n : Nat) : power 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ione_mul _).trans ih

theorem power_mono_base {a b : Int} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) :
    power a n ≤ power b n := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    exact ile_trans_af (imul_le_left ha ih)
      (imul_le_right (power_nonnegative (ile_trans_af ha h) n) h)

theorem power_growth {a : Int} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) :
    power a m ≤ power a n := by
  induction h with
  | refl => exact ile_refl_af _
  | @step n _ ih =>
    have u := imul_le_right (power_nonnegative (ile_trans_af (by decide) ha) n) ha
    rw [ione_mul] at u
    exact ile_trans_af ih u

def series : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + series n (fun i => f (i+1))

theorem series_scale (a : Int) (n : Nat) (f : Nat → Int) :
    series n (fun i => a*f i) = a*series n f := by
  induction n generalizing f with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    change a*f 0 + series n (fun i => a*f (i+1)) = a*(f 0 + series n (fun i => f (i+1)))
    rw [ih (fun i => f (i+1)), imul_add]

theorem series_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, f i = g i) :
    series n f = series n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change f 0 + series n _ = g 0 + series n _
    rw [h 0, ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i => h (i+1))]

def discounted (a d : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => power d (n+1)*f 0 + a*discounted a d n (fun i => f (i+1))

def gae (g d l c : Int) := discounted (g*l) (d*c)

theorem geometric_sum (a d : Int) (n : Nat) (f : Nat → Int) :
    discounted a d n f = series n (fun i => power a i * power d (n-i) * f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change power d (n+1)*f 0 + a*discounted a d n (fun i => f (i+1)) =
      1*power d (n+1)*f 0 +
        series n (fun i => a*power a i * power d ((n+1)-(i+1)) * f (i+1))
    rw [ione_mul, ih, ← series_scale]
    apply congrArg (power d (n+1)*f 0 + ·)
    apply series_congr
    intro i
    rw [Nat.succ_sub_succ_eq_sub, ← imul_assoc a, ← imul_assoc a]

theorem gae_expansion (g d l c : Int) (n : Nat) (f : Nat → Int) :
    gae g d l c n f =
      series n (fun i => power g i * power l i * power (d*c) (n-i) * f i) := by
  unfold gae
  rw [geometric_sum]
  apply series_congr
  intro i
  rw [power_product g]

theorem gae_denominator {d c : Int} (hd : 0 < d) (hc : 0 < c) (n : Nat) :
    0 < power (d*c) n := power_positive (imul_pos_af hd hc) _

theorem lambda_zero (g d c : Int) (n : Nat) (f : Nat → Int) :
    gae g d 0 c (n+1) f = power (d*c) (n+1)*f 0 := by
  change _ + (g*0)*discounted (g*0) (d*c) n (fun i => f (i+1)) = _
  rw [imul_zero, izero_mul, iadd_zero]

theorem gamma_zero (d l c : Int) (n : Nat) (f : Nat → Int) :
    gae 0 d l c (n+1) f = power (d*c) (n+1)*f 0 := by
  change _ + (0*l)*discounted (0*l) (d*c) n (fun i => f (i+1)) = _
  rw [izero_mul, izero_mul, iadd_zero]

theorem one_step (g d l c : Int) (f : Nat → Int) : gae g d l c 1 f = d*c*f 0 := by
  change d*c*1*f 0 + g*l*0 = _
  rw [imul_one, imul_zero, iadd_zero]

theorem discount_units (a d k : Int) (n : Nat) (f : Nat → Int) :
    discounted (a*k) (d*k) n f = power k n * discounted a d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change power (d*k) (n+1)*f 0 + a*k*discounted (a*k) (d*k) n (fun i => f (i+1)) =
      power k (n+1)*(power d (n+1)*f 0 + a*discounted a d n (fun i => f (i+1)))
    rw [power_product, ih, imul_add, imul_comm (power d _), imul_assoc,
      imul_comm a k, imul_four_swap k a]
    rfl

theorem lambda_one (g d c : Int) (n : Nat) (f : Nat → Int) :
    gae g d c c n f =
      power c n * series n (fun i => power g i * power d (n-i) * f i) := by
  unfold gae
  rw [discount_units, geometric_sum]

theorem unbiased_lattice (n : Nat) (f : Nat → Int) : gae 1 1 1 1 n f = series n f := by
  rw [lambda_one, power_unit, ione_mul]
  apply series_congr
  intro i
  rw [power_unit, power_unit, ione_mul, ione_mul]

theorem discount_congr (a d : Int) (n : Nat) {f g : Nat → Int} (h : ∀ i, f i = g i) :
    discounted a d n f = discounted a d n g := by
  rw [geometric_sum, geometric_sum]
  apply series_congr
  intro i
  rw [h]

theorem discount_add (a d : Int) (n : Nat) (f g : Nat → Int) :
    discounted a d n (fun i => f i + g i) = discounted a d n f + discounted a d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    change power d (n+1)*(f 0 + g 0) + a*discounted a d n (fun i => f (i+1) + g (i+1)) =
      (power d (n+1)*f 0 + a*discounted a d n (fun i => f (i+1))) +
      (power d (n+1)*g 0 + a*discounted a d n (fun i => g (i+1)))
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)), imul_add, imul_add, iadd_four_swap]

theorem discount_scale (a d b : Int) (n : Nat) (f : Nat → Int) :
    discounted a d n (fun i => b*f i) = b*discounted a d n f := by
  rw [geometric_sum, geometric_sum, ← series_scale]
  apply series_congr
  intro i
  rw [← imul_assoc, imul_comm _ b, imul_assoc]

theorem discount_zero (a d : Int) (n : Nat) : discounted a d n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change power d (n+1)*0 + a*discounted a d n (fun _ => 0) = _
    rw [ih, imul_zero, imul_zero, iadd_zero]

theorem discount_mono {a d : Int} (ha : 0 ≤ a) (hd : 0 ≤ d) (n : Nat)
    {f g : Nat → Int} (h : ∀ i, f i ≤ g i) : discounted a d n f ≤ discounted a d n g := by
  induction n generalizing f g with
  | zero => exact ile_refl_af _
  | succ n ih =>
    exact iadd_le_iadd_af (imul_le_left (power_nonnegative hd _) (h 0))
      (imul_le_left ha (ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i => h _)))

theorem discount_nonnegative {a d : Int} (ha : 0 ≤ a) (hd : 0 ≤ d) (n : Nat)
    {f : Nat → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ discounted a d n f := by
  have g := discount_mono ha hd n (f := fun _ => 0) h
  rw [discount_zero] at g
  exact g

theorem discount_increase {a b d : Int} (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : a ≤ b)
    (n : Nat) {f : Nat → Int} (h : ∀ i, 0 ≤ f i) :
    discounted a d n f ≤ discounted b d n f := by
  induction n generalizing f with
  | zero => exact ile_refl_af _
  | succ n ih =>
    have hp := discount_nonnegative ha hd n (f := fun i => f (i+1)) (fun i => h _)
    have hn := ih (f := fun i => f (i+1)) (fun i => h _)
    exact iadd_le_iadd_af (ile_refl_af (power d (n+1)*f 0))
      (ile_trans_af (imul_le_right hp hab) (imul_le_left (ile_trans_af ha hab) hn))

theorem lambda_increase {g d l k c : Int} (hg : 0 ≤ g) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hl : 0 ≤ l) (hk : l ≤ k) (n : Nat) {f : Nat → Int} (h : ∀ i, 0 ≤ f i) :
    gae g d l c n f ≤ gae g d k c n f :=
  discount_increase (imul_nonneg_af hg hl) (imul_nonneg_af hd hc) (imul_le_left hg hk) n h

theorem discount_bound {a d : Int} (ha : 0 ≤ a) (hd : 0 ≤ d) (n : Nat)
    {f : Nat → Int} {b : Int} (h : ∀ i, f i ≤ b) :
    discounted a d n f ≤ b * discounted a d n (fun _ => 1) := by
  rw [← discount_scale]
  apply discount_mono ha hd
  intro i
  rw [imul_one]
  exact h i

theorem discount_append (a d : Int) (m n : Nat) (f : Nat → Int) :
    discounted a d (m+n) f =
      power d n * discounted a d m f + power a m * discounted a d n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero =>
    rw [Nat.zero_add]
    change discounted a d n f = _*0 + 1*discounted a d n (fun i => f (0+i))
    rw [imul_zero, izero_add, ione_mul]
    apply discount_congr
    intro i
    rw [Nat.zero_add]
  | succ m ih =>
    rw [Nat.succ_add]
    change power d (m+n+1)*f 0 + a*discounted a d (m+n) (fun i => f (i+1)) =
      power d n*(power d (m+1)*f 0 + a*discounted a d m (fun i => f (i+1))) +
      a*power a m * discounted a d n (fun i => f (m+1+i))
    have shift := discount_congr a d n (f := fun i => f (m+i+1)) (g := fun i => f (m+1+i))
      (fun i => by rw [Nat.succ_add])
    rw [ih, shift, show m+n+1 = m+1+n from (Nat.succ_add m n).symm, power_split d (m+1) n, imul_comm (power d (m+1)),
      imul_assoc, imul_add a, imul_add (power d n), ← imul_assoc a (power d n),
      imul_comm a (power d n), imul_assoc (power d n) a, imul_assoc a (power a m), iadd_assoc]

theorem geometric_weight_sum (a d : Int) (n : Nat) :
    (d-a)*discounted a d n (fun _ => 1) = d*(power d n - power a n) := by
  induction n with
  | zero =>
    change (d-a)*0 = d*(1-1)
    rw [isub_self, imul_zero, imul_zero]
  | succ n ih =>
    change (d-a)*(d*power d n*1 + a*discounted a d n (fun _ => 1)) =
      d*(d*power d n-a*power a n)
    rw [imul_one, imul_add, ← imul_assoc (d-a) a, imul_comm (d-a) a, imul_assoc a, ih]
    generalize power d n = x
    generalize power a n = y
    exact poly_eq_of_norm (values [d, a, x, y])
      ((var 0 - var 1)*(var 0*var 2) + (var 1*(var 0*(var 2 - var 3))))
      (var 0*(var 0*var 2 - (var 1*var 3))) rfl

def td (g d : Int) (r v : Nat → Int) (i : Nat) := d*r i + g*v (i+1) - d*v i

theorem td_balance (g d : Int) (r v : Nat → Int) (i : Nat) :
    td g d r v i + d*v i = d*r i + g*v (i+1) := by
  unfold td
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem baseline_shift (g d b : Int) (r v : Nat → Int) (i : Nat) :
    td g d r (fun t => v t+b) i = td g d r v i + (g-d)*b := by
  unfold td
  change d*r i+g*(v (i+1)+b)-d*(v i+b) = _
  generalize r i = x
  generalize v (i+1) = y
  generalize v i = z
  exact poly_eq_of_norm (values [d, x, g, y, b, z])
    (var 0*var 1 + (var 2*(var 3 + var 4)) - (var 0*(var 5 + var 4)))
    (var 0*var 1 + (var 2*var 3) - (var 0*var 5) + ((var 2 - var 0)*var 4)) rfl

private theorem telescope_step (g d p q x y z a b t : Int)
    (ih : a + d*p*y = d*(b+q*z)) :
    d*p*(d*t+g*y-d*x)+g*a+d*(d*p)*x = d*(d*p*t+g*b+g*q*z) := by
  have left : d*p*(d*t+g*y-d*x)+g*a+d*(d*p)*x = d*(d*p*t)+g*(a+d*p*y) :=
    poly_eq_of_norm (values [d, p, t, g, y, x, a])
      (var 0*var 1*(var 0*var 2 + (var 3*var 4) - (var 0*var 5)) + (var 3*var 6) + (var 0*(var 0*var
        1)*var 5))
      (var 0*(var 0*var 1*var 2) + (var 3*(var 6 + (var 0*var 1*var 4)))) rfl
  rw [left, ih]
  exact poly_eq_of_norm (values [d, p, t, g, b, q, z])
    (var 0*(var 0*var 1*var 2) + (var 3*(var 0*(var 4 + (var 5*var 6)))))
    (var 0*(var 0*var 1*var 2 + (var 3*var 4) + (var 3*var 5*var 6))) rfl

theorem td_telescope (g d : Int) (n : Nat) (r v : Nat → Int) :
    discounted g d n (td g d r v) + d*power d n*v 0 =
      d*(discounted g d n r + power g n*v n) := by
  induction n generalizing r v with
  | zero =>
    change 0 + d*1*v 0 = d*(0+1*v 0)
    rw [izero_add, izero_add, ione_mul, imul_one]
  | succ n ih =>
    exact telescope_step g d (power d n) (power g n) (v 0) (v 1) (v (n+1))
      _ _ (r 0) (ih (fun i => r (i+1)) (fun i => v (i+1)))

theorem gae_telescope (g d c : Int) (n : Nat) (r v : Nat → Int) :
    gae g d c c n (td g d r v) + power c n*(d*power d n*v 0) =
      power c n*(d*(discounted g d n r + power g n*v n)) := by
  unfold gae
  rw [discount_units, ← imul_add, td_telescope]

theorem terminal_return {n : Nat} {v : Nat → Int} (h : v n = 0) (g d : Int) (r : Nat → Int) :
    discounted g d n (td g d r v) + d*power d n*v 0 = d*discounted g d n r := by
  rw [td_telescope, h, imul_zero, iadd_zero]

theorem exact_critic {g d : Int} {r v : Nat → Int}
    (h : ∀ i, d*r i + g*v (i+1) = d*v i) (l c : Int) (n : Nat) :
    gae g d l c n (td g d r v) = 0 := by
  refine (discount_congr _ _ n (g := fun _ => 0) ?_).trans (discount_zero _ _ n)
  intro i
  exact isub_eq_zero_iff.mpr (h i)

theorem bootstrap_split (g d l c : Int) (r v : Nat → Int) (i : Nat) :
    c*td g d r v i = td (g*l) (d*c) r v i + g*(c-l)*v (i+1) := by
  unfold td
  generalize r i = x
  generalize v (i+1) = y
  generalize v i = z
  exact poly_eq_of_norm (values [c, d, x, g, y, z, l])
    (var 0*(var 1*var 2 + (var 3*var 4) - (var 1*var 5)))
    (var 1*var 0*var 2 + (var 3*var 6*var 4) - (var 1*var 0*var 5) + (var 3*(var 0 - var 6)*var 4)) rfl

theorem gae_bootstrap (g d l c : Int) (n : Nat) (r v : Nat → Int) :
    c*gae g d l c n (td g d r v) =
      gae g d l c n (td (g*l) (d*c) r v) +
        (g*(c-l))*gae g d l c n (fun i => v (i+1)) := by
  unfold gae
  rw [← discount_scale, ← discount_scale (g*l) (d*c) (g*(c-l)), ← discount_add]
  exact discount_congr _ _ _ (bootstrap_split g d l c r v)

/-! ### Infinite horizon at λ = 1

The sequence of rational finite returns represents the infinite sum.
For |δᵢ| ≤ B and 0 ≤ g < d the modulus below is uniform over both
the sequence and the length of the extension. After m ≥ k B d² steps
the absolute change of the normalized return is at most 1/k for k > 0.
Zero-padded trajectories stabilize exactly.
-/

theorem lambda_one_stabilizes {f : Nat → Int} {m : Nat} (h : ∀ i, m ≤ i → f i = 0)
    (g d : Int) (n : Nat) :
    gae g d 1 1 (m+n) f = power d n * gae g d 1 1 m f := by
  have zero := discount_congr g d n (f := fun i => f (m+i)) (g := fun _ => 0)
    (fun i => h _ (Nat.le_add_right m i))
  unfold gae
  rw [imul_one, imul_one, discount_append, zero, discount_zero, imul_zero, iadd_zero]

theorem geometric_decay {g d : Int} (hg : 0 ≤ g) (hd : g < d) (m : Nat) :
    Int.ofNat m * power g m ≤ g * power d m := by
  induction m with
  | zero =>
    change 0*1 ≤ g*1
    rw [izero_mul, imul_one]
    exact hg
  | succ m ih =>
    have e := iadd_le_iadd_af ih (power_mono_base hg (weak hd) m)
    have upper := imul_le_right (power_nonnegative (ile_trans_af hg (weak hd)) m)
      (show g+1 ≤ d from hd)
    rw [iadd_mul, ione_mul] at upper
    have step := imul_le_left hg (ile_trans_af e upper)
    change (Int.ofNat m+1)*(g*power g m) ≤ g*(d*power d m)
    rw [← imul_assoc, imul_comm (Int.ofNat m+1), imul_assoc, iadd_mul, ione_mul]
    exact step

theorem geometric_ceiling {g d : Int} (hg : 0 ≤ g) (hd : g < d) (n : Nat) :
    discounted g d n (fun _ => 1) ≤ d * power d n := by
  have pos := ile_trans_af hg (weak hd)
  have unit : (1 : Int) ≤ d-g := (show (0 : Int)+1 ≤ d-g from gap_pos hd)
  have low := imul_le_right
    (discount_nonnegative hg pos n (f := fun _ => 1) (fun _ => by decide)) unit
  rw [ione_mul, geometric_weight_sum] at low
  have high := sub_order (power_nonnegative hg n) (power d n)
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero] at high
  exact ile_trans_af low (imul_le_left pos high)

theorem discount_modulus {g d k B : Int} (hg : 0 ≤ g) (hd : g < d)
    {m : Nat} (hm : k*B*d*d ≤ Int.ofNat m) :
    k*power g m*(B*d) ≤ power d m := by
  have pos := ile_trans_af hg (weak hd)
  have h := ile_trans_af (imul_le_right (power_nonnegative hg m) hm) (geometric_decay hg hd m)
  have upper := imul_le_right (power_nonnegative pos m) (weak hd)
  have dp : 0 < d := by
    have p := ilt_add_nonneg_pos hg (gap_pos hd)
    rw [Int.sub_eq_add_neg, iadd_comm d, ← iadd_assoc, iadd_neg_right, izero_add] at p
    exact p
  apply unscale_order dp
  generalize power g m = x at *
  have eq : d*(k*x*(B*d)) = k*B*d*d*x := poly_eq_of_norm (values [d, k, x, B])
      (var 0*(var 1*var 2*(var 3*var 0)))
      (var 1*var 3*var 0*var 0*var 2) rfl
  rw [eq]
  exact ile_trans_af h upper

theorem tail_upper {g d k B : Int} (hg : 0 ≤ g) (hd : g < d)
    (hk : 0 ≤ k) (hb : 0 ≤ B) {m : Nat} (hm : k*B*d*d ≤ Int.ofNat m)
    (n : Nat) {f : Nat → Int} (hf : ∀ i, f i ≤ B) :
    k * (power g m * discounted g d n f) ≤ power d (m+n) := by
  have pos := ile_trans_af hg (weak hd)
  have h := ile_trans_af (discount_bound hg pos n hf) (imul_le_left hb (geometric_ceiling hg hd n))
  have bound := imul_le_left (imul_nonneg_af hk (power_nonnegative hg m)) h
  rw [← imul_assoc B, ← imul_assoc (k*power g m)] at bound
  rw [power_split, ← imul_assoc]
  exact ile_trans_af bound
    (imul_le_right (power_nonnegative pos n) (discount_modulus hg hd hm))

def tailDifference (g d : Int) (m n : Nat) (f : Nat → Int) :=
  gae g d 1 1 (m+n) f - power d n*gae g d 1 1 m f

theorem tail_difference (g d : Int) (m n : Nat) (f : Nat → Int) :
    tailDifference g d m n f = power g m * discounted g d n (fun i => f (m+i)) := by
  unfold tailDifference gae
  rw [imul_one, imul_one, discount_append, Int.sub_eq_add_neg, iadd_comm (power d n * _),
    iadd_assoc, iadd_neg_right, iadd_zero]

theorem lambda_one_cauchy {g d k B : Int} (hg : 0 ≤ g) (hd : g < d)
    (hk : 0 ≤ k) (hb : 0 ≤ B) {m : Nat} (hm : k*B*d*d ≤ Int.ofNat m)
    (n : Nat) {f : Nat → Int} (hf : ∀ i, -B ≤ f i ∧ f i ≤ B) :
    -(power d (m+n)) ≤ k * tailDifference g d m n f ∧
      k * tailDifference g d m n f ≤ power d (m+n) := by
  rw [tail_difference]
  constructor
  · have flip : ∀ x : Int, -B ≤ x → (-1)*x ≤ B := by
      intro x hx
      have h := sub_order hx 0
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_neg, izero_add, izero_add] at h
      rw [ineg_mul, ione_mul]
      exact h
    have h := tail_upper hg hd hk hb hm n (f := fun i => (-1)*f (m+i))
      (fun i => flip _ (hf _).1)
    rw [discount_scale g d (-1) n (fun i => f (m+i)), ineg_mul, ione_mul,
      imul_neg, imul_neg] at h
    have low := sub_order h 0
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_neg, izero_add, izero_add] at low
    exact low
  · exact tail_upper hg hd hk hb hm n (f := fun i => f (m+i)) (fun _ => (hf _).2)

theorem lambda_one_uniform_limit {g d B : Int} (hg : 0 ≤ g) (hd : g < d) (hb : 0 ≤ B)
    (k : Nat) : ∃ start : Nat, ∀ m : Nat, start ≤ m → ∀ n : Nat, ∀ f : Nat → Int,
      (∀ i, -B ≤ f i ∧ f i ≤ B) →
      -(power d (m+n)) ≤ Int.ofNat k * tailDifference g d m n f ∧
        Int.ofNat k * tailDifference g d m n f ≤ power d (m+n) := by
  have pos := ile_trans_af hg (weak hd)
  have z := imul_nonneg_af (imul_nonneg_af (imul_nonneg_af (ile_nonneg_ofNat k) hb) pos) pos
  obtain ⟨start,e⟩ := (izdiff_le_iff_nonneg _ _).mp z
  rw [izero_add] at e
  refine ⟨start, ?_⟩
  intro m hm n f hf
  apply lambda_one_cauchy hg hd (ile_nonneg_ofNat k) hb _ n hf
  rw [e]
  obtain ⟨j,hj⟩ := Nat.le.dest hm
  exact (izdiff_le_iff_nonneg _ _).mpr ⟨j, by rw [← hj]; rfl⟩

/-! ## Logit shifts and inverse temperature

The lattice step is log b. Translating the smallest logit to zero
permits natural indices. Multiplication by t scales inverse temperature.
A probability is represented by (weight, partition). The order law
concerns odds and extremal logits, since intermediate probabilities
need not be monotone.
-/

def weight (b : Int) (t x : Nat) := power b (t*x)

def partition {I : Type} (is : List I) (b : Int) (t : Nat) (x : I → Nat) :=
  total is (fun i => weight b t (x i))

theorem weight_positive {b : Int} (hb : 0 < b) (t x : Nat) : 0 < weight b t x :=
  power_positive hb _

theorem weight_shift (b : Int) (t k x : Nat) :
    weight b t (k+x) = weight b t k * weight b t x := by
  unfold weight
  rw [Nat.mul_add, power_split]

theorem weight_cooling (b : Int) (t u x : Nat) :
    weight b (t+u) x = weight b t x * weight b u x := by
  unfold weight
  rw [Nat.mul_comm (t+u), Nat.mul_add, Nat.mul_comm x t, Nat.mul_comm x u, power_split]

theorem infinite_temperature (b : Int) (x : Nat) : weight b 0 x = 1 := by
  unfold weight
  rw [Nat.zero_mul]
  rfl

theorem one_tick (b : Int) (t : Nat) : weight b t 1 = power b t := by
  unfold weight
  rw [Nat.mul_one]

theorem logit_order {b : Int} (hb : 1 ≤ b) {x y : Nat} (h : x ≤ y) (t : Nat) :
    weight b t x ≤ weight b t y :=
  power_growth hb (Nat.mul_le_mul (Nat.le_refl _) h)

theorem temperature_weight {b : Int} (hb : 1 ≤ b) {t u : Nat} (h : t ≤ u) (x : Nat) :
    weight b t x ≤ weight b u x :=
  power_growth hb (Nat.mul_le_mul h (Nat.le_refl _))

private theorem base_positive {b : Int} (hb : 1 ≤ b) : 0 < b := by
  have h := ilt_add_pos_nonneg (show (0 : Int) < 1 by decide) (isub_nonneg_of_le hb)
  rw [Int.sub_eq_add_neg, iadd_comm b, ← iadd_assoc, iadd_neg_right, izero_add] at h
  exact h

private theorem strict_weak_chain {x y z : Int} (h : x < y) (g : y ≤ z) : x < z := by
  apply lt_of_gap
  have eq : z-x = (y-x)+(z-y) := poly_eq_of_norm (values [z, x, y])
      (var 0 - var 1)
      (var 2 - var 1 + (var 0 - var 2)) rfl
  rw [eq]
  exact ilt_add_pos_nonneg (gap_pos h) (isub_nonneg_of_le g)

theorem power_strict {b : Int} (hb : 1 < b) {x y : Nat} (h : x < y) :
    power b x < power b y := by
  have hstep := scale_lt (power_positive (base_positive (weak hb)) x) hb
  rw [imul_one, imul_comm _ b] at hstep
  exact strict_weak_chain hstep (power_growth (weak hb) (Nat.succ_le_of_lt h))

theorem logit_strict {b : Int} (hb : 1 < b) {x y t : Nat} (h : x < y) (ht : 0 < t) :
    weight b t x < weight b t y := by
  apply power_strict hb
  have step : t*x+1 ≤ t*(x+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left ht _
  exact Nat.le_trans step (Nat.mul_le_mul (Nat.le_refl _) h)

theorem odds_shift (b : Int) (t k x y : Nat) :
    weight b t (k+x) * weight b t y = weight b t x * weight b t (k+y) := by
  rw [weight_shift, weight_shift, imul_comm (weight b t k) (weight b t x), imul_assoc]

theorem odds_gap (b : Int) (t x y : Nat) :
    weight b t x * weight b t (y+1) = weight b t y * weight b t (x+1) := by
  rw [weight_shift, weight_shift, ← imul_assoc, ← imul_assoc, imul_comm (weight b t x)]

theorem odds_cooling {b : Int} (hb : 1 ≤ b) {x y t u : Nat} (h : x ≤ y) (ht : t ≤ u) :
    weight b t y * weight b u x ≤ weight b u y * weight b t x := by
  obtain ⟨k, hk⟩ := Nat.le.dest ht
  have pos := fun z => pos_nonneg (weight_positive (base_positive hb) t z)
  rw [← hk, weight_cooling, weight_cooling, ← imul_assoc,
    imul_comm (weight b t y * weight b k y), ← imul_assoc (weight b t x),
    imul_comm (weight b t x)]
  exact imul_le_left (imul_nonneg_af (pos y) (pos x)) (logit_order hb h _)

theorem odds_strict {b : Int} (hb : 1 < b) {x y t u : Nat} (h : x < y) (ht : t < u) :
    weight b t y * weight b u x < weight b u y * weight b t x := by
  obtain ⟨k, hk⟩ := Nat.le.dest (Nat.succ_le_of_lt ht)
  have eq : t+(1+k) = u := by rw [← Nat.add_assoc]; exact hk
  have pos := weight_positive (base_positive (weak hb)) t
  rw [← eq, weight_cooling b t, weight_cooling b t, ← imul_assoc,
    imul_comm (weight b t y * weight b (1+k) y), ← imul_assoc (weight b t x),
    imul_comm (weight b t x)]
  exact scale_lt (imul_pos_af (pos y) (pos x)) (logit_strict hb h (Nat.le_add_right 1 k))

variable {I : Type}

private theorem total_nonnegative (is : List I) {f : I → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ total is f := by
  have g := total_mono is (f := fun _ => 0) h
  rw [total_zero] at g
  exact g


theorem partition_nonnegative (is : List I) {b : Int} (hb : 0 < b) (t : Nat) (x : I → Nat) :
    0 ≤ partition is b t x :=
  total_nonnegative is (fun i => pos_nonneg (weight_positive hb t (x i)))

theorem partition_positive (i : I) (is : List I) {b : Int} (hb : 0 < b) (t : Nat) (x : I → Nat) :
    0 < partition (i :: is) b t x :=
  ilt_add_pos_nonneg (weight_positive hb t (x i)) (partition_nonnegative is hb t x)

theorem partition_shift (is : List I) (b : Int) (t k : Nat) (x : I → Nat) :
    partition is b t (fun i => k+x i) = weight b t k * partition is b t x := by
  unfold partition
  rw [← total_scale]
  exact total_congr is (fun _ => weight_shift _ _ _ _)

theorem softmax_shift (is : List I) (b : Int) (t k : Nat) (x : I → Nat) (i : I) :
    weight b t (k+x i) * partition is b t x =
      weight b t (x i) * partition is b t (fun j => k+x j) := by
  rw [partition_shift, weight_shift, imul_comm (weight b t k), imul_assoc]

theorem softmax_rebase (is : List I) {b : Int} (hb : 0 < b) (t j k : Nat)
    {x y : I → Nat} (h : ∀ i, j+x i = k+y i) (i : I) :
    weight b t (x i)*partition is b t y = weight b t (y i)*partition is b t x := by
  have shifted : weight b t j * partition is b t x = weight b t k * partition is b t y := by
    rw [← partition_shift, ← partition_shift]
    exact total_congr is (fun p => congrArg (weight b t) (h p))
  apply imul_cancel_ne_zero_af (pos_ne (weight_positive hb t j))
  rw [← imul_assoc, ← weight_shift, h i, weight_shift, imul_comm (weight b t k),
    imul_assoc, ← shifted, ← imul_assoc, imul_comm (weight b t (y i)), imul_assoc]

theorem partition_mono (is : List I) {b : Int} (hb : 1 ≤ b) (t : Nat)
    {x y : I → Nat} (h : ∀ i, x i ≤ y i) : partition is b t x ≤ partition is b t y :=
  total_mono is (fun i => logit_order hb (h i) _)

theorem partition_cooling (is : List I) {b : Int} (hb : 1 ≤ b) {t u : Nat}
    (h : t ≤ u) (x : I → Nat) : partition is b t x ≤ partition is b u x :=
  total_mono is (fun _ => temperature_weight hb h _)

theorem uniform_partition (is : List I) (b : Int) (x : I → Nat) :
    partition is b 0 x = Int.ofNat is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change weight b 0 (x i) + partition is b 0 x = _
    rw [infinite_temperature, ih, iadd_comm]
    rfl

theorem top_cooling (is : List I) {b : Int} (hb : 1 ≤ b) {t u : Nat} (h : t ≤ u)
    {x : I → Nat} {y : Nat} (hy : ∀ i, x i ≤ y) :
    weight b t y * partition is b u x ≤ weight b u y * partition is b t x := by
  unfold partition
  rw [← total_scale, ← total_scale]
  exact total_mono is (fun i => odds_cooling hb (hy i) h)

theorem bottom_cooling (is : List I) {b : Int} (hb : 1 ≤ b) {t u : Nat} (h : t ≤ u)
    {x : I → Nat} {y : Nat} (hy : ∀ i, y ≤ x i) :
    weight b u y * partition is b t x ≤ weight b t y * partition is b u x := by
  unfold partition
  rw [← total_scale, ← total_scale]
  apply total_mono is
  intro i
  rw [imul_comm, imul_comm (weight b t y)]
  exact odds_cooling hb (hy i) h

theorem top_cooling_strict (i : I) (is : List I) {b : Int} (hb : 1 < b) {t u : Nat}
    (h : t < u) {x : I → Nat} {y : Nat} (hy : ∀ j, x j ≤ y) (hi : x i < y) :
    weight b t y * partition (i :: is) b u x < weight b u y * partition (i :: is) b t x := by
  change weight b t y * (weight b u (x i)+partition is b u x) <
    weight b u y * (weight b t (x i)+partition is b t x)
  rw [imul_add, imul_add]
  apply lt_of_gap
  have e : ∀ a c d f : Int, a+c-(d+f) = (a-d)+(c-f) := fun a c d f =>
    poly_eq_of_norm (values [a, c, d, f])
      (var 0 + var 1 - (var 2 + var 3))
      (var 0 - var 2 + (var 1 - var 3)) rfl
  rw [e]
  exact ilt_add_pos_nonneg (gap_pos (odds_strict hb hi h))
    (isub_nonneg_of_le (top_cooling is (weak hb) (Nat.le_of_lt h) hy))

/-! ## Contrastive loss in exponential coordinates

A score (p,q) means exp(loss) = (p+q)/p. Here p > 0 is the
positive-pair weight and q ≥ 0 sums the distractors. Thus order,
zero loss, and neighborhoods of zero are rational tests. The family
exp(loss) ≤ 1+1/k gives a quantitative limit as k grows.
-/

structure Contrast where
  positive : Int
  distractors : Int

def normalizer (c : Contrast) := c.positive+c.distractors

def lossLE (u v : Contrast) := normalizer u * v.positive ≤ normalizer v * u.positive

def perfect : Contrast := ⟨1,0⟩

def infoNCE (is : List I) (b : Int) (t y : Nat) (x : I → Nat) : Contrast :=
  ⟨weight b t y, partition is b t x⟩

theorem loss_odds {u v : Contrast} :
    lossLE u v ↔ u.distractors*v.positive ≤ v.distractors*u.positive := by
  unfold lossLE normalizer
  rw [iadd_mul, iadd_mul, imul_comm v.positive u.positive]
  constructor
  · intro h
    have g := isub_nonneg_of_le h
    have cancel : ∀ a b c : Int, a+b-(a+c) = b-c := fun a b c =>
      poly_eq_of_norm (values [a, b, c])
        (var 0 + var 1 - (var 0 + var 2))
        (var 1 - var 2) rfl
    rw [cancel] at g
    exact ile_of_sub_nonneg g
  · exact iadd_le_iadd_af (ile_refl_af _)

theorem loss_nonnegative {u : Contrast} (h : 0 ≤ u.distractors) : lossLE perfect u := by
  apply loss_odds.mpr
  change 0*u.positive ≤ u.distractors*1
  rw [izero_mul, imul_one]
  exact h

theorem loss_zero {u : Contrast} :
    lossLE perfect u ∧ lossLE u perfect ↔ u.distractors = 0 := by
  have remaining : lossLE u perfect ↔ u.distractors ≤ 0 := by
    apply Iff.trans loss_odds
    change (u.distractors*1 ≤ 0*u.positive) ↔ _
    rw [imul_one, izero_mul]
  constructor
  · intro h
    have g := loss_odds.mp h.1
    change 0*u.positive ≤ u.distractors*1 at g
    rw [izero_mul, imul_one] at g
    exact ile_antisymm (remaining.mp h.2) g
  · intro e
    exact ⟨loss_nonnegative (e.symm ▸ ile_refl_af 0), remaining.mpr (e.symm ▸ ile_refl_af 0)⟩

theorem info_lower_bound (is : List I) {b : Int} (hb : 0 < b) (t y : Nat) (x : I → Nat) :
    lossLE perfect (infoNCE is b t y x) :=
  loss_nonnegative (partition_nonnegative is hb t x)

theorem info_denominator (is : List I) {b : Int} (hb : 0 < b) (t y : Nat) (x : I → Nat) :
    0 < normalizer (infoNCE is b t y x) :=
  ilt_add_pos_nonneg (weight_positive hb t y) (partition_nonnegative is hb t x)

theorem positive_probability (is : List I) {b : Int} (hb : 0 < b) (t y : Nat) (x : I → Nat) :
    0 < weight b t y ∧ weight b t y ≤ normalizer (infoNCE is b t y x) :=
  ⟨weight_positive hb t y, nneg_add (partition_nonnegative is hb t x)⟩

theorem info_strict (i : I) (is : List I) {b : Int} (hb : 0 < b)
    (t y : Nat) (x : I → Nat) : ¬ lossLE (infoNCE (i :: is) b t y x) perfect := by
  intro h
  have g := loss_odds.mp h
  change partition (i :: is) b t x*1 ≤ 0*weight b t y at g
  rw [imul_one, izero_mul] at g
  exact exclude_le (partition_positive i is hb t x) g

theorem no_distractors (b : Int) (t y : Nat) (x : I → Nat) :
    lossLE (infoNCE [] b t y x) perfect := (loss_zero.mpr rfl).2

theorem info_shift (is : List I) (b : Int) (t y k : Nat) (x : I → Nat) :
    normalizer (infoNCE is b t (k+y) (fun i => k+x i)) =
      weight b t k * normalizer (infoNCE is b t y x) := by
  change weight b t (k+y) + partition is b t (fun i => k+x i) =
    weight b t k * (weight b t y + partition is b t x)
  rw [weight_shift, partition_shift, imul_add]

theorem info_invariance (is : List I) (b : Int) (t y k : Nat) (x : I → Nat) :
    normalizer (infoNCE is b t (k+y) (fun i => k+x i))*weight b t y =
      normalizer (infoNCE is b t y x)*weight b t (k+y) := by
  rw [info_shift, weight_shift, imul_comm (weight b t k) (normalizer _), imul_assoc]

theorem info_uniform (is : List I) (b : Int) (y : Nat) (x : I → Nat) :
    normalizer (infoNCE is b 0 y x) = Int.ofNat is.length + 1 := by
  change weight b 0 y + partition is b 0 x = _
  rw [infinite_temperature, uniform_partition, iadd_comm]

theorem info_cooling (is : List I) {b : Int} (hb : 1 ≤ b) {t u : Nat} (h : t ≤ u)
    {x : I → Nat} {y : Nat} (hy : ∀ i, x i ≤ y) :
    lossLE (infoNCE is b u y x) (infoNCE is b t y x) := by
  apply loss_odds.mpr
  rw [imul_comm, imul_comm (infoNCE is b t y x).distractors]
  exact top_cooling is hb h hy

theorem info_misaligned (is : List I) {b : Int} (hb : 1 ≤ b) {t u : Nat} (h : t ≤ u)
    {x : I → Nat} {y : Nat} (hy : ∀ i, y ≤ x i) :
    lossLE (infoNCE is b t y x) (infoNCE is b u y x) := by
  apply loss_odds.mpr
  rw [imul_comm, imul_comm (infoNCE is b u y x).distractors]
  exact bottom_cooling is hb h hy

theorem harder_negatives (is : List I) {b : Int} (hb : 1 ≤ b)
    {x z : I → Nat} (h : ∀ i, x i ≤ z i) (t y : Nat) :
    lossLE (infoNCE is b t y x) (infoNCE is b t y z) :=
  loss_odds.mpr (imul_le_right (pos_nonneg (weight_positive (base_positive hb) t y))
    (partition_mono is hb t h))

theorem closer_positive (is : List I) {b : Int} (hb : 1 ≤ b)
    {y z : Nat} (h : y ≤ z) (t : Nat) (x : I → Nat) :
    lossLE (infoNCE is b t z x) (infoNCE is b t y x) :=
  loss_odds.mpr (imul_le_left (partition_nonnegative is (base_positive hb) t x)
    (logit_order hb h t))

theorem more_distractors (i : I) (is : List I) {b : Int} (hb : 0 < b)
    (t y : Nat) (x : I → Nat) :
    lossLE (infoNCE is b t y x) (infoNCE (i :: is) b t y x) := by
  apply loss_odds.mpr
  apply imul_le_right (pos_nonneg (weight_positive hb t y))
  change partition is b t x ≤ weight b t (x i) + partition is b t x
  rw [iadd_comm]
  exact nneg_add (pos_nonneg (weight_positive hb _ _))

theorem partition_single_score (is : List I) (b : Int) (t y : Nat) :
    partition is b t (fun _ => y) = Int.ofNat is.length * weight b t y := by
  induction is with
  | nil => exact (izero_mul _).symm
  | cons i is ih =>
    change weight b t y + partition is b t (fun _ => y) =
      (Int.ofNat is.length+1)*weight b t y
    rw [ih, iadd_mul, ione_mul, iadd_comm]

theorem alignment_gap (is : List I) {b : Int} (hb : 1 ≤ b)
    {x : I → Nat} {y k : Nat} (h : ∀ i, k+x i ≤ y) (t : Nat) :
    weight b t k * partition is b t x ≤ Int.ofNat is.length * weight b t y := by
  rw [← partition_shift, ← partition_single_score is b t y]
  exact partition_mono is hb t h

theorem tied_obstruction (i : I) (is : List I) {b : Int} (hb : 1 ≤ b)
    {x : I → Nat} {y : Nat} (h : y ≤ x i) (t : Nat) :
    2*weight b t y ≤ normalizer (infoNCE (i :: is) b t y x) := by
  rw [itwo_mul]
  exact iadd_le_iadd_af (ile_refl_af _) (ile_trans_af (logit_order hb h t)
    (nneg_add (partition_nonnegative is (base_positive hb) t x)))

theorem exponential_dominates {b : Int} (hb : 2 ≤ b) (n : Nat) :
    Int.ofNat (n+1) ≤ power b n := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    have h1 : (1 : Int) ≤ Int.ofNat (n+1) := by
      apply (izdiff_le_iff_nonneg _ _).mpr
      exact ⟨n, iadd_comm (Int.ofNat n) 1⟩
    have step := iadd_le_iadd_af ih (ile_trans_af h1 ih)
    rw [← itwo_mul] at step
    exact ile_trans_af step
      (imul_le_right (power_nonnegative (ile_trans_af (by decide) hb) n) hb)

theorem margin_threshold (is : List I) {b : Int} (hb : 2 ≤ b)
    {t k : Nat} (h : k*is.length ≤ t) :
    Int.ofNat k * Int.ofNat is.length ≤ power b t := by
  have g : Int.ofNat (k*is.length) ≤ Int.ofNat (k*is.length+1) :=
    nneg_add (show (0 : Int) ≤ 1 by decide)
  exact ile_trans_af g (ile_trans_af (exponential_dominates hb _)
    (power_growth (ile_trans_af (by decide) hb) h))

theorem alignment_tail (is : List I) {b : Int} (hb : 2 ≤ b)
    {x : I → Nat} {y : Nat} (hy : ∀ i, x i < y)
    {t k : Nat} (h : k*is.length ≤ t) :
    Int.ofNat k * partition is b t x ≤ weight b t y := by
  have hb1 : 1 ≤ b := ile_trans_af (by decide) hb
  have hp := base_positive hb1
  have gap := alignment_gap is hb1 (k := 1) (x := x) (y := y)
    (fun i => by rw [Nat.add_comm]; exact hy i) t
  rw [one_tick] at gap
  have g := imul_le_left (ile_nonneg_ofNat k) gap
  rw [← imul_assoc, imul_comm (Int.ofNat k) (power b t), imul_assoc,
    ← imul_assoc (Int.ofNat k)] at g
  have upper := imul_le_right (pos_nonneg (weight_positive hp t y)) (margin_threshold is hb h)
  have bound := ile_trans_af g upper
  rcases ile_total (Int.ofNat k * partition is b t x) (weight b t y) with e|e
  · exact e
  · have eq := imul_cancel_ne_zero_af (pos_ne (power_positive hp t))
      (ile_antisymm bound (imul_le_left (power_nonnegative (pos_nonneg hp) t) e))
    rw [eq]
    exact ile_refl_af _

theorem perfect_alignment_limit (is : List I) {b : Int} (hb : 2 ≤ b)
    {x : I → Nat} {y : Nat} (hy : ∀ i, x i < y) (k : Nat) :
    ∃ start : Nat, ∀ t : Nat, start ≤ t →
      Int.ofNat k * normalizer (infoNCE is b t y x) ≤ (Int.ofNat k+1) * weight b t y := by
  refine ⟨k*is.length, ?_⟩
  intro t ht
  change Int.ofNat k * (weight b t y + partition is b t x) ≤ _
  rw [imul_add, iadd_mul, ione_mul]
  exact iadd_le_iadd_af (ile_refl_af _) (alignment_tail is hb hy ht)

/-! ## Finite support and normalization

Indices run from 0 through n-1. A policy is a decidable predicate on
indices. The post-filter probability has numerator masked w P i and
denominator retained w n P. The mass proofs apply equally to both
filters, and to any intersection.
-/

def mass (w : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => mass w i + w i

theorem mass_one (w : Nat → Int) : mass w 1 = w 0 := izero_add _

theorem mass_scale (w : Nat → Int) (n : Nat) (s : Int) :
    mass (fun i => s*w i) n = s*mass w n := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    change mass (fun i => s*w i) n + s*w n = s*(mass w n + w n)
    rw [ih, imul_add]

theorem mass_add (w v : Nat → Int) (n : Nat) :
    mass (fun i => w i + v i) n = mass w n + mass v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change mass (fun i => w i + v i) n + (w n + v n) = (mass w n+w n)+(mass v n+v n)
    rw [ih, iadd_four_swap]

theorem mass_compare {w v : Nat → Int} {n : Nat} (h : ∀ i, i < n → w i ≤ v i) :
    mass w n ≤ mass v n := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    exact iadd_le_iadd_af (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem mass_congr {w v : Nat → Int} {n : Nat} (h : ∀ i, i < n → w i = v i) :
    mass w n = mass v n :=
  ile_antisymm (mass_compare (fun i hi => (h i hi).symm ▸ ile_refl_af _))
    (mass_compare (fun i hi => (h i hi) ▸ ile_refl_af _))

theorem mass_growth {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {m n : Nat} (h : m ≤ n) :
    mass w m ≤ mass w n := by
  induction h with
  | refl => exact ile_refl_af _
  | @step i _ ih => exact ile_trans_af ih (nneg_add (hw i))

theorem mass_nonnegative {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (n : Nat) :
    0 ≤ mass w n := mass_growth hw (Nat.zero_le n)

theorem mass_strict {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {m n : Nat} (h : m < n)
    (hm : 0 < w m) : mass w m < mass w n :=
  strict_weak_chain (strict_add hm) (mass_growth hw h)

theorem mass_positive {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (h : 0 < w 0)
    {n : Nat} (hn : 0 < n) : 0 < mass w n :=
  mass_strict hw hn h

theorem item_mass {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {i n : Nat} (h : i < n) :
    w i ≤ mass w n := by
  have e : w i ≤ mass w i + w i := by rw [iadd_comm]; exact nneg_add (mass_nonnegative hw i)
  exact ile_trans_af e (mass_growth hw h)

def masked (w : Nat → Int) (P : Nat → Prop) [DecidablePred P] (i : Nat) :=
  if P i then w i else 0

def retained (w : Nat → Int) (n : Nat) (P : Nat → Prop) [DecidablePred P] :=
  mass (masked w P) n

variable {P Q : Nat → Prop} [DecidablePred P] [DecidablePred Q]

theorem kept {i : Nat} (h : P i) (w : Nat → Int) : masked w P i = w i := ite_eq_left h

theorem discarded {i : Nat} (h : ¬ P i) (w : Nat → Int) : masked w P i = 0 := ite_eq_right h

theorem masked_nonnegative {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    (S : Nat → Prop) [DecidablePred S] (i : Nat) : 0 ≤ masked w S i := by
  by_cases h : S i
  · rw [kept h]; exact hw i
  · rw [discarded h]; exact ile_refl_af _

theorem masked_upper {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    (S : Nat → Prop) [DecidablePred S] (i : Nat) : masked w S i ≤ w i := by
  by_cases h : S i
  · rw [kept h]; exact ile_refl_af _
  · rw [discarded h]; exact hw i

theorem retained_nonnegative {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (n : Nat)
    (S : Nat → Prop) [DecidablePred S] : 0 ≤ retained w n S :=
  mass_nonnegative (masked_nonnegative hw S) n

theorem retained_upper {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (n : Nat)
    (S : Nat → Prop) [DecidablePred S] : retained w n S ≤ mass w n :=
  mass_compare (fun i _ => masked_upper hw S i)

theorem retained_positive {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {n i : Nat} (hi : i < n) (h : P i) (hp : 0 < w i) : 0 < retained w n P := by
  have lower := item_mass (masked_nonnegative hw P) hi
  rw [kept h] at lower
  exact strict_weak_chain hp lower

theorem retained_inclusion {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {n : Nat}
    (h : ∀ i, i < n → P i → Q i) : retained w n P ≤ retained w n Q := by
  apply mass_compare
  intro i hi
  by_cases g : P i
  · rw [kept g, kept (h i hi g)]; exact ile_refl_af _
  · rw [discarded g]; exact masked_nonnegative hw _ _

theorem retained_scale (w : Nat → Int) (n : Nat) (s : Int)
    (S : Nat → Prop) [DecidablePred S] :
    retained (fun i => s*w i) n S = s*retained w n S := by
  unfold retained
  rw [← mass_scale]
  apply mass_congr
  intro i _
  by_cases h : S i
  · rw [kept h, kept h]
  · rw [discarded h, discarded h, imul_zero]

theorem complement_mass (w : Nat → Int) (n : Nat) (S : Nat → Prop) [DecidablePred S] :
    retained w n S + retained w n (fun i => ¬ S i) = mass w n := by
  unfold retained
  rw [← mass_add]
  apply mass_congr
  intro i _
  by_cases h : S i
  · rw [kept h, discarded (P := fun j => ¬ S j) (i := i) (fun e => e h), iadd_zero]
  · rw [discarded h, kept (P := fun j => ¬ S j) (i := i) h, izero_add]

theorem intersect_mass (w : Nat → Int) (n : Nat) (S T : Nat → Prop)
    [DecidablePred S] [DecidablePred T] :
    retained (masked w S) n T = retained w n (fun i => S i ∧ T i) := by
  apply mass_congr
  intro i _
  by_cases t : T i
  · rw [kept t]
    by_cases s : S i
    · rw [kept s, kept (P := fun j => S j ∧ T j) (i := i) ⟨s,t⟩]
    · rw [discarded s, discarded (P := fun j => S j ∧ T j) (i := i) (fun e => s e.1)]
  · rw [discarded t, discarded (P := fun j => S j ∧ T j) (i := i) (fun e => t e.2)]

theorem exact_renormalization {w : Nat → Int} {n : Nat} {v : Nat → Int} {d : Int}
    (hz : 0 < retained w n P)
    (h : ∀ i, i < n → retained w n P*v i = d*masked w P i) : mass v n = d := by
  have g := mass_congr (w := fun i => retained w n P*v i)
    (v := fun i => d*masked w P i) h
  rw [mass_scale, mass_scale, imul_comm d] at g
  exact imul_cancel_ne_zero_af (pos_ne hz) g

theorem conditional_odds {w v : Nat → Int} {n i j : Nat} {d : Int}
    (hz : 0 < retained w n P) (hi : P i) (hj : P j)
    (gi : retained w n P*v i = d*masked w P i)
    (gj : retained w n P*v j = d*masked w P j) : v i * w j = v j * w i := by
  apply imul_cancel_ne_zero_af (pos_ne hz)
  rw [← imul_assoc, ← imul_assoc, gi, gj, kept hi, kept hj, imul_assoc, imul_assoc, imul_comm (w i)]

theorem renormalized_upper {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {n i : Nat} (hi : i < n) (S : Nat → Prop) [DecidablePred S] :
    masked w S i ≤ retained w n S :=
  item_mass (masked_nonnegative hw S) hi

theorem conditional_boost {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {n i : Nat} (h : P i) :
    w i * retained w n P ≤ masked w P i * mass w n := by
  rw [kept h]
  exact imul_le_left (hw i) (retained_upper hw n _)

theorem dilution {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {n : Nat}
    (h : ∀ i, i < n → P i → Q i) {j : Nat} (hj : j < n) (hp : P j) :
    masked w Q j * retained w n P ≤ masked w P j * retained w n Q := by
  rw [kept hp, kept (h j hj hp)]
  exact imul_le_left (hw j) (retained_inclusion hw h)

theorem retained_prefix {n k : Nat} (hk : k ≤ n)
    (h : ∀ i, i < n → (P i ↔ i < k)) (w : Nat → Int) :
    retained w n P = mass w k := by
  induction hk with
  | refl =>
    apply mass_congr
    exact fun i hi => kept ((h i hi).mpr hi) w
  | @step i hi ih =>
    have g : ¬ P i := fun e => Nat.not_lt_of_le hi ((h i (Nat.lt_succ_self i)).mp e)
    change retained w i P + masked w P i = _
    rw [discarded g, iadd_zero]
    exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj))

/-! ### Nucleus sampling

On descending positive weights the smallest prefix reaching p/d of
the total includes index i exactly when the mass *before* i is below
the threshold. Strict comparison stops the prefix on an exact tie.
-/

def nucleus (w : Nat → Int) (n : Nat) (d p : Int) (i : Nat) :=
  i < n ∧ d * mass w i < p * mass w n

instance (w : Nat → Int) (n : Nat) (d p : Int) : DecidablePred (nucleus w n d p) :=
  fun i => inferInstanceAs (Decidable (i < n ∧ d * mass w i < p * mass w n))

theorem nucleus_inclusion {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {n i : Nat}
    {d p q : Int} (h : p ≤ q) (hi : nucleus w n d p i) : nucleus w n d q i :=
  ⟨hi.1, strict_weak_chain hi.2 (imul_le_right (mass_nonnegative hw n) h)⟩

theorem nucleus_mass_mono {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (n : Nat)
    {p q : Int} (h : p ≤ q) (d : Int) :
    retained w n (nucleus w n d p) ≤ retained w n (nucleus w n d q) :=
  retained_inclusion hw (fun _ _ => nucleus_inclusion hw h)

theorem nucleus_first {w : Nat → Int} {n : Nat} (hn : 0 < n) (hz : 0 < mass w n)
    {p : Int} (hp : 0 < p) (d : Int) : nucleus w n d p 0 := by
  refine ⟨hn, ?_⟩
  change d*0 < _
  rw [imul_zero]
  exact imul_pos_af hp hz

theorem nucleus_positive {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (h : 0 < w 0)
    {n : Nat} (hn : 0 < n) {p : Int} (hp : 0 < p) (d : Int) :
    0 < retained w n (nucleus w n d p) :=
  retained_positive hw hn (nucleus_first hn (mass_positive hw h hn) hp d) h

theorem nucleus_zero {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d : Int} (hd : 0 ≤ d)
    (n i : Nat) : ¬ nucleus w n d 0 i := by
  intro h
  have g := h.2
  rw [izero_mul] at g
  exact exclude_le g (imul_nonneg_af hd (mass_nonnegative hw i))

theorem nucleus_full {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d : Int} (hd : 0 < d)
    {n i : Nat} (hi : i < n) (hp : 0 < w i) : nucleus w n d d i :=
  ⟨hi, scale_lt hd (mass_strict hw hi hp)⟩

private theorem weak_strict_chain {x y z : Int} (h : x ≤ y) (g : y < z) : x < z := by
  apply lt_of_gap
  have eq : z-x = (y-x)+(z-y) := poly_eq_of_norm (values [z, x, y])
      (var 0 - var 1)
      (var 2 - var 1 + (var 0 - var 2)) rfl
  rw [eq]
  exact ilt_add_nonneg_pos (isub_nonneg_of_le h) (gap_pos g)

theorem nucleus_prefix {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d p : Int} (hd : 0 ≤ d)
    {n i j : Nat} (h : j ≤ i) (hi : nucleus w n d p i) : nucleus w n d p j :=
  ⟨Nat.lt_of_le_of_lt h hi.1, weak_strict_chain (imul_le_left hd (mass_growth hw h)) hi.2⟩

theorem nucleus_tie {w : Nat → Int} {d p : Int} {n i : Nat}
    (h : d*mass w i = p*mass w n) : ¬ nucleus w n d p i := by
  intro hi
  have g := hi.2
  rw [h] at g
  exact exclude_le g (ile_refl_af _)

theorem nucleus_scale {w : Nat → Int} {n i : Nat} {d p s : Int} (hs : 0 < s) :
    nucleus (fun j => s*w j) n d p i ↔ nucleus w n d p i := by
  unfold nucleus
  rw [mass_scale, mass_scale, ← imul_assoc, ← imul_assoc, imul_comm d s, imul_comm p s,
    imul_assoc, imul_assoc s p]
  exact ⟨fun h => ⟨h.1, unscale_lt hs h.2⟩, fun h => ⟨h.1, scale_lt hs h.2⟩⟩

theorem nucleus_units {w : Nat → Int} {n i : Nat} {d p s : Int} (hs : 0 < s) :
    nucleus w n (s*d) (s*p) i ↔ nucleus w n d p i := by
  unfold nucleus
  rw [imul_assoc, imul_assoc s p]
  exact ⟨fun h => ⟨h.1, unscale_lt hs h.2⟩, fun h => ⟨h.1, scale_lt hs h.2⟩⟩

def crossing (w : Nat → Int) (n : Nat) (d p : Int) (k : Nat) :=
  k ≤ n ∧ p*mass w n ≤ d*mass w k ∧ ∀ i, i < k → d*mass w i < p*mass w n

private theorem strict_complement {x y : Int} (h : ¬ x ≤ y) : y < x := by
  obtain ⟨n, e⟩ := (izdiff_le_iff_nonneg _ _).mp (complement h)
  cases n with
  | zero =>
    rw [show Int.ofNat 0 = 0 from rfl, iadd_zero] at e
    exact False.elim (h (e.symm ▸ ile_refl_af y))
  | succ n => exact (ilt_iff_exists_succ _ _).mpr ⟨n,e⟩

private theorem first_reached (f : Nat → Int) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    {m : Nat} {t : Int} (h : t ≤ f m) :
    ∃ k, k ≤ m ∧ t ≤ f k ∧ ∀ i, i < k → f i < t := by
  induction m with
  | zero => exact ⟨0, Nat.le_refl _, h, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ m ih =>
    by_cases reached : t ≤ f m
    · obtain ⟨k,hk,g⟩ := ih reached
      exact ⟨k,Nat.le.step hk,g⟩
    · exact ⟨m+1,Nat.le_refl _,h,fun i hi =>
        weak_strict_chain (mono i m (Nat.le_of_lt_succ hi)) (strict_complement reached)⟩

theorem crossing_exists {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {d p : Int} (hd : 0 ≤ d) (h : p ≤ d) (n : Nat) : ∃ k, crossing w n d p k :=
  first_reached (fun i => d*mass w i) (fun _ _ e => imul_le_left hd (mass_growth hw e))
    (imul_le_right (mass_nonnegative hw n) h)

theorem crossing_unique {w : Nat → Int} {d p : Int} {n k j : Nat}
    (hk : crossing w n d p k) (hj : crossing w n d p j) : k = j := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt (fun e => exclude_le (hk.2.2 j e) hj.2.1)
  · exact Nat.le_of_not_lt (fun e => exclude_le (hj.2.2 k e) hk.2.1)

theorem crossing_support {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d p : Int} (hd : 0 ≤ d)
    {n k i : Nat} (hk : crossing w n d p k) : nucleus w n d p i ↔ i < k := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro g
    exact exclude_le h.2 (ile_trans_af hk.2.1 (imul_le_left hd (mass_growth hw g)))
  · exact fun h => ⟨Nat.lt_of_lt_of_le h hk.1, hk.2.2 _ h⟩

theorem crossing_mass {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d p : Int} (hd : 0 ≤ d)
    {n k : Nat} (hk : crossing w n d p k) :
    retained w n (nucleus w n d p) = mass w k :=
  retained_prefix hk.1 (fun _ _ => crossing_support hw hd hk) w

theorem nucleus_reaches {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {d p : Int} (hd : 0 ≤ d) (h : p ≤ d) (n : Nat) :
    p*mass w n ≤ d*retained w n (nucleus w n d p) := by
  obtain ⟨k,hk⟩ := crossing_exists hw hd h n
  rw [crossing_mass hw hd hk]
  exact hk.2.1

theorem nucleus_minimal {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {d p : Int} (hd : 0 ≤ d) (h : p ≤ d) {n j : Nat} (hj : p*mass w n ≤ d*mass w j) :
    retained w n (nucleus w n d p) ≤ mass w j := by
  obtain ⟨k,hk⟩ := crossing_exists hw hd h n
  rw [crossing_mass hw hd hk]
  exact mass_growth hw (Nat.le_of_not_lt (fun e => exclude_le (hk.2.2 j e) hj))

theorem crossing_monotone {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d p q : Int}
    (h : p ≤ q) {n k j : Nat} (hk : crossing w n d p k) (hj : crossing w n d q j) : k ≤ j :=
  Nat.le_of_not_lt (fun e => exclude_le (hk.2.2 j e)
    (ile_trans_af (imul_le_right (mass_nonnegative hw n) h) hj.2.1))

theorem nucleus_overshoot {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {d p : Int} (hd : 0 ≤ d)
    {n k : Nat} (hk : crossing w n d p (k+1)) :
    d*retained w n (nucleus w n d p) - p*mass w n < d*w k := by
  rw [crossing_mass hw hd hk]
  change d*(mass w k+w k)-_ < _
  apply lt_of_gap
  have gap : ∀ a b c : Int, d*b-(d*(a+b)-c) = c-d*a := fun a b c =>
    poly_eq_of_norm (values [d, b, a, c])
      (var 0*var 1 - (var 0*(var 2 + var 1) - var 3))
      (var 3 - (var 0*var 2)) rfl
  rw [gap]
  exact gap_pos (hk.2.2 k (Nat.lt_succ_self k))

/-! ### Min-p sampling

With maximum w 0 the conventional cutoff c/d keeps weights at least
(c/d)·w 0. Increasing this cutoff shrinks support. For an increasing
retention control p, take c = d-p. The two orders are kept distinct.
-/

def minCut (w : Nat → Int) (n : Nat) (d c : Int) (i : Nat) :=
  i < n ∧ c*w 0 ≤ d*w i

instance (w : Nat → Int) (n : Nat) (d c : Int) : DecidablePred (minCut w n d c) :=
  fun i => inferInstanceAs (Decidable (i < n ∧ c*w 0 ≤ d*w i))

def minKeep (w : Nat → Int) (n : Nat) (d p : Int) := minCut w n d (d-p)

instance (w : Nat → Int) (n : Nat) (d p : Int) : DecidablePred (minKeep w n d p) :=
  inferInstanceAs (DecidablePred (minCut w n d (d-p)))

theorem cutoff_antitone {w : Nat → Int} (hw : 0 ≤ w 0) {d c e : Int}
    (h : c ≤ e) {n i : Nat} (hi : minCut w n d e i) : minCut w n d c i :=
  ⟨hi.1, ile_trans_af (imul_le_right hw h) hi.2⟩

theorem retention_inclusion {w : Nat → Int} (hw : 0 ≤ w 0) {d p q : Int}
    (h : p ≤ q) {n i : Nat} (hi : minKeep w n d p i) : minKeep w n d q i :=
  cutoff_antitone hw (sub_order h d) hi

theorem cutoff_direction_witness :
    (1 : Int) < 2 ∧ minCut (fun i => if i = 0 then 3 else 1) 2 3 1 1 ∧
      ¬ minCut (fun i => if i = 0 then 3 else 1) 2 3 2 1 := by decide

theorem cutoff_mass_antitone {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {c e : Int}
    (h : c ≤ e) (d : Int) (n : Nat) :
    retained w n (minCut w n d e) ≤ retained w n (minCut w n d c) :=
  retained_inclusion hw (fun _ _ => cutoff_antitone (hw 0) h)

theorem retention_mass_mono {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) {p q : Int}
    (h : p ≤ q) (d : Int) (n : Nat) :
    retained w n (minKeep w n d p) ≤ retained w n (minKeep w n d q) :=
  cutoff_mass_antitone hw (sub_order h d) d n

theorem cutoff_peak {w : Nat → Int} (hw : 0 ≤ w 0) {d c : Int} (h : c ≤ d)
    {n : Nat} (hn : 0 < n) : minCut w n d c 0 :=
  ⟨hn, imul_le_right hw h⟩

theorem cutoff_positive {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (h : 0 < w 0)
    {n : Nat} (hn : 0 < n) {d c : Int} (hc : c ≤ d) :
    0 < retained w n (minCut w n d c) :=
  retained_positive hw hn (cutoff_peak (hw 0) hc hn) h

theorem cutoff_prefix {w : Nat → Int} {d c : Int} (hd : 0 ≤ d)
    {n i j : Nat} (h : j ≤ i) (hw : w i ≤ w j) (hi : minCut w n d c i) :
    minCut w n d c j :=
  ⟨Nat.lt_of_le_of_lt h hi.1, ile_trans_af hi.2 (imul_le_left hd hw)⟩

theorem cutoff_tie {w : Nat → Int} {d c : Int} {n i : Nat} (hi : i < n)
    (h : c*w 0 = d*w i) : minCut w n d c i :=
  ⟨hi, h.symm ▸ ile_refl_af _⟩

theorem cutoff_zero {w : Nat → Int} {d : Int} (hd : 0 ≤ d) {n i : Nat} (hi : i < n)
    (hw : 0 ≤ w i) : minCut w n d 0 i := by
  refine ⟨hi,?_⟩
  rw [izero_mul]
  exact imul_nonneg_af hd hw

theorem cutoff_full {w : Nat → Int} {d : Int} (hd : 0 < d)
    {n i : Nat} (hi : i < n) (h : w i ≤ w 0) : minCut w n d d i ↔ w i = w 0 := by
  constructor
  · intro g
    exact imul_cancel_ne_zero_af (pos_ne hd) (ile_antisymm (imul_le_left (pos_nonneg hd) h) g.2)
  · intro e
    exact cutoff_tie hi (congrArg (d * ·) e.symm)

theorem cutoff_scale {w : Nat → Int} {n i : Nat} {d c s : Int} (hs : 0 < s) :
    minCut (fun j => s*w j) n d c i ↔ minCut w n d c i := by
  change i < n ∧ c*(s*w 0) ≤ d*(s*w i) ↔ _
  rw [← imul_assoc, ← imul_assoc, imul_comm d s, imul_comm c s, imul_assoc, imul_assoc s d]
  exact ⟨fun h => ⟨h.1, unscale_order hs h.2⟩,
    fun h => ⟨h.1, imul_le_left (pos_nonneg hs) h.2⟩⟩

theorem cutoff_conditional {w : Nat → Int} {n i : Nat} {d c : Int}
    (hi : minCut w n d c i) (h : minCut w n d c 0) :
    c*masked w (minCut w n d c) 0 ≤ d*masked w (minCut w n d c) i := by
  rw [kept h, kept hi]
  exact hi.2

theorem nucleus_normalized {w v : Nat → Int} (hw : ∀ i, 0 ≤ w i) (hp : 0 < w 0)
    {n : Nat} (hn : 0 < n) {p d z : Int} (h : 0 < p)
    (hv : ∀ i, i < n → retained w n (nucleus w n d p)*v i =
      z*masked w (nucleus w n d p) i) : mass v n = z :=
  exact_renormalization (nucleus_positive hw hp hn h d) hv

theorem cutoff_normalized {w v : Nat → Int} (hw : ∀ i, 0 ≤ w i) (hp : 0 < w 0)
    {n : Nat} (hn : 0 < n) {c d z : Int} (h : c ≤ d)
    (hv : ∀ i, i < n → retained w n (minCut w n d c)*v i =
      z*masked w (minCut w n d c) i) : mass v n = z :=
  exact_renormalization (cutoff_positive hw hp hn h) hv

theorem hybrid_positive {w : Nat → Int} (hw : ∀ i, 0 ≤ w i) (h : 0 < w 0)
    {n : Nat} (hn : 0 < n) {d c p : Int} (hc : c ≤ d) (hp : 0 < p) :
    0 < retained w n (fun i => nucleus w n d p i ∧ minCut w n d c i) :=
  retained_positive hw hn ⟨nucleus_first hn (mass_positive hw h hn) hp d,
    cutoff_peak (hw 0) hc hn⟩ h

theorem hybrid_inclusion {w : Nat → Int} (hw : ∀ i, 0 ≤ w i)
    {n i : Nat} {d c e p q : Int} (hc : e ≤ c) (hp : p ≤ q)
    (h : nucleus w n d p i ∧ minCut w n d c i) :
    nucleus w n d q i ∧ minCut w n d e i :=
  ⟨nucleus_inclusion hw hp h.1, cutoff_antitone (hw 0) hc h.2⟩

end ExactCert10.Distributed
