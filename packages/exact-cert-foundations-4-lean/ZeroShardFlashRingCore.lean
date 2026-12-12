-- SPDX-License-Identifier: Apache-2.0
import KalmanJosephSchurCore

/-!
# Sharded training, causal attention and exact learning objectives

A list enumerates the participating ranks, samples or tokens. The same
identities also hold for empty lists and repeated indices. A sum over pairs
counts positions, so equal sample values need no special treatment.
-/

namespace ExactCert4.Systems
open Finite PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {I : Type} (is : List I)

/-! ## Accounting on an arbitrary finite population -/

def size := Int.ofNat is.length

theorem population_nonneg : 0 ≤ size is := ile_nonneg_ofNat _

theorem population_cons (i : I) : size (i :: is) = size is + 1 := rfl

theorem total_constant (c : Int) : total is (fun _ => c) = size is * c := by
  induction is with
  | nil => exact (izero_mul _).symm
  | cons i is ih =>
    change c + total is (fun _ => c) = _
    rw [ih, population_cons, iadd_mul, ione_mul, iadd_comm]

theorem total_right (f : I → Int) (c : Int) :
    total is (fun i => f i * c) = total is f * c := by
  rw [imul_comm, ← total_scale]
  exact total_congr is (fun i => imul_comm _ _)

theorem total_diff (f g : I → Int) :
    total is (fun i => f i - g i) = total is f - total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change f i - g i + total is (fun j => f j - g j) =
      (f i + total is f) - (g i + total is g)
    rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]

theorem total_positive_terms {f : I → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ total is f :=
  (total_zero is) ▸ total_mono is (f := fun _ => 0) h

theorem total_offset (f : I → Int) (c : Int) :
    total is (fun i => f i + c) = total is f + size is*c := by
  rw [total_add, total_constant]

theorem sum_of_squares (f : I → Int) : 0 ≤ dot is f f :=
  total_positive_terms is (fun i => isq_nonneg_af (f i))

/-! ## Resident memory

p, g and o give the parameter, gradient and optimiser bytes owned by
each rank. Replicated states contribute their full sum on every rank.
The aggregate formulas therefore allow uneven shards.
-/

def full (p g o : Int) := p+g+o
def ddp (n p g o : Int) := n*full p g o
def zero1 (n p g o : Int) := n*(p+g)+o
def zero2 (n p g o : Int) := n*p+g+o
def zero3 (p g o : Int) := full p g o

variable (p g o : I → Int)

def resident1 (i : I) := full (total is p) (total is g) (o i)
def resident2 (i : I) := full (total is p) (g i) (o i)
def resident3 (i : I) := full (p i) (g i) (o i)

theorem ddp_conservation :
    total is (fun _ => full (total is p) (total is g) (total is o)) =
      ddp (size is) (total is p) (total is g) (total is o) :=
  total_constant _ _

theorem zero1_conservation :
    total is (resident1 is p g o) = zero1 (size is) (total is p) (total is g) (total is o) := by
  unfold resident1 full zero1
  rw [total_add, total_constant]

theorem zero2_conservation :
    total is (resident2 is p g o) = zero2 (size is) (total is p) (total is g) (total is o) := by
  unfold resident2 full zero2
  rw [total_add, total_add, total_constant]

theorem fsdp_conservation :
    total is (resident3 p g o) = zero3 (total is p) (total is g) (total is o) := by
  unfold resident3 full zero3
  rw [total_add, total_add]
  rfl

theorem zero1_uniform {s : Int} (h : ∀ j, o j = s) (i : I) :
    size is * resident1 is p g o i = zero1 (size is) (total is p) (total is g) (total is o) := by
  unfold resident1 full zero1
  rw [imul_add, h i, total_congr is h, total_constant]

theorem zero2_uniform {u v : Int} (hg : ∀ j, g j = u) (ho : ∀ j, o j = v) (i : I) :
    size is * resident2 is p g o i = zero2 (size is) (total is p) (total is g) (total is o) := by
  unfold resident2 full zero2
  rw [imul_add, imul_add, hg i, ho i, total_congr is hg, total_congr is ho, total_constant,
    total_constant]

theorem zero3_uniform {t : Int} (h : ∀ j, resident3 p g o j = t) (i : I) :
    size is * resident3 p g o i = zero3 (total is p) (total is g) (total is o) := by
  rw [← fsdp_conservation, h i, total_congr is h, total_constant]

theorem fsdp_load_gap (i j : I) :
    resident3 p g o i - resident3 p g o j = (p i-p j) + (g i-g j) + (o i-o j) := by
  exact poly_eq_of_norm (values [p i,p j,g i,g j,o i,o j])
    ((var 0+var 2+var 4)-(var 1+var 3+var 5))
    ((var 0-var 1)+(var 2-var 3)+(var 4-var 5)) rfl

theorem fsdp_peak (i : I) :
    resident3 p g o i + (total is p-p i) = resident2 is p g o i := by
  exact poly_eq_of_norm (values [p i,g i,o i,total is p])
    (var 0+var 1+var 2+(var 3-var 0))
    (var 3+var 1+var 2) rfl

theorem fsdp_peak_conservation :
    total is (fun i => resident3 p g o i + (total is p-p i)) =
      zero2 (size is) (total is p) (total is g) (total is o) :=
  (total_congr is (fsdp_peak is p g o)).trans (zero2_conservation is p g o)

variable (n a b c : Int)

theorem optimizer_saving : ddp n a b c - zero1 n a b c = (n-1)*c := by
  exact poly_eq_of_norm (values [n,a,b,c])
    (var 0*(var 1+var 2+var 3)-(var 0*(var 1+var 2)+var 3))
    ((var 0-1)*var 3) rfl

theorem gradient_saving : zero1 n a b c - zero2 n a b c = (n-1)*b := by
  exact poly_eq_of_norm (values [n,a,b,c])
    (var 0*(var 1+var 2)+var 3-(var 0*var 1+var 2+var 3))
    ((var 0-1)*var 2) rfl

theorem parameter_saving : zero2 n a b c - zero3 a b c = (n-1)*a := by
  exact poly_eq_of_norm (values [n,a,b,c])
    (var 0*var 1+var 2+var 3-(var 1+var 2+var 3))
    ((var 0-1)*var 1) rfl

theorem fsdp_saving : ddp n a b c - zero3 a b c = (n-1)*full a b c := by
  exact poly_eq_of_norm (values [n,a,b,c])
    (var 0*(var 1+var 2+var 3)-(var 1+var 2+var 3))
    ((var 0-1)*(var 1+var 2+var 3)) rfl

theorem zero1_le_ddp (hn : 1 ≤ n) (hc : 0 ≤ c) : zero1 n a b c ≤ ddp n a b c := by
  apply ile_of_sub_nonneg
  rw [optimizer_saving]
  exact imul_nonneg_af (isub_nonneg_of_le hn) hc

theorem zero2_le_zero1 (hn : 1 ≤ n) (hb : 0 ≤ b) : zero2 n a b c ≤ zero1 n a b c := by
  apply ile_of_sub_nonneg
  rw [gradient_saving]
  exact imul_nonneg_af (isub_nonneg_of_le hn) hb

theorem zero3_le_zero2 (hn : 1 ≤ n) (ha : 0 ≤ a) : zero3 a b c ≤ zero2 n a b c := by
  apply ile_of_sub_nonneg
  rw [parameter_saving]
  exact imul_nonneg_af (isub_nonneg_of_le hn) ha

theorem zero1_scale_out (d : Int) :
    zero1 (n+d) a b c - zero1 n a b c = d*(a+b) := by
  exact poly_eq_of_norm (values [n,d,a,b,c])
    ((var 0+var 1)*(var 2+var 3)+var 4-(var 0*(var 2+var 3)+var 4))
    (var 1*(var 2+var 3)) rfl

theorem zero2_scale_out (d : Int) :
    zero2 (n+d) a b c - zero2 n a b c = d*a := by
  exact poly_eq_of_norm (values [n,d,a,b,c])
    ((var 0+var 1)*var 2+var 3+var 4-(var 0*var 2+var 3+var 4))
    (var 1*var 2) rfl

theorem mixed_precision_footprint (s : Int) :
    zero1 n (2*s) (2*s) (12*s) = (4*n+12)*s ∧
    zero2 n (2*s) (2*s) (12*s) = (2*n+14)*s ∧
    zero3 (2*s) (2*s) (12*s) = 16*s := by
  refine ⟨?_, ?_, ?_⟩
  · exact poly_eq_of_norm (values [s,n]) (var 1*(2*var 0+2*var 0)+12*var 0) ((4*var 1+12)*var 0) rfl
  · exact poly_eq_of_norm (values [s,n]) (var 1*(2*var 0)+2*var 0+12*var 0) ((2*var 1+14)*var 0) rfl
  · exact poly_eq_of_norm (values [s]) (2*var 0+2*var 0+12*var 0) (16*var 0) rfl

/-! ## Bytes sent on the ring

A pass sends one shard on each of n−1 hops. Volumes are global, or
equivalently n times the equal per-rank volume. The two all-gathers in
stage 3 assume a reshard between the forward and backward passes.
-/

def pass (n payload : Int) := (n-1)*payload
def allReduce (n payload : Int) := pass n payload + pass n payload
def shardedStep (n param grad : Int) := pass n grad + pass n param
def reshardStep (n param grad : Int) := pass n param + pass n param + pass n grad

theorem ring_pass_conservation : total is (fun i => total is p - p i) =
    pass (size is) (total is p) := by
  rw [total_diff, total_constant]
  unfold pass
  rw [isub_mul, ione_mul]

theorem ring_equal_chunks (w : Int) :
    pass n (n*w) = n*((n-1)*w) := by
  unfold pass
  rw [← imul_assoc, imul_comm _ n, imul_assoc]

theorem ring_fusion (u : Int) : pass n (a+u) = pass n a + pass n u :=
  imul_add _ _ _

theorem ring_allreduce : allReduce n a = 2*(n-1)*a := by
  unfold allReduce pass
  rw [imul_assoc, itwo_mul]

theorem zero12_matches_ddp : shardedStep n a a = allReduce n a := rfl

theorem zero12_width_gap : shardedStep n a b - allReduce n b = pass n (a-b) := by
  exact poly_eq_of_norm (values [n,a,b])
    ((var 0-1)*var 2+(var 0-1)*var 1-((var 0-1)*var 2+(var 0-1)*var 2))
    ((var 0-1)*(var 1-var 2)) rfl

theorem reshard_cost : reshardStep n a b - shardedStep n a b = pass n a := by
  exact poly_eq_of_norm (values [n,a,b])
    ((var 0-1)*var 1+(var 0-1)*var 1+(var 0-1)*var 2-((var 0-1)*var 2+(var 0-1)*var 1))
    ((var 0-1)*var 1) rfl

theorem zero3_bandwidth : reshardStep n a a = 3*(n-1)*a := by
  exact poly_eq_of_norm (values [n,a])
    ((var 0-1)*var 1+(var 0-1)*var 1+(var 0-1)*var 1)
    (3*(var 0-1)*var 1) rfl

theorem ring_three_halves : 2 * reshardStep n a a = 3 * allReduce n a := by
  rw [zero3_bandwidth, ring_allreduce]
  exact poly_eq_of_norm (values [n,a])
    (2*(3*(var 0-1)*var 1))
    (3*(2*(var 0-1)*var 1)) rfl

theorem mixed_width_ratio : 2*reshardStep n a b - 3*allReduce n b = 4*pass n (a-b) := by
  exact poly_eq_of_norm (values [n,a,b])
    (2*((var 0-1)*var 1+(var 0-1)*var 1+(var 0-1)*var 2)-3*((var 0-1)*var 2+(var 0-1)*var 2))
    (4*((var 0-1)*(var 1-var 2))) rfl

theorem memory_bandwidth_trade :
    reshardStep n a b - shardedStep n a b = zero2 n a b c - zero3 a b c := by
  rw [reshard_cost, parameter_saving]
  rfl

theorem zero3_traffic_mono (hn : 1 ≤ n) (ha : 0 ≤ a) :
    shardedStep n a b ≤ reshardStep n a b := by
  apply ile_of_sub_nonneg
  rw [reshard_cost]
  exact imul_nonneg_af (isub_nonneg_of_le hn) ha

/-! ## Causal ring attention

Query number j, counted from one, visits j keys. All work values
below are doubled so triangles and means need no divisions.
-/

def visits : Nat → Int
  | 0 => 0
  | k+1 => visits k + Int.ofNat (k+1)

def triangle (m : Int) := m*(m+1)
def chunk (w r : Int) := triangle ((r+1)*w) - triangle (r*w)
def mirror (n r : Int) := 2*n-1-r
def striped (n w r : Int) := chunk w r + chunk w (mirror n r)
def contiguous (w r : Int) := chunk w (2*r) + chunk w (2*r+1)
def fair (n w : Int) := 2*w*(2*n*w+1)

theorem causal_triangle (m : Nat) : 2*visits m = triangle (Int.ofNat m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change 2*(visits m+(Int.ofNat m+1)) = triangle (Int.ofNat m+1)
    rw [imul_add, ih]
    exact poly_eq_of_norm (values [Int.ofNat m])
      (var 0*(var 0+1)+2*(var 0+1))
      ((var 0+1)*(var 0+1+1)) rfl

theorem exact_chunk_visits (r w : Nat) :
    2*(visits ((r+1)*w)-visits (r*w)) = chunk (Int.ofNat w) (Int.ofNat r) := by
  rw [imul_sub, causal_triangle, causal_triangle]
  rfl

variable (w r s : Int)

theorem causal_chunk : chunk w r = 2*w*w*r + w*(w+1) := by
  exact poly_eq_of_norm (values [w,r])
    ((var 1+1)*var 0*((var 1+1)*var 0+1)-var 1*var 0*(var 1*var 0+1))
    (2*var 0*var 0*var 1+var 0*(var 0+1)) rfl

theorem chunk_increment : chunk w (r+1) - chunk w r = 2*w*w := by
  rw [causal_chunk, causal_chunk]
  exact poly_eq_of_norm (values [w,r])
    (2*var 0*var 0*(var 1+1)+var 0*(var 0+1)-(2*var 0*var 0*var 1+var 0*(var 0+1)))
    (2*var 0*var 0) rfl

theorem chunk_monotone (h : r ≤ s) : chunk w r ≤ chunk w s := by
  rw [causal_chunk, causal_chunk, imul_assoc 2 w w]
  exact iadd_le_iadd_af (imul_le_left (imul_nonneg_af (ile_nonneg_ofNat 2)
    (isq_nonneg_af w)) h) (ile_refl_af _)

theorem mirror_involution : mirror n (mirror n r) = r := by
  exact poly_eq_of_norm (values [n,r])
    (2*var 0-1-(2*var 0-1-var 1))
    (var 1) rfl

theorem mirror_injective (h : mirror n r = mirror n s) : r = s := by
  rw [← mirror_involution n r, ← mirror_involution n s, h]

theorem mirror_high (h : r+1 ≤ n) : n ≤ mirror n r := by
  apply ile_of_sub_nonneg
  have e : mirror n r - n = n-(r+1) := by
    exact poly_eq_of_norm (values [n,r])
      (2*var 0-1-var 1-var 0)
      (var 0-(var 1+1)) rfl
  rw [e]
  exact isub_nonneg_of_le h

theorem mirror_bounded (h : 0 ≤ r) : mirror n r + 1 ≤ 2*n := by
  apply ile_of_sub_nonneg
  have e : 2*n-(mirror n r+1) = r := by
    exact poly_eq_of_norm (values [n,r])
      (2*var 0-(2*var 0-1-var 1+1))
      (var 1) rfl
  rw [e]
  exact h

theorem mirror_covers_high (lo : n ≤ s) (hi : s+1 ≤ 2*n) :
    ∃ i, 0 ≤ i ∧ i+1 ≤ n ∧ mirror n i = s := by
  refine ⟨mirror n s, ?_, ?_, mirror_involution n s⟩
  · have e : mirror n s = 2*n-(s+1) := by
      exact poly_eq_of_norm (values [n,s])
        (2*var 0-1-var 1)
        (2*var 0-(var 1+1)) rfl
    rw [e]
    exact isub_nonneg_of_le hi
  · apply ile_of_sub_nonneg
    have e : n-(mirror n s+1) = s-n := by
      exact poly_eq_of_norm (values [n,s])
        (var 0-(2*var 0-1-var 1+1))
        (var 1-var 0) rfl
    rw [e]
    exact isub_nonneg_of_le lo

theorem paired_work : chunk w r + chunk w s = 2*w*(w*(r+s+1)+1) := by
  rw [causal_chunk, causal_chunk]
  exact poly_eq_of_norm (values [w,r,s])
    (2*var 0*var 0*var 1+var 0*(var 0+1)+(2*var 0*var 0*var 2+var 0*(var 0+1)))
    (2*var 0*(var 0*(var 1+var 2+1)+1)) rfl

theorem stripe_balance : striped n w r = fair n w := by
  unfold striped
  rw [paired_work]
  exact poly_eq_of_norm (values [w,r,n])
    (2*var 0*(var 0*(var 1+(2*var 2-1-var 1)+1)+1))
    (2*var 0*(2*var 2*var 0+1)) rfl

theorem stripe_gap : striped n w r - striped n w s = 0 := by
  rw [stripe_balance, stripe_balance, isub_self]

theorem stripe_conservation : n*fair n w = triangle (2*n*w) := by
  exact poly_eq_of_norm (values [n,w])
    (var 0*(2*var 1*(2*var 0*var 1+1)))
    (2*var 0*var 1*(2*var 0*var 1+1)) rfl

theorem stripe_sum (rank : I → Int) :
    total is (fun i => striped (size is) w (rank i)) = triangle (2*size is*w) := by
  rw [total_congr is (fun i => stripe_balance (size is) w (rank i)), total_constant,
    stripe_conservation]

theorem stripe_variance_zero (rank : I → Int) :
    total is (fun i => (striped n w (rank i)-fair n w)*(striped n w (rank i)-fair n w)) = 0 := by
  apply Eq.trans _ (total_zero is)
  apply total_congr
  intro i
  rw [stripe_balance, isub_self, izero_mul]

theorem contiguous_merge : contiguous w r = chunk (2*w) r := by
  unfold contiguous
  rw [paired_work, causal_chunk]
  exact poly_eq_of_norm (values [w,r])
    (2*var 0*(var 0*(2*var 1+(2*var 1+1)+1)+1))
    (2*(2*var 0)*(2*var 0)*var 1+2*var 0*(2*var 0+1)) rfl

theorem contiguous_gap : contiguous w s - contiguous w r = 8*(w*w)*(s-r) := by
  rw [contiguous_merge, contiguous_merge, causal_chunk, causal_chunk]
  exact poly_eq_of_norm (values [w,r,s])
    (2*(2*var 0)*(2*var 0)*var 2+2*var 0*(2*var 0+1)-(2*(2*var 0)*(2*var 0)*var 1+2*var 0*(2*var 0+1)))
    (8*(var 0*var 0)*(var 2-var 1)) rfl

theorem contiguous_extremes : contiguous w (n-1) - contiguous w 0 = 8*(w*w)*(n-1) := by
  rw [contiguous_gap, (show n-1-0 = n-1 + -0 from Int.sub_eq_add_neg), show -(0 : Int) = 0 from rfl, iadd_zero]

theorem contiguous_strict (hw : w ≠ 0) (h : 0 < s-r) :
    0 < contiguous w s - contiguous w r := by
  rw [contiguous_gap]
  exact imul_pos_af (imul_pos_af (by decide) (isq_pos_of_ne_zero_af hw)) h

theorem contiguous_excess : contiguous w r - fair n w = 4*w*w*(2*r+1-n) := by
  rw [contiguous_merge, causal_chunk]
  exact poly_eq_of_norm (values [n,w,r])
    (2*(2*var 1)*(2*var 1)*var 2+2*var 1*(2*var 1+1)-2*var 1*(2*var 0*var 1+1))
    (4*var 1*var 1*(2*var 2+1-var 0)) rfl

theorem contiguous_reflection : contiguous w r + contiguous w (n-1-r) = 2*fair n w := by
  rw [contiguous_merge, contiguous_merge, paired_work]
  exact poly_eq_of_norm (values [n,w,r])
    (2*(2*var 1)*((2*var 1)*(var 2+(var 0-1-var 2)+1)+1))
    (2*(2*var 1*(2*var 0*var 1+1))) rfl

/-! ## Softmax Hessian

The weights p are unnormalised. The squared normaliser multiplies
the usual Hessian. Each head contributes its pairs with the tail
exactly once.
-/

variable (v u : I → Int)

def moment2 := total is (fun i => p i * (v i*v i))
def hessian := total is p * moment2 is p v - dot is p v * dot is p v
def deviations (a : Int) := total is (fun i => p i * ((a-v i)*(a-v i)))

def pairs : List I → (I → Int) → (I → Int) → Int
  | [], _, _ => 0
  | i :: tail, weights, values =>
    total tail (fun j => weights i * weights j *
      ((values i-values j)*(values i-values j))) + pairs tail weights values

theorem moment_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ moment2 is p v :=
  total_positive_terms is (fun i => imul_nonneg_af (hp i) (isq_nonneg_af _))

theorem deviations_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ deviations is p v a :=
  total_positive_terms is (fun i => imul_nonneg_af (hp i) (isq_nonneg_af _))

theorem deviations_expand :
    deviations is p v a = (a*a*total is p - 2*a*dot is p v) + moment2 is p v := by
  unfold deviations dot moment2
  rw [← total_scale, ← total_scale, ← total_diff, ← total_add]
  apply total_congr
  intro i
  exact poly_eq_of_norm (values [a,p i,v i])
    (var 1*((var 0-var 2)*(var 0-var 2)))
    (var 0*var 0*var 1-2*var 0*(var 1*var 2)+var 1*(var 2*var 2)) rfl

theorem hessian_increment (i : I) :
    hessian (i :: is) p v = p i * deviations is p v (v i) + hessian is p v := by
  rw [deviations_expand]
  exact poly_eq_of_norm (values [p i,v i,total is p,dot is p v,moment2 is p v])
    ((var 0+var 2)*(var 0*(var 1*var 1)+var 4)-(var 0*var 1+var 3)*(var 0*var 1+var 3))
    (var 0*(var 1*var 1*var 2-2*var 1*var 3+var 4)+(var 2*var 4-var 3*var 3)) rfl

theorem pair_increment (i : I) :
    pairs (i :: is) p v = p i * deviations is p v (v i) + pairs is p v := by
  unfold deviations
  rw [← total_scale]
  apply congrArg (· + pairs is p v)
  exact total_congr is (fun j => imul_assoc _ _ _)

theorem hessian_pairs : hessian is p v = pairs is p v := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [hessian_increment, pair_increment, ih]

theorem pair_sum_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ pairs is p v := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih =>
    rw [pair_increment]
    exact ile_add_nonneg (imul_nonneg_af (hp i) (deviations_nonneg is p (v i) v hp)) ih

theorem softmax_psd (hp : ∀ i, 0 ≤ p i) : 0 ≤ hessian is p v := by
  rw [hessian_pairs]
  exact pair_sum_nonneg is p v hp

theorem weighted_cs (hp : ∀ i, 0 ≤ p i) :
    dot is p v * dot is p v ≤ total is p * moment2 is p v :=
  ile_of_sub_nonneg (softmax_psd is p v hp)

theorem hessian_upper : hessian is p v ≤ total is p * moment2 is p v := by
  apply ile_of_sub_nonneg
  have e : total is p * moment2 is p v - hessian is p v = dot is p v * dot is p v := by
    exact poly_eq_of_norm (values [total is p,moment2 is p v,dot is p v])
      (var 0*var 1-(var 0*var 1-var 2*var 2))
      (var 2*var 2) rfl
  rw [e]
  exact isq_nonneg_af _

theorem hessian_grows (hp : ∀ i, 0 ≤ p i) (i : I) :
    hessian is p v ≤ hessian (i :: is) p v := by
  rw [hessian_increment]
  have h := iadd_le_iadd_af (imul_nonneg_af (hp i) (deviations_nonneg is p (v i) v hp))
    (ile_refl_af (hessian is p v))
  rw [izero_add] at h
  exact h

theorem hessian_ignore_zero (i : I) (h : p i = 0) :
    hessian (i :: is) p v = hessian is p v := by
  rw [hessian_increment, h, izero_mul, izero_add]

theorem hessian_translation :
    hessian is p (fun i => v i + a) = hessian is p v := by
  rw [hessian_pairs, hessian_pairs]
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [pair_increment, pair_increment, ih]
    have e : deviations is p (fun j => v j+a) (v i+a) = deviations is p v (v i) := by
      apply total_congr
      intro j
      have eq : v i+a-(v j+a) = v i-v j := by
        exact poly_eq_of_norm (values [a,v i,v j])
          (var 1+var 0-(var 2+var 0))
          (var 1-var 2) rfl
      rw [eq]
    rw [e]

theorem hessian_constant : hessian is p (fun _ => a) = 0 := by
  unfold hessian moment2 dot
  rw [total_right, total_right, imul_four_swap (total is p) a,
    ← imul_assoc, isub_self]

theorem hessian_residual :
    total is p * deviations is p v a = hessian is p v +
      (a*total is p - dot is p v)*(a*total is p - dot is p v) := by
  rw [deviations_expand]
  exact poly_eq_of_norm (values [a,total is p,dot is p v,moment2 is p v])
    (var 1*(var 0*var 0*var 1-2*var 0*var 2+var 3))
    (var 1*var 3-var 2*var 2+(var 0*var 1-var 2)*(var 0*var 1-var 2)) rfl

theorem mean_attains_minimum (h : a*total is p = dot is p v) :
    total is p * deviations is p v a = hessian is p v := by
  rw [hessian_residual, h, isub_self, izero_mul, iadd_zero]

theorem hessian_bound_by_reference : hessian is p v ≤ total is p * deviations is p v a := by
  rw [hessian_residual]
  have h := iadd_le_iadd_af (ile_refl_af (hessian is p v)) (isq_nonneg_af (a*total is p-dot is p v))
  rw [iadd_zero] at h
  exact h

theorem weight_scaling :
    hessian is (fun i => a*p i) v = a*a*hessian is p v := by
  have m : moment2 is (fun i => a*p i) v = a*moment2 is p v := by
    unfold moment2
    rw [← total_scale]
    exact total_congr is (fun i => imul_assoc _ _ _)
  have d : dot is (fun i => a*p i) v = a*dot is p v := by
    unfold dot
    rw [← total_scale]
    exact total_congr is (fun i => imul_assoc _ _ _)
  unfold hessian
  rw [m, d, total_scale, imul_four_swap, imul_four_swap a (dot is p v), imul_sub]

/-! ## Dr. GRPO

The advantage numerator is G rᵢ − Σrⱼ. Its covariance with a second
signal is symmetric in the two signals. Taking that signal to be
the reward recovers the sum of squared pair differences.
-/

def advantage (i : I) := size is*v i - total is v
def scatter := size is*dot is v v - total is v*total is v

theorem advantage_sum : total is (advantage is v) = 0 := by
  unfold advantage
  rw [total_diff, total_scale, total_constant, isub_self]

theorem advantage_gap (i j : I) :
    advantage is v i - advantage is v j = size is*(v i-v j) := by
  exact poly_eq_of_norm (values [size is,v i,v j,total is v])
    (var 0*var 1-var 3-(var 0*var 2-var 3))
    (var 0*(var 1-var 2)) rfl

theorem advantage_order {i j : I} (h : v i ≤ v j) : advantage is v i ≤ advantage is v j := by
  apply ile_of_sub_nonneg
  rw [advantage_gap]
  exact imul_nonneg_af (population_nonneg is) (isub_nonneg_of_le h)

theorem advantage_affine (i : I) :
    advantage is (fun j => a*v j+b) i = a*advantage is v i := by
  unfold advantage
  rw [total_offset, total_scale]
  exact poly_eq_of_norm (values [size is,v i,total is v,a,b])
    (var 0*(var 3*var 1+var 4)-(var 3*var 2+var 0*var 4))
    (var 3*(var 0*var 1-var 2)) rfl

theorem advantage_idempotent_scaled (i : I) :
    advantage is (advantage is v) i = size is * advantage is v i := by
  change size is * advantage is v i - total is (advantage is v) = _
  rw [advantage_sum, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

theorem advantage_add (i : I) :
    advantage is (fun j => v j+u j) i = advantage is v i + advantage is u i := by
  unfold advantage
  rw [total_add, imul_add, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rfl

theorem advantage_as_differences (i : I) :
    advantage is v i = total is (fun j => v i-v j) := by
  rw [total_diff, total_constant]
  rfl

theorem advantage_cross :
    dot is (advantage is v) u = size is * dot is v u - total is v * total is u := by
  unfold dot advantage
  rw [← total_scale, ← total_scale, ← total_diff]
  apply total_congr
  intro i
  rw [isub_mul, imul_assoc]

theorem advantage_adjoint : dot is (advantage is v) u = dot is v (advantage is u) := by
  rw [dot_comm is v, advantage_cross, advantage_cross, dot_comm is u, imul_comm (total is u)]

theorem advantage_orthogonal_constants : dot is (advantage is v) (fun _ => a) = 0 := by
  unfold dot
  rw [total_right, advantage_sum, izero_mul]

theorem centered_covariance :
    dot is (advantage is v) (advantage is u) =
      size is*(size is*dot is v u-total is v*total is u) := by
  rw [advantage_cross, ← advantage_adjoint, advantage_cross, advantage_sum, imul_zero,
    Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

theorem advantage_variance : dot is (advantage is v) (advantage is v) = size is*scatter is v :=
  centered_covariance is v v

theorem uniform_weight_hessian : hessian is (fun _ => 1) v = scatter is v := by
  have d : dot is (fun _ => 1) v = total is v := total_congr is (fun _ => ione_mul _)
  have m : moment2 is (fun _ => 1) v = dot is v v := total_congr is (fun _ => ione_mul _)
  unfold hessian scatter
  rw [d, m, total_constant, imul_one]

theorem scatter_nonneg : 0 ≤ scatter is v := by
  rw [← uniform_weight_hessian]
  exact softmax_psd is _ v (fun _ => ile_nonneg_ofNat 1)

theorem scatter_pairs : scatter is v = pairs is (fun _ => 1) v := by
  rw [← uniform_weight_hessian, hessian_pairs]

theorem second_moment_split :
    size is * dot is v v = scatter is v + total is v * total is v := by
  unfold scatter
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem scatter_constant : scatter is (fun _ => a) = 0 := by
  rw [← uniform_weight_hessian, hessian_constant]

theorem scatter_translation : scatter is (fun i => v i + a) = scatter is v := by
  rw [← uniform_weight_hessian, ← uniform_weight_hessian, hessian_translation]

theorem scatter_scale : scatter is (fun i => a*v i) = a*a*scatter is v := by
  have h : dot is (fun i => a*v i) (fun i => a*v i) = a*a*dot is v v := by
    unfold dot
    rw [← total_scale]
    exact total_congr is (fun i => imul_four_swap _ _ _ _)
  unfold scatter
  rw [h, total_scale]
  exact poly_eq_of_norm (values [size is,a,dot is v v,total is v])
    (var 0*(var 1*var 1*var 2)-var 1*var 3*(var 1*var 3))
    (var 1*var 1*(var 0*var 2-var 3*var 3)) rfl

theorem scatter_shifted_reference :
    size is * total is (fun i => (a-v i)*(a-v i)) =
      scatter is v + (size is*a-total is v)*(size is*a-total is v) := by
  have e := hessian_residual is (fun _ => 1) a v
  have d : dot is (fun _ => 1) v = total is v := total_congr is (fun _ => ione_mul _)
  have m : deviations is (fun _ => 1) v a = total is (fun i => (a-v i)*(a-v i)) :=
    total_congr is (fun _ => ione_mul _)
  rw [uniform_weight_hessian, d, m, total_constant, imul_one, imul_comm a] at e
  exact e

theorem stripe_scatter_zero (rank : I → Int) :
    scatter is (fun i => striped n w (rank i)) = 0 := by
  have h : ∀ i, striped n w (rank i) = fair n w := fun i => stripe_balance n w (rank i)
  have d : ∀ i, striped n w (rank i)*striped n w (rank i) = fair n w * fair n w := by
    intro i
    rw [h i]
  unfold scatter dot
  rw [total_congr is h, total_congr is d]
  exact scatter_constant is (fair n w)

theorem contiguous_scatter (rank : I → Int) :
    scatter is (fun i => contiguous w (rank i)) = (8*(w*w))*(8*(w*w))*scatter is rank := by
  have gap : ∀ i, contiguous w (rank i) = 8*(w*w)*rank i + contiguous w 0 := by
    intro i
    have e := contiguous_gap w 0 (rank i)
    have eq : rank i-0 = rank i := by
      rw [Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]
    rw [eq] at e
    rw [← e, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]
  have sq : ∀ i, contiguous w (rank i)*contiguous w (rank i) =
      (8*(w*w)*rank i + contiguous w 0)*(8*(w*w)*rank i + contiguous w 0) := by
    intro i
    rw [gap i]
  rw [← scatter_scale is (8*(w*w)) rank, ← scatter_translation is (contiguous w 0)
    (fun i => 8*(w*w)*rank i)]
  unfold scatter dot
  rw [total_congr is gap, total_congr is sq]

end ExactCert4.Systems

namespace ExactCert4.Systems.PPO

/-! ## PPO clipping

The ratio numerator r and both endpoints l and u use one scale.
The sign of the advantage determines which endpoint caps the objective.
-/

def clip (r l u : Int) := max l (min r u)
def surrogate (r l u A : Int) := min (r*A) (clip r l u * A)

private theorem max_lo {x y : Int} (h : x ≤ y) : max x y = y := by
  rw [Int.max_def, ite_eq_left h]

private theorem max_hi {x y : Int} (h : y ≤ x) : max x y = x := by
  rw [Int.max_def]
  by_cases e : x ≤ y
  · rw [ite_eq_left e, ile_antisymm e h]
  · rw [ite_eq_right e]

private theorem floor_le (x y : Int) : min x y ≤ x := by
  cases ile_total x y with
  | inl e => rw [min_left e]; exact ile_refl_af _
  | inr e => rw [min_right e]; exact e

private theorem floor_le_right (x y : Int) : min x y ≤ y := by
  rw [shared_swap]; exact floor_le _ _

private theorem mul_reverse {x y A : Int} (h : x ≤ y) (ha : A ≤ 0) : y*A ≤ x*A := by
  have p := imul_le_left (isub_nonneg_of_le h) ha
  rw [isub_mul, imul_zero] at p
  have q := iadd_le_iadd_af p (ile_refl_af (x*A))
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at q
  exact q

theorem clip_low {r l : Int} (h : r ≤ l) (u : Int) : clip r l u = l :=
  max_hi (ile_trans_af (floor_le _ _) h)

theorem clip_high {r l u : Int} (h : u ≤ r) (b : l ≤ u) : clip r l u = u := by
  rw [clip, min_right h, max_lo b]

theorem clip_middle {r l u : Int} (hl : l ≤ r) (hu : r ≤ u) : clip r l u = r := by
  rw [clip, min_left hu, max_lo hl]

theorem clip_range (r : Int) {l u : Int} (b : l ≤ u) : l ≤ clip r l u ∧ clip r l u ≤ u := by
  cases ile_total l (min r u) with
  | inl p => rw [clip, max_lo p]; exact ⟨p, floor_le_right _ _⟩
  | inr p => rw [clip, max_hi p]; exact ⟨ile_refl_af _, b⟩

theorem clip_repeat (r l u : Int) : clip (clip r l u) l u = clip r l u := by
  cases ile_total l u with
  | inl b => exact clip_middle (clip_range r b).1 (clip_range r b).2
  | inr b =>
    have e : clip r l u = l := max_hi (ile_trans_af (floor_le_right _ _) b)
    rw [e, clip_low (ile_refl_af l)]

theorem pessimistic (r l u A : Int) : surrogate r l u A ≤ r*A := floor_le _ _

theorem clipped_bound (r l u A : Int) : surrogate r l u A ≤ clip r l u*A :=
  floor_le_right _ _

theorem middle {r l u : Int} (hl : l ≤ r) (hu : r ≤ u) (A : Int) :
    surrogate r l u A = r*A := by
  rw [surrogate, clip_middle hl hu, min_left (ile_refl_af _)]

theorem low_nonneg {r l A : Int} (h : r ≤ l) (ha : 0 ≤ A) (u : Int) :
    surrogate r l u A = r*A := by
  rw [surrogate, clip_low h, min_left (imul_le_right ha h)]

theorem low_nonpos {r l A : Int} (h : r ≤ l) (ha : A ≤ 0) (u : Int) :
    surrogate r l u A = l*A := by
  rw [surrogate, clip_low h, min_right (mul_reverse h ha)]

theorem high_nonneg {r l u A : Int} (h : u ≤ r) (b : l ≤ u) (ha : 0 ≤ A) :
    surrogate r l u A = u*A := by
  rw [surrogate, clip_high h b, min_right (imul_le_right ha h)]

theorem high_nonpos {r l u A : Int} (h : u ≤ r) (b : l ≤ u) (ha : A ≤ 0) :
    surrogate r l u A = r*A := by
  rw [surrogate, clip_high h b, min_left (mul_reverse h ha)]

theorem positive_cap {l u A : Int} (b : l ≤ u) (ha : 0 ≤ A) (r : Int) :
    surrogate r l u A = min r u * A := by
  cases ile_total r u with
  | inl h =>
    rw [min_left h]
    cases ile_total r l with
    | inl p => exact low_nonneg p ha _
    | inr p => exact middle p h _
  | inr h => rw [high_nonneg h b ha, min_right h]

theorem negative_floor {A : Int} (ha : A ≤ 0) (r l u : Int) :
    surrogate r l u A = max l r * A := by
  cases ile_total r l with
  | inl h => rw [low_nonpos h ha, max_hi h]
  | inr h =>
    rw [max_lo h]
    have e : clip r l u ≤ r := by
      cases ile_total l (min r u) with
      | inl p => rw [clip, max_lo p]; exact floor_le _ _
      | inr p => rw [clip, max_hi p]; exact h
    exact min_left (mul_reverse e ha)

theorem endpoint_envelope {l u : Int} (b : l ≤ u) (r A : Int) :
    surrogate r l u A = min (r*A) (max (l*A) (u*A)) := by
  cases ile_total 0 A with
  | inl ha =>
    rw [positive_cap b ha, max_lo (imul_le_right ha b)]
    cases ile_total r u with
    | inl h => rw [min_left h, min_left (imul_le_right ha h)]
    | inr h => rw [min_right h, min_right (imul_le_right ha h)]
  | inr ha =>
    rw [negative_floor ha, max_hi (mul_reverse b ha)]
    cases ile_total r l with
    | inl h => rw [max_hi h, min_right (mul_reverse h ha)]
    | inr h => rw [max_lo h, min_left (mul_reverse h ha)]

theorem penalty (r l u A : Int) :
    r*A - surrogate r l u A = max 0 ((r-clip r l u)*A) := by
  rw [surrogate, isub_mul]
  cases ile_total (clip r l u*A) (r*A) with
  | inl h => rw [min_right h, max_lo (isub_nonneg_of_le h)]
  | inr h =>
    have e := iadd_le_iadd_af h (ile_refl_af (-(clip r l u*A)))
    rw [iadd_neg_right] at e
    rw [min_left h, isub_self, Int.sub_eq_add_neg, max_hi e]

theorem advantage_scale {k : Int} (hk : 0 ≤ k) (r l u A : Int) :
    surrogate r l u (k*A) = k*surrogate r l u A := by
  have e (x : Int) : x*(k*A) = k*(x*A) := by
    rw [← imul_assoc, imul_comm x k, imul_assoc]
  unfold surrogate
  rw [e, e]
  cases ile_total (r*A) (clip r l u*A) with
  | inl h => rw [min_left h, min_left (imul_le_left hk h)]
  | inr h => rw [min_right h, min_right (imul_le_left hk h)]

theorem advantage_superadditive (r l u A B : Int) :
    surrogate r l u A + surrogate r l u B ≤ surrogate r l u (A+B) := by
  apply shared_glb
  · rw [imul_add]
    exact iadd_le_iadd_af (pessimistic _ _ _ _) (pessimistic _ _ _ _)
  · rw [imul_add]
    exact iadd_le_iadd_af (clipped_bound _ _ _ _) (clipped_bound _ _ _ _)

theorem widen {l u a b : Int} (h : l ≤ u) (hl : a ≤ l) (hu : u ≤ b) (r A : Int) :
    surrogate r l u A ≤ surrogate r a b A := by
  have w := ile_trans_af hl (ile_trans_af h hu)
  rw [endpoint_envelope h, endpoint_envelope w]
  apply shared_glb (floor_le _ _)
  apply ile_trans_af (floor_le_right _ _)
  cases ile_total 0 A with
  | inl p =>
    rw [max_lo (imul_le_right p h), max_lo (imul_le_right p w)]
    exact imul_le_right p hu
  | inr p =>
    rw [max_hi (mul_reverse h p), max_hi (mul_reverse w p)]
    exact mul_reverse hl p

theorem ratio_concavity {l u : Int} (h : l ≤ u) {r s m : Int} (hm : r+s = 2*m) (A : Int) :
    surrogate r l u A + surrogate s l u A ≤ 2*surrogate m l u A := by
  rw [endpoint_envelope h, endpoint_envelope h, endpoint_envelope h, itwo_mul]
  have e := iadd_le_iadd_af (floor_le (r*A) (max (l*A) (u*A)))
    (floor_le (s*A) (max (l*A) (u*A)))
  rw [← iadd_mul, hm, itwo_mul, iadd_mul] at e
  cases ile_total (m*A) (max (l*A) (u*A)) with
  | inl p => rw [min_left p]; exact e
  | inr p =>
    rw [min_right p]
    exact iadd_le_iadd_af (floor_le_right _ _) (floor_le_right _ _)

theorem batch_bound {I : Type} (is : List I) (r A : I → Int) (l u : Int) :
    Finite.total is (fun i => surrogate (r i) l u (A i)) ≤
      Finite.total is (fun i => r i*A i) :=
  Finite.total_mono is (fun _ => pessimistic _ _ _ _)

end ExactCert4.Systems.PPO

namespace ExactCert4.Systems.W4A8
open Finite PExpr

/-! ## Asymmetric W4A8 accumulation

The same index list addresses both lanes. Repeated indices contribute
with their multiplicities. Scales can vary by group and the integer
bounds apply to every code and zero point in the unsigned formats.
-/

variable {I : Type}

def centered (u : I → Int) (z : Int) (i : I) := u i - z

def accum (is : List I) (u q : I → Int) (za zg : Int) :=
  dot is (centered u za) (centered q zg)

theorem total_join (is js : List I) (u : I → Int) :
    total (is ++ js) u = total is u + total js u := by
  induction is with
  | nil => exact (izero_add _).symm
  | cons i is ih =>
    change u i + total (is ++ js) u = u i + total is u + total js u
    rw [ih, iadd_assoc]

theorem centered_sum (is : List I) (u : I → Int) (z : Int) :
    total is (centered u z) = total is u - Int.ofNat is.length * z := by
  unfold centered
  rw [total_diff is u (fun _ => z), total_constant, size]

theorem dot_correction (is : List I) (u q : I → Int) (z : Int) :
    dot is (centered u z) q = dot is u q - z * total is q := by
  unfold dot centered
  rw [← total_scale, ← total_diff]
  exact total_congr is (fun i => isub_mul (u i) z (q i))

theorem asymmetric_factorisation (is : List I) (u q : I → Int) (za zg : Int) :
    accum is u q za zg =
      dot is u q - zg*total is u - za*total is q + Int.ofNat is.length * za * zg := by
  unfold accum
  rw [dot_correction, dot_comm, dot_correction, dot_comm is q u, centered_sum]
  exact poly_eq_of_norm (values [dot is u q, total is u, total is q, Int.ofNat is.length, za, zg])
    (var 0-var 5*var 1-var 4*(var 2-var 3*var 5))
    (var 0-var 5*var 1-var 4*var 2+var 3*var 4*var 5) rfl

theorem tile_merge (is js : List I) (u q : I → Int) (za zg : Int) :
    accum (is ++ js) u q za zg = accum is u q za zg + accum js u q za zg :=
  total_join is js _

theorem padding_neutral (is js : List I) (u q : I → Int) (za zg : Int)
    (h : ∀ i, i ∈ js → q i = zg) :
    accum (is ++ js) u q za zg = accum is u q za zg := by
  rw [tile_merge]
  have e : accum js u q za zg = 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      change (u j-za)*(q j-zg) + accum js u q za zg = 0
      rw [h j (.head _), isub_self, imul_zero, izero_add]
      exact ih (fun i hi => h i (.tail _ hi))
  rw [e, iadd_zero]

theorem rebase_codes (is : List I) (u q : I → Int) (za zg a b : Int) :
    accum is (fun i => u i+a) (fun i => q i+b) (za+a) (zg+b) = accum is u q za zg := by
  have e (x y s : Int) : x+s-(y+s) = x-y := by
    rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap, iadd_neg_right, iadd_zero]
    rfl
  apply total_congr
  intro i
  unfold centered
  rw [e, e]

theorem zero_point_drift (is : List I) (u q : I → Int) (za zg a b : Int) :
    accum is u q (za+a) (zg+b) - accum is u q za zg =
      Int.ofNat is.length*a*b - b*total is (centered u za) - a*total is (centered q zg) := by
  rw [asymmetric_factorisation, asymmetric_factorisation, centered_sum, centered_sum]
  exact poly_eq_of_norm
    (values [dot is u q, total is u, total is q, Int.ofNat is.length, za, zg, a, b])
    (var 0-(var 5+var 7)*var 1-(var 4+var 6)*var 2+var 3*(var 4+var 6)*(var 5+var 7) -
      (var 0-var 5*var 1-var 4*var 2+var 3*var 4*var 5))
    (var 3*var 6*var 7-var 7*(var 1-var 3*var 4)-var 6*(var 2-var 3*var 5)) rfl

theorem dequantised_dot (is : List I) (u q : I → Int) (za zg a b : Int) :
    dot is (fun i => a*(u i-za)) (fun i => b*(q i-zg)) = a*b*accum is u q za zg := by
  unfold accum dot
  rw [← total_scale]
  exact total_congr is (fun i => imul_four_swap a (u i-za) b (q i-zg))

/-- The activation zero point is shared. A group can choose its own weight
scale, weight zero point, and number of multiply-accumulates. -/
def grouped {G : Type} (gs : List G) (lanes : G → List I) (u q : I → Int)
    (za : Int) (zg scale : G → Int) :=
  total gs (fun g => scale g * accum (lanes g) u q za (zg g))

theorem grouped_factorisation {G : Type} (gs : List G) (lanes : G → List I)
    (u q : I → Int) (za : Int) (zg scale : G → Int) :
    grouped gs lanes u q za zg scale =
      total gs (fun g => scale g * (dot (lanes g) u q - zg g * total (lanes g) u)) -
        za * total gs (fun g => scale g * total (lanes g) (centered q (zg g))) := by
  unfold grouped
  rw [← total_scale, ← total_diff]
  apply total_congr
  intro g
  unfold accum
  rw [dot_correction, dot_comm, dot_correction, dot_comm _ q u, imul_sub,
    ← imul_assoc (scale g) za, imul_comm (scale g) za, imul_assoc]

def Code (limit x : Int) := 0 ≤ x ∧ x ≤ limit
def Bounded (limit x : Int) := -limit ≤ x ∧ x ≤ limit

private theorem reverse_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  apply ile_of_sub_nonneg
  rw [Int.sub_eq_add_neg, ineg_neg, iadd_comm]
  exact isub_nonneg_of_le h

theorem centered_range {a z n : Int} (ha : Code n a) (hz : Code n z) :
    Bounded n (a-z) := by
  have lo := iadd_le_iadd_af ha.1 (reverse_neg hz.2)
  have hi := iadd_le_iadd_af ha.2 (reverse_neg hz.1)
  rw [izero_add] at lo
  rw [show -(0 : Int) = 0 from rfl, iadd_zero] at hi
  exact ⟨lo,hi⟩

theorem range_neg {a n : Int} (h : Bounded n a) : Bounded n (-a) := by
  have e := reverse_neg h.1
  rw [ineg_neg] at e
  exact ⟨reverse_neg h.2,e⟩

private theorem range_positive_mul {a b m n : Int} (ha : Bounded m a)
    (hm : 0 ≤ m) (hb : Code n b) : Bounded (m*n) (a*b) := by
  have q := imul_le_left hm hb.2
  have e := imul_le_right hb.1 ha.1
  rw [ineg_mul] at e
  exact ⟨ile_trans_af (reverse_neg q) e, ile_trans_af (imul_le_right hb.1 ha.2) q⟩

theorem range_mul {a b m n : Int} (ha : Bounded m a) (hb : Bounded n b) :
    Bounded (m*n) (a*b) := by
  have hm : 0 ≤ m := by
    cases ile_total 0 a with
    | inl h => exact ile_trans_af h ha.2
    | inr h =>
      have e := reverse_neg h
      rw [show -(0 : Int) = 0 from rfl] at e
      exact ile_trans_af e (range_neg ha).2
  cases ile_total 0 b with
  | inl h => exact range_positive_mul ha hm ⟨h,hb.2⟩
  | inr h =>
    have e := reverse_neg h
    rw [show -(0 : Int) = 0 from rfl] at e
    have q := range_neg (range_positive_mul ha hm (n := n) ⟨e,(range_neg hb).2⟩)
    rw [imul_neg, ineg_neg] at q
    exact q

theorem range_sum (is : List I) (u : I → Int) (n : Int)
    (h : ∀ i, i ∈ is → Bounded n (u i)) :
    Bounded (Int.ofNat is.length * n) (total is u) := by
  induction is with
  | nil =>
    change Bounded (0*n) 0
    rw [izero_mul]
    exact ⟨ile_refl_af _,ile_refl_af _⟩
  | cons i is ih =>
    have hi := h i (.head _)
    have tail := ih (fun j hj => h j (.tail _ hj))
    change Bounded ((Int.ofNat is.length+1)*n) (u i + total is u)
    unfold Bounded
    rw [iadd_mul, ione_mul, iadd_comm _ n, ineg_add]
    exact ⟨iadd_le_iadd_af hi.1 tail.1, iadd_le_iadd_af hi.2 tail.2⟩

theorem accumulator_range (is : List I) (u q : I → Int) {za zg : Int}
    (hu : ∀ i, i ∈ is → Code 255 (u i)) (hq : ∀ i, i ∈ is → Code 15 (q i))
    (ha : Code 255 za) (hg : Code 15 zg) :
    Bounded (Int.ofNat is.length * 3825) (accum is u q za zg) := by
  apply range_sum
  intro i hi
  exact range_mul (centered_range (hu i hi) ha) (centered_range (hq i hi) hg)

theorem upper_attained (is : List I) :
    accum is (fun _ => 255) (fun _ => 15) 0 0 = Int.ofNat is.length * 3825 :=
  total_constant is 3825

theorem lower_attained (is : List I) :
    accum is (fun _ => 0) (fun _ => 15) 255 0 = -(Int.ofNat is.length * 3825) :=
  (total_congr is (f := fun _ => (0-255)*(15-0)) (g := fun _ => -3825)
    (fun _ => by decide)).trans ((total_constant is (-3825)).trans (imul_neg _ _))

private theorem cast_bound {m n : Nat} (e : m ≤ n) : Int.ofNat m ≤ Int.ofNat n := by
  induction e with
  | refl => exact ile_refl_af _
  | step n ih =>
    exact ile_trans_af ih ((izdiff_le_iff_nonneg _ _).2 ⟨1,rfl⟩)

/-- Static range certificate for a signed 32-bit accumulator. -/
theorem fits_int32 (is : List I) (u q : I → Int) {za zg : Int}
    (hu : ∀ i, i ∈ is → Code 255 (u i)) (hq : ∀ i, i ∈ is → Code 15 (q i))
    (ha : Code 255 za) (hg : Code 15 zg) (len : is.length ≤ 561433) :
    Bounded 2147483647 (accum is u q za zg) := by
  have ll : Int.ofNat is.length ≤ 561433 := cast_bound len
  have top : Int.ofNat is.length * 3825 ≤ 2147483647 :=
    ile_trans_af (imul_le_right (ile_nonneg_ofNat 3825) ll) (by decide)
  have e := accumulator_range is u q hu hq ha hg
  exact ⟨ile_trans_af (reverse_neg top) e.1, ile_trans_af e.2 top⟩

theorem first_overflow (is : List I) (len : is.length = 561434) :
    2147483647 < accum is (fun _ => 255) (fun _ => 15) 0 0 := by
  rw [upper_attained, len]
  exact (ilt_iff_exists_succ _ _).2 ⟨1402,rfl⟩

end ExactCert4.Systems.W4A8
