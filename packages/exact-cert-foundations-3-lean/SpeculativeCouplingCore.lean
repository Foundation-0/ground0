-- SPDX-License-Identifier: Apache-2.0
import OnlineSoftmaxMonoidCore

/-!
# Coupling two integer histograms

A common list supplies the coordinates of both histograms. Each position
is counted once, including repeated labels. The shared part sits on the
diagonal. The residual transport is the outer product of disjoint excesses.
-/

namespace ExactCert3.Coupling
open Online
open PExpr

theorem shared_bound (x y : Int) : min x y ≤ x := by
  cases ile_total x y with
  | inl h => rw [min_left h]; exact ile_refl_af _
  | inr h => rw [min_right h]; exact h

theorem shared_scale (x y : Int) {c : Int} (hc : 0 ≤ c) :
    min (c*x) (c*y) = c * min x y := by
  cases ile_total x y with
  | inl h => rw [min_left h, min_left (imul_le_left hc h)]
  | inr h => rw [min_right h, min_right (imul_le_left hc h)]

def excess (x y : Int) := max (x-y) 0

theorem shortfall {x y : Int} (h : y ≤ x) : excess x y = x-y :=
  peak_left (isub_nonneg_of_le h)

theorem covered {x y : Int} (h : x ≤ y) : excess x y = 0 := by
  have t := iadd_le_iadd_af h (ile_refl_af (-y))
  rw [iadd_neg_right] at t
  exact peak_right t

theorem excess_nonneg (x y : Int) : 0 ≤ excess x y := by
  rw [excess, peak_comm]; exact peak_bound _ _

theorem target_split (x y : Int) : min x y + max (x-y) 0 = x := by
  change min x y + excess x y = x
  cases ile_total x y with
  | inl h => rw [min_left h, covered h, iadd_zero]
  | inr h =>
    rw [min_right h, shortfall h, Int.sub_eq_add_neg, iadd_comm x,
      ← iadd_assoc, iadd_neg_right, izero_add]

theorem draft_split (x y : Int) : min x y + max (y-x) 0 = y := by
  rw [shared_swap]; exact target_split y x

theorem excess_complement (x y : Int) : excess x y = x - min x y := by
  apply iadd_left_cancel (k := min x y)
  rw [excess, target_split, Int.sub_eq_add_neg, iadd_comm x, ← iadd_assoc, iadd_neg_right, izero_add]

theorem excess_zero_iff (x y : Int) : excess x y = 0 ↔ x ≤ y := by
  constructor
  · intro h
    rw [excess_complement] at h
    exact ile_trans_af (show x ≤ min x y by
      have eq := isub_eq_zero_iff.mp h
      exact eq ▸ ile_refl_af x) (by rw [shared_swap]; exact shared_bound _ _)
  · exact covered

theorem exclusive (x y : Int) : excess x y * excess y x = 0 := by
  cases ile_total x y with
  | inl h => rw [covered h, izero_mul]
  | inr h => rw [covered h, imul_zero]

theorem excess_shift (x y c : Int) : excess (x+c) (y+c) = excess x y := by
  rw [excess_complement, shared_shift, excess_complement]
  exact poly_eq_of_norm (values [x,c,min x y])
    (var 0+var 1-(var 2+var 1)) (var 0-var 2) rfl

theorem excess_scale (x y : Int) {c : Int} (hc : 0 ≤ c) :
    excess (c*x) (c*y) = c * excess x y := by
  rw [excess_complement, shared_scale x y hc, excess_complement, imul_sub]

theorem residual_triangle (x y z : Int) : excess x z ≤ excess x y + excess y z := by
  apply peak_le
  · have h := iadd_le_iadd_af (peak_bound (x-y) 0) (peak_bound (y-z) 0)
    have e : x-y+(y-z) = x-z := poly_eq_of_norm (values [x,y,z])
      (var 0-var 1+(var 1-var 2)) (var 0-var 2) rfl
    rw [e] at h
    exact h
  · exact ile_add_nonneg (excess_nonneg _ _) (excess_nonneg _ _)

def distance (x y : Int) := max (x-y) (y-x)

theorem abs_split (x y : Int) : distance x y = excess x y + excess y x := by
  have d {a b : Int} (h : a ≤ b) : a-b ≤ b-a := by
    have t := iadd_le_iadd_af h (ile_refl_af (-b))
    rw [iadd_neg_right] at t
    exact ile_trans_af t (isub_nonneg_of_le h)
  cases ile_total x y with
  | inl h => rw [distance, peak_right (d h), covered h, shortfall h, izero_add]
  | inr h => rw [distance, peak_left (d h), covered h, shortfall h, iadd_zero]

theorem abs_triangle (x y z : Int) : distance x z ≤ distance x y + distance y z := by
  rw [abs_split, abs_split, abs_split, iadd_four_swap, iadd_comm (excess y x)]
  exact iadd_le_iadd_af (residual_triangle x y z) (residual_triangle z y x)

theorem abs_zero_iff (x y : Int) : distance x y = 0 ↔ x = y := by
  constructor
  · intro h
    have k (a b : Int) (e : max (a-b) (b-a) = 0) : a ≤ b :=
      (excess_zero_iff a b).mp (peak_right (e ▸ peak_bound (a-b) (b-a)))
    exact ile_antisymm (k x y h) (k y x ((peak_comm _ _).trans h))
  · intro h; rw [h, distance, isub_self, peak_idem]

theorem token_lossless (r x y : Int) : r * min x y + r * max (x-y) 0 = r*x := by
  rw [← imul_add, target_split]

theorem draft_budget (r x y : Int) : r * min x y + r * max (y-x) 0 = r*y := by
  rw [← imul_add, draft_split]

/-! ## Summation over a common finite alphabet -/

variable {α : Type}

open Finite

theorem total_append (p : α → Int) (xs ys : List α) :
    total (xs ++ ys) p = total xs p + total ys p := by
  induction xs with
  | nil => exact (izero_add _).symm
  | cons i xs ih => rw [List.cons_append, total, ih, total, iadd_assoc]

theorem total_nonneg {p : α → Int} (h : ∀ i, 0 ≤ p i) (xs : List α) : 0 ≤ total xs p := by
  induction xs with
  | nil => exact ile_refl_af _
  | cons i xs ih => exact ile_add_nonneg (h i) ih

def overlap (p q : α → Int) (xs : List α) := total xs (fun i => min (p i) (q i))
def tv (p q : α → Int) (xs : List α) := total xs (fun i => excess (p i) (q i))
def l1 (p q : α → Int) (xs : List α) := total xs (fun i => distance (p i) (q i))

theorem overlap_symm (p q : α → Int) (xs : List α) : overlap p q xs = overlap q p xs :=
  total_congr xs (fun _ => shared_swap _ _)

theorem overlap_self (p : α → Int) (xs : List α) : overlap p p xs = total xs p :=
  total_congr xs (fun _ => min_left (ile_refl_af _))

theorem overlap_nonneg {p q : α → Int} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (xs : List α) : 0 ≤ overlap p q xs :=
  total_nonneg (fun i => shared_glb (hp i) (hq i)) xs

theorem overlap_cap (p q : α → Int) (xs : List α) : overlap p q xs ≤ total xs p :=
  total_mono xs (fun _ => shared_bound _ _)

theorem maximal_diagonal {p q d : α → Int} (hp : ∀ i, d i ≤ p i)
    (hq : ∀ i, d i ≤ q i) (xs : List α) : total xs d ≤ overlap p q xs :=
  total_mono xs (fun i => shared_glb (hp i) (hq i))

theorem overlap_scale (p q : α → Int) {c : Int} (hc : 0 ≤ c) (xs : List α) :
    overlap (fun i => c*p i) (fun i => c*q i) xs = c * overlap p q xs :=
  (total_congr xs (fun i => shared_scale (p i) (q i) hc)).trans (total_scale _ _ _)

theorem tv_nonneg (p q : α → Int) (xs : List α) : 0 ≤ tv p q xs :=
  total_nonneg (fun _ => excess_nonneg _ _) xs

theorem tv_split (p q : α → Int) (xs : List α) :
    overlap p q xs + tv p q xs = total xs p := by
  unfold overlap tv
  rw [← total_add]
  exact total_congr xs (fun _ => target_split _ _)

theorem tv_residual (p q : α → Int) (xs : List α) :
    tv p q xs = total xs p - overlap p q xs := by
  rw [← tv_split p q, Int.sub_eq_add_neg, iadd_comm (overlap p q xs), iadd_assoc,
      iadd_neg_right, iadd_zero]

theorem tv_balance {p q : α → Int} {xs : List α} (h : total xs p = total xs q) :
    tv p q xs = tv q p xs := by
  rw [tv_residual, tv_residual, h, overlap_symm]

theorem rejection_mass {p q : α → Int} {xs : List α} {z : Int}
    (hp : total xs p = z) (hq : total xs q = z) :
    tv p q xs = z - overlap p q xs ∧ tv q p xs = z - overlap p q xs := by
  rw [tv_residual, tv_residual, hp, hq, overlap_symm q p]
  exact ⟨rfl,rfl⟩

theorem tv_upper {p q : α → Int} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (xs : List α) : tv p q xs ≤ total xs p := by
  have h := iadd_le_iadd_af (overlap_nonneg hp hq xs) (ile_refl_af (tv p q xs))
  rw [izero_add, tv_split] at h
  exact h

theorem tv_triangle (p q r : α → Int) (xs : List α) :
    tv p r xs ≤ tv p q xs + tv q r xs := by
  unfold tv
  rw [← total_add]
  exact total_mono xs (fun _ => residual_triangle _ _ _)

theorem tv_identity (p : α → Int) (xs : List α) : tv p p xs = 0 := by
  rw [tv_residual, overlap_self, isub_self]

theorem tv_shift (p q c : α → Int) (xs : List α) :
    tv (fun i => p i + c i) (fun i => q i + c i) xs = tv p q xs :=
  total_congr xs (fun _ => excess_shift _ _ _)

theorem tv_scale (p q : α → Int) {c : Int} (hc : 0 ≤ c) (xs : List α) :
    tv (fun i => c*p i) (fun i => c*q i) xs = c * tv p q xs :=
  (total_congr xs (fun i => excess_scale (p i) (q i) hc)).trans (total_scale _ _ _)

theorem tv_partition (p q : α → Int) (xs ys : List α) :
    tv p q (xs ++ ys) = tv p q xs + tv p q ys := total_append _ _ _

theorem l1_both_directions (p q : α → Int) (xs : List α) :
    l1 p q xs = tv p q xs + tv q p xs :=
  (total_congr xs (fun i => abs_split (p i) (q i))).trans (total_add _ _ _)

theorem l1_twice_tv {p q : α → Int} {xs : List α} (h : total xs p = total xs q) :
    l1 p q xs = 2 * tv p q xs := by
  rw [l1_both_directions, itwo_mul, tv_balance h]

theorem l1_triangle (p q r : α → Int) (xs : List α) :
    l1 p r xs ≤ l1 p q xs + l1 q r xs := by
  unfold l1
  rw [← total_add]
  exact total_mono xs (fun _ => abs_triangle _ _ _)

theorem l1_symm (p q : α → Int) (xs : List α) : l1 p q xs = l1 q p xs := by
  rw [l1_both_directions, l1_both_directions, iadd_comm]

theorem l1_nonneg (p q : α → Int) (xs : List α) : 0 ≤ l1 p q xs := by
  rw [l1_both_directions]
  exact ile_add_nonneg (tv_nonneg _ _ _) (tv_nonneg _ _ _)

theorem l1_upper {p q : α → Int} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (xs : List α) : l1 p q xs ≤ total xs p + total xs q := by
  rw [l1_both_directions]
  exact iadd_le_iadd_af (tv_upper hp hq _) (tv_upper hq hp _)

/-! ## Finite kernels and both marginals of the transport -/

abbrev Pair := Int × Int

def balanced (xs : List Pair) (z : Int) :=
  tv Prod.fst Prod.snd xs = z - overlap Prod.fst Prod.snd xs ∧
  tv Prod.snd Prod.fst xs = z - overlap Prod.fst Prod.snd xs

theorem binary_balance (a b c d z : Int) (hp : a+b = z) (hq : c+d = z) :
    balanced [(a,c),(b,d)] z := by
  apply rejection_mass
  · change a+(b+0) = z; rw [iadd_zero, hp]
  · change c+(d+0) = z; rw [iadd_zero, hq]

theorem ternary_balance (a b c d e f z : Int) (hp : a+b+c = z) (hq : d+e+f = z) :
    balanced [(a,d),(b,e),(c,f)] z := by
  apply rejection_mass
  · change a+(b+(c+0)) = z; rw [iadd_zero, ← iadd_assoc, hp]
  · change d+(e+(f+0)) = z; rw [iadd_zero, ← iadd_assoc, hq]

theorem quaternary_balance (a b c d e f g h z : Int)
    (hp : a+b+c+d = z) (hq : e+f+g+h = z) :
    balanced [(a,e),(b,f),(c,g),(d,h)] z := by
  apply rejection_mass
  · change a+(b+(c+(d+0))) = z; rw [iadd_zero, ← iadd_assoc, ← iadd_assoc, hp]
  · change e+(f+(g+(h+0))) = z; rw [iadd_zero, ← iadd_assoc, ← iadd_assoc, hq]

structure Law (xs : List α) (p q : α → Int) (z : Int) : Prop where
  positive : 0 < z
  target : ∀ i, 0 ≤ p i
  draft : ∀ i, 0 ≤ q i
  targetSum : total xs p = z
  draftSum : total xs q = z

variable {xs : List α} {p q : α → Int} {z : Int}

theorem reverse_law (a : Law xs p q z) : Law xs q p z :=
  ⟨a.positive,a.draft,a.target,a.draftSum,a.targetSum⟩

theorem identical_accept (a : Law xs p q z) (h : p = q) : overlap p q xs = z := by
  rw [← h, overlap_self, a.targetSum]

theorem accept_interval (a : Law xs p q z) : 0 ≤ overlap p q xs ∧ overlap p q xs ≤ z :=
  ⟨overlap_nonneg a.target a.draft xs, a.targetSum ▸ overlap_cap p q xs⟩

theorem reject_interval (a : Law xs p q z) : 0 ≤ tv p q xs ∧ tv p q xs ≤ z :=
  ⟨tv_nonneg _ _ _, a.targetSum ▸ tv_upper a.target a.draft xs⟩

theorem accept_all_iff (a : Law xs p q z) : overlap p q xs = z ↔ tv p q xs = 0 := by
  rw [tv_residual, a.targetSum]
  exact ⟨fun h => isub_eq_zero_iff.mpr h.symm, fun h => (isub_eq_zero_iff.mp h).symm⟩

theorem reject_all_iff (a : Law xs p q z) : tv p q xs = z ↔ overlap p q xs = 0 := by
  have e := (tv_split p q xs).trans a.targetSum
  constructor
  · intro h; rw [h] at e; exact iadd_right_cancel (e.trans (izero_add _).symm)
  · intro h; rw [h, izero_add] at e; exact e

/-- Row i is the proposed token and column j the emitted token.
The common multiplier is the rejection mass. -/
def transport (p q : α → Int) (i j : α) :=
  excess (q i) (p i) * excess (p j) (q j)

theorem transport_nonneg (i j : α) : 0 ≤ transport p q i j :=
  imul_nonneg_af (excess_nonneg _ _) (excess_nonneg _ _)

theorem transport_diagonal (i : α) : transport p q i i = 0 := exclusive _ _

theorem transport_transpose (i j : α) : transport p q i j = transport q p j i := imul_comm _ _

theorem transport_row (i : α) : total xs (transport p q i) = tv p q xs * excess (q i) (p i) :=
  (total_scale xs (excess (q i) (p i)) (fun j => excess (p j) (q j))).trans (imul_comm _ _)

theorem transport_column (j : α) :
    total xs (fun i => transport p q i j) = tv q p xs * excess (p j) (q j) :=
  (total_congr xs (fun i => transport_transpose (p := p) (q := q) i j)).trans (transport_row j)

theorem row_conservation (i : α) :
    tv p q xs * min (p i) (q i) + total xs (transport p q i) = tv p q xs * q i := by
  rw [transport_row]
  exact draft_budget _ _ _

theorem lossless_resampling (a : Law xs p q z) (i : α) :
    (z-overlap p q xs) * min (p i) (q i) + total xs (fun j => transport p q j i) =
      (z-overlap p q xs) * p i := by
  rw [transport_column, (rejection_mass a.targetSum a.draftSum).2]
  exact token_lossless _ _ _

theorem transport_total (a : Law xs p q z) :
    total xs (fun i => total xs (transport p q i)) = tv p q xs * tv p q xs := by
  have e : total xs (fun i => total xs (transport p q i)) = tv p q xs * tv q p xs :=
    (total_congr xs (fun i => transport_row (p := p) (q := q) (xs := xs) i)).trans
      (total_scale _ _ _)
  rw [e, tv_balance (a.draftSum.trans a.targetSum.symm)]

theorem transport_two_hops (i j k : α) : transport p q i j * transport p q j k = 0 := by
  unfold transport
  rw [imul_assoc, ← imul_assoc (excess (p j) (q j)), exclusive, izero_mul, imul_zero]

theorem off_diagonal_required {d : α → Int} (hp : ∀ i, d i ≤ p i) (hq : ∀ i, d i ≤ q i) :
    tv p q xs ≤ total xs p - total xs d := by
  apply ile_of_sub_nonneg
  have e : total xs p - total xs d - tv p q xs = overlap p q xs - total xs d := by
    rw [← tv_split p q xs]
    exact poly_eq_of_norm (values [overlap p q xs,tv p q xs,total xs d])
      (var 0+var 1-var 2-var 1) (var 0-var 2) rfl
  rw [e]; exact isub_nonneg_of_le (maximal_diagonal hp hq xs)

/-! ## Continuation through a sequence of accepted proposals

At a fixed accepted prefix, each entry is the next conditional acceptance
mass. All stages use denominator z. Early stops carry the remaining powers
of z so that length, tail and stop masses share a single denominator.
-/

def valid (z : Int) : List Int → Prop
  | [] => True
  | x::t => (0 ≤ x ∧ x ≤ z) ∧ valid z t

def survive : List Int → Int
  | [] => 1
  | x::t => x * survive t

def capacity (z : Int) (a : List Int) := pow z a.length

def stopped (z : Int) : List Int → Int
  | [] => 0
  | x::t => (z-x) * capacity z t + x * stopped z t

def lengthMass (z : Int) : List Int → Int
  | [] => 0
  | x::t => x * (capacity z t + lengthMass z t)

theorem capacity_step (z x : Int) (t : List Int) :
    capacity z (x::t) = z * capacity z t := imul_comm _ _

theorem capacity_nonneg (hz : 0 ≤ z) (a : List Int) : 0 ≤ capacity z a := by
  induction a with
  | nil => exact ile_nonneg_ofNat 1
  | cons x t ih => rw [capacity_step]; exact imul_nonneg_af hz ih

theorem survive_append (a b : List Int) : survive (a ++ b) = survive a * survive b := by
  induction a with
  | nil => exact (ione_mul _).symm
  | cons x t ih => rw [List.cons_append, survive, ih, survive, imul_assoc]

theorem survive_nonneg {a : List Int} (h : valid z a) : 0 ≤ survive a := by
  induction a with
  | nil => exact ile_nonneg_ofNat 1
  | cons x t ih => exact imul_nonneg_af h.1.1 (ih h.2)

theorem stopped_nonneg (hz : 0 ≤ z) {a : List Int} (h : valid z a) : 0 ≤ stopped z a := by
  induction a with
  | nil => exact ile_refl_af _
  | cons x t ih =>
    exact ile_add_nonneg
      (imul_nonneg_af (isub_nonneg_of_le h.1.2) (capacity_nonneg hz t))
      (imul_nonneg_af h.1.1 (ih h.2))

theorem stopping_partition (z : Int) (a : List Int) :
    stopped z a + survive a = capacity z a := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    rw [stopped, survive, iadd_assoc, ← imul_add, ih, ← iadd_mul, capacity_step,
        Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem survival_bound (hz : 0 ≤ z) {a : List Int} (h : valid z a) :
    survive a ≤ capacity z a := by
  have u := iadd_le_iadd_af (stopped_nonneg hz h) (ile_refl_af (survive a))
  rw [izero_add, stopping_partition] at u
  exact u

theorem tail_monotone {a : List Int} {x : Int} (h : valid z (x::a)) :
    survive (x::a) ≤ z * survive a := imul_le_right (survive_nonneg h.2) h.1.2

theorem prefix_bound (hz : 0 ≤ z) {a b : List Int} (ha : valid z a) (hb : valid z b) :
    survive (a ++ b) ≤ survive a * capacity z b := by
  rw [survive_append]; exact imul_le_left (survive_nonneg ha) (survival_bound hz hb)

theorem length_nonneg (hz : 0 ≤ z) {a : List Int} (h : valid z a) :
    0 ≤ lengthMass z a := by
  induction a with
  | nil => exact ile_refl_af _
  | cons x t ih =>
    exact imul_nonneg_af h.1.1 (ile_add_nonneg (capacity_nonneg hz _) (ih h.2))

theorem length_lower (hz : 0 ≤ z) {x : Int} {t : List Int} (h : valid z (x::t)) :
    x * capacity z t ≤ lengthMass z (x::t) := by
  have u := iadd_le_iadd_af (ile_refl_af (capacity z t)) (length_nonneg hz h.2)
  rw [iadd_zero] at u
  exact imul_le_left h.1.1 u

theorem length_upper (hz : 0 ≤ z) {a : List Int} (h : valid z a) :
    lengthMass z a ≤ Int.ofNat a.length * capacity z a := by
  induction a with
  | nil => exact ile_refl_af 0
  | cons x t ih =>
    have v := imul_le_left h.1.1 (iadd_le_iadd_af (ile_refl_af (capacity z t)) (ih h.2))
    have u := imul_le_right
      (ile_add_nonneg (capacity_nonneg hz t)
        (imul_nonneg_af (ile_nonneg_ofNat t.length) (capacity_nonneg hz t))) h.1.2
    apply ile_trans_af v
    apply ile_trans_af u
    rw [capacity_step]
    change _ ≤ (Int.ofNat t.length + 1) * (z * capacity z t)
    rw [iadd_mul, ione_mul, imul_add, ← imul_assoc z, imul_comm z (Int.ofNat t.length),
      imul_assoc, iadd_comm]
    exact ile_refl_af _

theorem markov_length_bound (hz : 0 ≤ z) {a : List Int} (h : valid z a) :
    Int.ofNat a.length * survive a ≤ lengthMass z a := by
  induction a with
  | nil => exact ile_refl_af 0
  | cons x t ih =>
    have u := imul_le_left h.1.1 (iadd_le_iadd_af (survival_bound hz h.2) (ih h.2))
    change (Int.ofNat t.length + 1) * (x*survive t) ≤ _
    rw [iadd_mul, ione_mul, ← imul_assoc, imul_comm (Int.ofNat t.length) x,
        imul_assoc, iadd_comm, ← imul_add]
    exact u

theorem zero_first_stop (z : Int) (t : List Int) : stopped z (0::t) = capacity z (0::t) := by
  have h := stopping_partition z (0::t)
  rw [survive, izero_mul, iadd_zero] at h; exact h

theorem two_step_length (x y z : Int) : lengthMass z [x,y] = x*z + x*y := by
  rw [lengthMass, lengthMass, lengthMass, capacity_step, iadd_zero]
  change x*(z*1+y*1) = _
  rw [imul_one, imul_one, imul_add]

theorem two_step_accept (a : Law xs p q z) {r s : α → Int} (b : Law xs r s z) :
    survive [overlap p q xs, overlap r s xs] ≤ z * overlap p q xs := by
  rw [survive, survive, survive, imul_one, imul_comm z]
  exact imul_le_left (accept_interval a).1 (accept_interval b).2

/-! ## Token-dependent Markov transitions

After each acceptance the token selects the next state. Both survival and
expected count at horizon n have denominator zⁿ. The count recursion credits
one token immediately and then counts the rest from the selected state.
-/

structure Chain (α σ : Type) (z : Int) where
  alphabet : List α
  target : σ → α → Int
  draft : σ → α → Int
  next : σ → α → σ
  law : ∀ s, Law alphabet (target s) (draft s) z

namespace Chain
variable {σ : Type} (M : Chain α σ z)

def transfer (f : σ → Int) (s : σ) :=
  total M.alphabet (fun i => f (M.next s i) * min (M.target s i) (M.draft s i))

theorem transfer_mono {f g : σ → Int} (h : ∀ t, f t ≤ g t) (s : σ) :
    M.transfer f s ≤ M.transfer g s :=
  total_mono _ (fun i => imul_le_right (shared_glb ((M.law s).target i)
    ((M.law s).draft i)) (h (M.next s i)))

theorem transfer_linear {f g u : σ → Int} {c : Int} (h : ∀ t, u t = c*f t + g t) (s : σ) :
    M.transfer u s = c*M.transfer f s + M.transfer g s := by
  unfold transfer
  rw [← total_scale, ← total_add]
  apply total_congr; intro i
  rw [h, iadd_mul, imul_assoc]

def survival : Nat → σ → Int
  | 0 => fun _ => 1
  | n+1 => M.transfer (survival n)

theorem survival_one (s : σ) :
    M.survival 1 s = overlap (M.target s) (M.draft s) M.alphabet :=
  total_congr _ (fun _ => ione_mul _)

theorem survival_nonneg (n : Nat) (s : σ) : 0 ≤ M.survival n s := by
  induction n generalizing s with
  | zero => exact ile_nonneg_ofNat 1
  | succ n ih =>
    exact total_nonneg (fun i => imul_nonneg_af (ih (M.next s i))
      (shared_glb ((M.law s).target i) ((M.law s).draft i))) M.alphabet

theorem survival_ratio {c : Int} (cap : ∀ s, overlap (M.target s) (M.draft s) M.alphabet ≤ c)
    (n : Nat) (s : σ) : M.survival (n+1) s ≤ M.survival n s * c := by
  induction n generalizing s with
  | zero => rw [survival_one, survival, ione_mul]; exact cap s
  | succ n ih =>
    apply ile_trans_af (M.transfer_mono ih s)
    rw [imul_comm _ c, survival, transfer, transfer, ← total_scale]
    apply total_mono; intro i
    rw [imul_comm _ c, imul_assoc]; exact ile_refl_af _

theorem geometric_survival {c : Int} (cap : ∀ s, overlap (M.target s) (M.draft s) M.alphabet ≤ c)
    (n : Nat) (s : σ) : M.survival n s ≤ pow c n := by
  induction n with
  | zero => exact ile_refl_af 1
  | succ n ih =>
    have hc := ile_trans_af (accept_interval (M.law s)).1 (cap s)
    exact ile_trans_af (M.survival_ratio cap n s) (imul_le_right hc ih)

theorem survival_interval (n : Nat) (s : σ) :
    0 ≤ M.survival n s ∧ M.survival n s ≤ pow z n :=
  ⟨M.survival_nonneg n s, M.geometric_survival (fun t => (accept_interval (M.law t)).2) n s⟩

def countMass : Nat → σ → Int
  | 0 => fun _ => 0
  | n+1 => M.transfer (fun t => pow z n + countMass n t)

theorem count_increment (n : Nat) (s : σ) :
    M.countMass (n+1) s = z*M.countMass n s + M.survival (n+1) s := by
  induction n generalizing s with
  | zero =>
    rw [countMass, countMass, imul_zero, izero_add, survival]
    apply total_congr; intro i
    rfl
  | succ n ih =>
    rw [countMass, countMass, survival]
    apply M.transfer_linear; intro t
    rw [countMass] at ih
    rw [pow, ih, imul_comm (pow z n), ← iadd_assoc, ← imul_add]

def tailSum (z : Int) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => z*tailSum z f n + f (n+1)

theorem expected_tail_sum (s : σ) (n : Nat) :
    M.countMass n s = tailSum z (fun k => M.survival k s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count_increment, ih, tailSum]

theorem expected_geometric {c : Int} (cap : ∀ s, overlap (M.target s) (M.draft s) M.alphabet ≤ c)
    (n : Nat) (s : σ) : M.countMass n s ≤ tailSum z (pow c) n := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    rw [count_increment, tailSum]
    have hz := ile_trans_af (ile_nonneg_ofNat 1) (M.law s).positive
    exact iadd_le_iadd_af (imul_le_left hz ih) (M.geometric_survival cap _ _)

end Chain

/-! ## Greedy order and changes of temperature -/

theorem shift_order (a b c : Int) : a+c ≤ b+c ↔ a ≤ b := by
  constructor
  · intro h
    have t := iadd_le_iadd_af h (ile_refl_af (-c))
    rw [iadd_assoc, iadd_assoc, iadd_neg_right, iadd_zero, iadd_zero] at t
    exact t
  · exact fun h => iadd_le_iadd_af h (ile_refl_af c)

theorem positive_order (a b : Int) {c : Int} (hc : 0 < c) : c*a ≤ c*b ↔ a ≤ b := by
  have g : 0 ≤ c := ile_trans_af (ile_nonneg_ofNat 1) hc
  constructor
  · intro h
    cases ile_total a b with
    | inl e => exact e
    | inr e =>
      have nz : c ≠ 0 := by
        obtain ⟨k,hk⟩ := (ilt_iff_exists_succ 0 c).mp hc
        rw [izero_add] at hk
        rw [hk]
        intro he
        cases he
      have eq := imul_cancel_ne_zero_af nz (ile_antisymm h (imul_le_left g e))
      rw [eq]; exact ile_refl_af _
  · exact imul_le_left g

theorem positive_ties (a b : Int) {c : Int} (hc : 0 < c) : c*a = c*b ↔ a = b := by
  constructor
  · intro h
    exact ile_antisymm ((positive_order a b hc).mp (by rw [h]; exact ile_refl_af _))
      ((positive_order b a hc).mp (by rw [h]; exact ile_refl_af _))
  · exact congrArg (fun u => c*u)

def greedy (p : α → Int) (i : α) := ∀ j, p j ≤ p i

theorem greedy_shift (p : α → Int) (i : α) (c : Int) :
    greedy (fun j => p j + c) i ↔ greedy p i :=
  ⟨fun h j => (shift_order _ _ c).mp (h j), fun h j => (shift_order _ _ c).mpr (h j)⟩

theorem greedy_scale (p : α → Int) (i : α) {c : Int} (hc : 0 < c) :
    greedy (fun j => c * p j) i ↔ greedy p i :=
  ⟨fun h j => (positive_order _ _ hc).mp (h j), fun h j => (positive_order _ _ hc).mpr (h j)⟩

theorem greedy_tie {i j : α} (hi : greedy p i) (hj : greedy p j) : p i = p j :=
  ile_antisymm (hj i) (hi j)

theorem greedy_draft_bound {i : α} (hi : greedy q i) (j : α) :
    p j - p i ≤ excess (p j) (q j) + excess (q i) (p i) := by
  have h := iadd_le_iadd_af (hi j) (ile_refl_af (-p i))
  have u := iadd_le_iadd_af (peak_bound (p j-q j) 0) (ile_trans_af h (peak_bound (q i-p i) 0))
  have e : p j-q j+(q j-p i) = p j-p i :=
    poly_eq_of_norm (values [p j,q j,p i]) (var 0-var 1+(var 1-var 2)) (var 0-var 2) rfl
  change p j-q j+(q j-p i) ≤ _ at u
  rw [e] at u
  exact u

/-! ## Top-k and nucleus prefixes

The input lists are in rank order. All conservation statements hold for
any order, and monotonicity of retained mass needs only nonnegative weights.
-/

def sum (a : List Int) := total a id

def first : Nat → List Int → List Int
  | 0,_ => []
  | _+1,[] => []
  | k+1,x::t => x :: first k t

def rest : Nat → List Int → List Int
  | 0,a => a
  | _+1,[] => []
  | k+1,_::t => rest k t

def weights : List Int → Prop
  | [] => True
  | x::t => 0 ≤ x ∧ weights t

theorem sum_cons (x : Int) (t : List Int) : sum (x::t) = x+sum t := rfl

theorem sum_nonneg {a : List Int} (h : weights a) : 0 ≤ sum a := by
  induction a with
  | nil => exact ile_refl_af _
  | cons x t ih => exact ile_add_nonneg h.1 (ih h.2)

theorem top_recombine (k : Nat) (a : List Int) : first k a ++ rest k a = a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    cases a with
    | nil => rfl
    | cons x t => exact congrArg (List.cons x) (ih t)

theorem top_conservation (k : Nat) (a : List Int) :
    sum (first k a) + sum (rest k a) = sum a := by
  unfold sum
  rw [← total_append, top_recombine]

theorem top_full (a : List Int) : first a.length a = a := by
  induction a with
  | nil => rfl
  | cons x t ih => exact congrArg (List.cons x) ih

theorem top_nested {k m : Nat} (h : k ≤ m) (a : List Int) :
    first k (first m a) = first k a := by
  induction k generalizing m a with
  | zero => rfl
  | succ k ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero k h)
    | succ m =>
      cases a with
      | nil => rfl
      | cons x t => exact congrArg (List.cons x) (ih (Nat.le_of_succ_le_succ h) t)

theorem top_weights {a : List Int} (h : weights a) (k : Nat) : weights (first k a) := by
  induction k generalizing a with
  | zero => exact True.intro
  | succ k ih =>
    cases a with
    | nil => exact True.intro
    | cons x t => exact ⟨h.1,ih h.2⟩

theorem tail_weights {a : List Int} (h : weights a) (k : Nat) : weights (rest k a) := by
  induction k generalizing a with
  | zero => exact h
  | succ k ih =>
    cases a with
    | nil => exact True.intro
    | cons x t => exact ih h.2

theorem top_bound {a : List Int} (h : weights a) (k : Nat) : sum (first k a) ≤ sum a := by
  have e := iadd_le_iadd_af (ile_refl_af (sum (first k a))) (sum_nonneg (tail_weights h k))
  rw [iadd_zero, top_conservation] at e
  exact e

theorem top_monotone {a : List Int} (h : weights a) {k m : Nat} (g : k ≤ m) :
    sum (first k a) ≤ sum (first m a) := by
  have e := top_bound (top_weights h m) k
  rw [top_nested g] at e
  exact e

theorem tail_antitone {a : List Int} (h : weights a) {k m : Nat} (g : k ≤ m) :
    sum (rest m a) ≤ sum (rest k a) := by
  apply (shift_order _ _ (sum (first k a))).mp
  rw [iadd_comm, iadd_comm (sum (rest k a)), top_conservation]
  have u := iadd_le_iadd_af (top_monotone h g) (ile_refl_af (sum (rest m a)))
  rw [top_conservation] at u
  exact u

theorem prefix_append (a b : List Int) : first a.length (a ++ b) = a := by
  induction a with
  | nil => rfl
  | cons x t ih => exact congrArg (List.cons x) ih

/-- Stop before the next symbol as soon as the remaining threshold is
nonpositive. A threshold above total mass consumes the whole list. -/
def cutoff (t : Int) : List Int → Nat
  | [] => 0
  | x::a => if t ≤ 0 then 0 else cutoff (t-x) a + 1

def nucleus (t : Int) (a : List Int) := first (cutoff t a) a

theorem cutoff_zero {t : Int} (h : t ≤ 0) (a : List Int) : cutoff t a = 0 := by
  cases a with
  | nil => rfl
  | cons x a => rw [cutoff, ite_eq_left h]

theorem cutoff_length (t : Int) (a : List Int) : cutoff t a ≤ a.length := by
  induction a generalizing t with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    by_cases h : t ≤ 0
    · rw [cutoff_zero h]; exact Nat.zero_le _
    · rw [cutoff, ite_eq_right h]; exact Nat.succ_le_succ (ih _)

theorem cutoff_mono {t u : Int} (h : t ≤ u) (a : List Int) : cutoff t a ≤ cutoff u a := by
  induction a generalizing t u with
  | nil => exact Nat.le_refl _
  | cons x a ih =>
    by_cases g : t ≤ 0
    · rw [cutoff_zero g]; exact Nat.zero_le _
    · have k : ¬u ≤ 0 := fun e => g (ile_trans_af h e)
      rw [cutoff, cutoff, ite_eq_right g, ite_eq_right k]
      exact Nat.succ_le_succ (ih (iadd_le_iadd_af h (ile_refl_af (-x))))

theorem threshold_step (x y t : Int) : t ≤ x+y ↔ t-x ≤ y := by
  have e := shift_order t (x+y) (-x)
  rw [iadd_comm x y, iadd_assoc, iadd_neg_right, iadd_zero] at e
  rw [iadd_comm x y]; exact e.symm

theorem nucleus_reaches {a : List Int} {t : Int} (h : t ≤ sum a) : t ≤ sum (nucleus t a) := by
  induction a generalizing t with
  | nil => exact h
  | cons x a ih =>
    by_cases g : t ≤ 0
    · rw [nucleus, cutoff_zero g]; exact g
    · rw [nucleus, cutoff, ite_eq_right g, first, sum_cons]
      exact (threshold_step _ _ _).mpr (ih ((threshold_step _ _ _).mp h))

theorem cutoff_minimal {a : List Int} {t : Int} {k : Nat} (h : t ≤ sum (first k a)) :
    cutoff t a ≤ k := by
  induction k generalizing a t with
  | zero => rw [cutoff_zero (show t ≤ 0 from h)]; exact Nat.le_refl _
  | succ k ih =>
    cases a with
    | nil => exact Nat.zero_le _
    | cons x a =>
      by_cases g : t ≤ 0
      · rw [cutoff_zero g]; exact Nat.zero_le _
      · rw [cutoff, ite_eq_right g]
        exact Nat.succ_le_succ (ih ((threshold_step _ _ _).mp h))

theorem nucleus_conservation (t : Int) (a : List Int) :
    sum (nucleus t a) + sum (rest (cutoff t a) a) = sum a := top_conservation _ _

theorem nucleus_monotone {a : List Int} (h : weights a) {t u : Int} (g : t ≤ u) :
    sum (nucleus t a) ≤ sum (nucleus u a) := top_monotone h (cutoff_mono g _)

theorem nucleus_nested (a : List Int) {t u : Int} (h : t ≤ u) :
    first (cutoff t a) (nucleus u a) = nucleus t a := top_nested (cutoff_mono h a) a

theorem nucleus_cap {a : List Int} (h : weights a) {t : Int} {k : Nat}
    (g : t ≤ sum (first k a)) : sum (nucleus t a) ≤ sum (first k a) :=
  top_monotone h (cutoff_minimal g)

end ExactCert3.Coupling
