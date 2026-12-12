/- SPDX-License-Identifier: Apache-2.0 -/
import SymplecticCore

/-!
A transport certificate is a feasible matrix together with row and column prices.
The cost gap is exactly the mass-weighted sum of the price slacks. For speculative
decoding the diagonal of a maximal coupling records the accepted proposals.
-/

open ExactCert
namespace ExactCert.Transport

variable {m n : Nat} {D : Int}

/-- The first index of a nonempty finite type. -/
def firstIndex {k : Nat} : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩

/-- Finite sums include the empty domain. -/
def total : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f firstIndex + total (fun i => f i.succ)

theorem total_ext {f g : Fin n → Int} (h : ∀ i, f i = g i) : total f = total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, h firstIndex, ih (f := fun i => f i.succ)
      (g := fun i => g i.succ) (fun i => h i.succ)]

theorem total_zero (n : Nat) : total (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total, ih, iadd_zero]

theorem total_add (f g : Fin n → Int) :
    total (fun i => f i + g i) = total f + total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total.eq_2 n f, total.eq_2 n g, ih (fun i => f i.succ) (fun i => g i.succ), iadd_four_swap]

theorem total_sub (f g : Fin n → Int) :
    total (fun i => f i - g i) = total f - total g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total.eq_2 n f, total.eq_2 n g, ih (fun i => f i.succ) (fun i => g i.succ),
      isub_eq, isub_eq, isub_eq, ineg_add, iadd_four_swap]

theorem total_scale (s : Int) (f : Fin n → Int) :
    total (fun i => s * f i) = s * total f := by
  induction n with
  | zero => exact (imul_zero s).symm
  | succ n ih => rw [total, total.eq_2 n f, ih (fun i => f i.succ), imul_add]

theorem total_scale_right (f : Fin n → Int) (s : Int) :
    total (fun i => f i * s) = total f * s := by
  rw [imul_comm (total f), ← total_scale]
  exact total_ext (fun _ => imul_comm _ _)

/-- The two marginals can be computed in either order. -/
theorem total_swap (f : Fin m → Fin n → Int) :
    total (fun i => total (f i)) = total (fun j => total (fun i => f i j)) := by
  induction m with
  | zero => exact (total_zero n).symm
  | succ m ih =>
    rw [total, ih (fun i j => f i.succ j), ← total_add]
    apply total_ext
    intro j
    rfl

theorem total_mono {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) : total f ≤ total g := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    exact iadd_le_iadd_af (h firstIndex)
      (ih (f := fun i => f i.succ) (g := fun i => g i.succ) (fun i => h i.succ))

theorem total_nonneg {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) : 0 ≤ total f := by
  have hsum := total_mono (f := fun _ => 0) h
  rw [total_zero] at hsum
  exact hsum

def spike (i j : Fin n) (v : Int) := if i = j then v else 0

theorem total_spike (i : Fin n) (v : Int) : total (fun j => spike i j v) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i.val i.isLt)
  | succ n ih =>
    rw [total]
    rcases i with ⟨k, hk⟩
    cases k with
    | zero =>
      change spike firstIndex firstIndex v +
        total (fun j : Fin n => spike firstIndex j.succ v) = v
      have h : total (fun j : Fin n => spike firstIndex j.succ v) = 0 := by
        rw [← total_zero n]
        apply total_ext
        intro j
        exact ite_eq_right (fun e => Nat.noConfusion (congrArg Fin.val e))
      rw [h, iadd_zero]
      exact ite_eq_left rfl
    | succ k =>
      let i : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      change spike i.succ firstIndex v +
        total (fun j : Fin n => spike i.succ j.succ v) = v
      have h : spike i.succ firstIndex v = 0 :=
        ite_eq_right (fun e => Nat.noConfusion (congrArg Fin.val e))
      rw [h, izero_add]
      refine Eq.trans (total_ext ?_) (ih i)
      intro j
      unfold spike
      by_cases he : i = j
      · rw [ite_eq_left he, ite_eq_left (congrArg Fin.succ he)]
      · rw [ite_eq_right he, ite_eq_right (fun e => he (Fin.succ_inj.mp e))]

theorem term_le_total {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) (i : Fin n) :
    f i ≤ total f := by
  refine (total_spike i (f i)) ▸ ?_
  apply total_mono
  intro j
  unfold spike
  by_cases e : i = j
  · rw [ite_eq_left e, e]
    exact ile_refl_af _
  · rw [ite_eq_right e]
    exact h j

theorem vanishing_terms {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) (hs : total f = 0) (i : Fin n) :
    f i = 0 := by
  have t := term_le_total h i
  rw [hs] at t
  exact ile_antisymm t (h i)

theorem zero_or_positive {x : Int} (h : 0 ≤ x) : x = 0 ∨ 0 < x := by
  obtain ⟨k, hk⟩ := (izdiff_le_iff_nonneg _ _).mp h
  cases k with
  | zero => exact Or.inl hk
  | succ k => exact Or.inr ((ilt_iff_exists_succ _ _).mpr ⟨k, hk⟩)

theorem positive_ne_zero {x : Int} (h : 0 < x) : x ≠ 0 := by
  obtain ⟨k, hk⟩ := (ilt_iff_exists_succ _ _).mp h
  rw [izero_add] at hk
  intro hz
  exact Nat.noConfusion (Int.ofNat.inj (hk.symm.trans hz))

/-! ## Finite transport and the duality gap -/

abbrev Matrix (r s : Nat) := Fin r → Fin s → Int

structure Feasible (π : Matrix m n) (a : Fin m → Int) (b : Fin n → Int) : Prop where
  nonneg : ∀ i j, 0 ≤ π i j
  row : ∀ i, total (π i) = a i
  col : ∀ j, total (fun i => π i j) = b j

def DualFeasible (c : Matrix m n) (u : Fin m → Int) (v : Fin n → Int) : Prop :=
  ∀ i j, u i + v j ≤ c i j

def TightOnSupport (π c : Matrix m n) (u : Fin m → Int) (v : Fin n → Int) : Prop :=
  ∀ i j, 0 < π i j → u i + v j = c i j

def cost (π c : Matrix m n) := total (fun i => total (fun j => π i j * c i j))

def dualValue (a : Fin m → Int) (b : Fin n → Int) (u : Fin m → Int) (v : Fin n → Int) :=
  total (fun i => a i * u i) + total (fun j => b j * v j)

variable {π ρ c : Matrix m n} {a u : Fin m → Int} {b v : Fin n → Int}

theorem equal_mass (hπ : Feasible π a b) : total a = total b := by
  rw [← total_ext hπ.row, total_swap, total_ext hπ.col]

theorem price_identity (hπ : Feasible π a b) (u : Fin m → Int) (v : Fin n → Int) :
    cost π (fun i j => u i + v j) = dualValue a b u v := by
  have row : ∀ i, total (fun j => π i j * (u i + v j)) =
      a i * u i + total (fun j => π i j * v j) := by
    intro i
    rw [← hπ.row i, ← total_scale_right, ← total_add]
    exact total_ext (fun _ => imul_add _ _ _)
  have col : ∀ j, total (fun i => π i j * v j) = b j * v j := by
    intro j
    rw [total_scale_right, hπ.col]
  unfold cost dualValue
  rw [total_ext row, total_add, total_swap (fun i j => π i j * v j), total_ext col]

/-- The gap is a sum of cellwise slacks, even for signed costs and prices. -/
theorem duality_gap (hπ : Feasible π a b) (c : Matrix m n) (u : Fin m → Int) (v : Fin n → Int) :
    cost π c - dualValue a b u v =
      total (fun i => total (fun j => π i j * (c i j - (u i + v j)))) := by
  rw [← price_identity hπ]
  unfold cost
  rw [← total_sub]
  apply total_ext
  intro i
  rw [← total_sub]
  exact total_ext (fun _ => (imul_sub _ _ _).symm)

theorem kantorovich_weak_duality (hπ : Feasible π a b) (hd : DualFeasible c u v) :
    dualValue a b u v ≤ cost π c := by
  apply ile_of_sub_nonneg
  rw [duality_gap hπ]
  exact total_nonneg (fun i => total_nonneg (fun j =>
    imul_nonneg_af (hπ.nonneg i j) (isub_nonneg_of_le (hd i j))))

/-- Tight prices on the positive cells suffice for equality of objective values. -/
theorem complementary_slackness (hπ : Feasible π a b) (ht : TightOnSupport π c u v) :
    cost π c = dualValue a b u v := by
  rw [← price_identity hπ]
  apply total_ext
  intro i
  apply total_ext
  intro j
  cases zero_or_positive (hπ.nonneg i j) with
  | inl hz => rw [hz, izero_mul, izero_mul]
  | inr hp => rw [← ht i j hp]

theorem equality_iff_tight (hπ : Feasible π a b) (hd : DualFeasible c u v) :
    cost π c = dualValue a b u v ↔ TightOnSupport π c u v := by
  refine ⟨?_, complementary_slackness hπ⟩
  intro he i j hp
  have h := duality_gap hπ c u v
  rw [he, isub_self] at h
  have hn := fun i j => imul_nonneg_af (hπ.nonneg i j) (isub_nonneg_of_le (hd i j))
  have hi := vanishing_terms (fun k => total_nonneg (hn k)) h.symm i
  have hij := vanishing_terms (hn i) hi j
  have hm := imul_cancel_ne_zero_af (positive_ne_zero hp) (hij.trans (imul_zero _).symm)
  exact (isub_eq_zero_iff.mp hm).symm

/-- The same dual witness gives a bound against every competing feasible plan. -/
theorem complementary_optimality (hπ : Feasible π a b) (hd : DualFeasible c u v)
    (ht : TightOnSupport π c u v) (hρ : Feasible ρ a b) : cost π c ≤ cost ρ c := by
  rw [complementary_slackness hπ ht]
  exact kantorovich_weak_duality hρ hd

theorem dual_optimality (hπ : Feasible π a b) (ht : TightOnSupport π c u v)
    {r : Fin m → Int} {s : Fin n → Int} (hd : DualFeasible c r s) :
    dualValue a b r s ≤ dualValue a b u v := by
  rw [← complementary_slackness hπ ht]
  exact kantorovich_weak_duality hπ hd

/-! ## Accepted and residual mass -/

/-- A probability law with common denominator `D`. -/
structure Law (n : Nat) (D : Int) where
  mass : Fin n → Int
  nonneg : ∀ i, 0 ≤ mass i
  normalised : total mass = D
  positive : 0 < D

variable {x y z : Int}

theorem min_left (h : x ≤ y) : min x y = x := ite_eq_left h

theorem min_right (h : y ≤ x) : min x y = y := by
  by_cases e : x ≤ y
  · exact (min_left e).trans (ile_antisymm e h)
  · exact ite_eq_right e

theorem min_symmetry (x y : Int) : min x y = min y x := by
  cases ile_total x y with
  | inl h => rw [min_left h, min_right h]
  | inr h => rw [min_right h, min_left h]

theorem le_minimum (hx : z ≤ x) (hy : z ≤ y) : z ≤ min x y := by
  cases ile_total x y with
  | inl h => rw [min_left h]; exact hx
  | inr h => rw [min_right h]; exact hy

theorem minimum_scale (hs : 0 ≤ z) (x y : Int) : min (z * x) (z * y) = z * min x y := by
  cases ile_total x y with
  | inl h => rw [min_left (imul_le_left hs h), min_left h]
  | inr h => rw [min_right (imul_le_left hs h), min_right h]

def residual (x y : Int) := max (x - y) 0

theorem residual_zero (h : x ≤ y) : residual x y = 0 := by
  have t := iadd_le_iadd_af h (ile_refl_af (-y))
  rw [iadd_neg_right] at t
  exact ite_eq_left t

theorem residual_difference (h : y ≤ x) : residual x y = x - y := by
  by_cases e : x - y ≤ 0
  · change (if x - y ≤ 0 then 0 else x - y) = x - y
    rw [ite_eq_left e]
    exact ile_antisymm (isub_nonneg_of_le h) e
  · exact ite_eq_right e

theorem residual_nonnegative (x y : Int) : 0 ≤ residual x y := by
  cases ile_total x y with
  | inl h => rw [residual_zero h]; exact ile_refl_af 0
  | inr h => rw [residual_difference h]; exact isub_nonneg_of_le h

/-- The two residual distributions have disjoint support. -/
theorem residual_disjoint (x y : Int) : residual x y * residual y x = 0 := by
  cases ile_total x y with
  | inl h => rw [residual_zero h, izero_mul]
  | inr h => rw [residual_zero h, imul_zero]

theorem lossless_acceptance (x y : Int) : min x y + max (x - y) 0 = x := by
  change min x y + residual x y = x
  cases ile_total x y with
  | inl h => rw [min_left h, residual_zero h, iadd_zero]
  | inr h =>
    rw [min_right h, residual_difference h, iadd_comm, isub_eq,
      iadd_assoc, iadd_neg_left, iadd_zero]

variable (p q : Law n D)

def shared (i : Fin n) := min (p.mass i) (q.mass i)
def rest (i : Fin n) := residual (p.mass i) (q.mass i)
def overlap := total (shared p q)
def rejected := D - overlap p q

theorem shared_nonneg (i : Fin n) : 0 ≤ shared p q i :=
  le_minimum (p.nonneg i) (q.nonneg i)

theorem shared_symmetry (i : Fin n) : shared p q i = shared q p i :=
  min_symmetry _ _

theorem overlap_symmetry : overlap p q = overlap q p := total_ext (shared_symmetry p q)

theorem overlap_nonneg : 0 ≤ overlap p q := total_nonneg (shared_nonneg p q)

theorem mass_decomposition : overlap p q + total (rest p q) = D := by
  unfold overlap
  rw [← total_add]
  exact (total_ext (fun i => lossless_acceptance (p.mass i) (q.mass i))).trans p.normalised

theorem residual_total : total (rest p q) = rejected p q := by
  unfold rejected
  exact iadd_left_cancel (k := overlap p q) (by
    rw [mass_decomposition, isub_eq, iadd_comm D, ← iadd_assoc, iadd_neg_right, izero_add])

theorem rejected_nonneg : 0 ≤ rejected p q := by
  rw [← residual_total]
  exact total_nonneg (fun _ => residual_nonnegative _ _)

theorem overlap_le_total : overlap p q ≤ D := ile_of_sub_nonneg (rejected_nonneg p q)

theorem total_variation_symmetry : total (rest p q) = total (rest q p) := by
  rw [residual_total, residual_total]
  unfold rejected
  rw [overlap_symmetry]

/-- Clearing the residual denominator also covers certain acceptance. -/
theorem lossless_resampling (i : Fin n) :
    (D - overlap p q) * p.mass i =
      (D - overlap p q) * shared p q i + (D - overlap p q) * rest p q i := by
  rw [← imul_add]
  exact congrArg (fun t => (D - overlap p q) * t) (lossless_acceptance _ _).symm

theorem decoded_law (i : Fin n) : shared p q i + rest p q i = p.mass i :=
  lossless_acceptance _ _

theorem zero_tv_error :
    total (fun i => residual (shared p q i + rest p q i) (p.mass i)) = 0 := by
  rw [← total_zero n]
  apply total_ext
  intro i
  rw [decoded_law]
  exact residual_zero (ile_refl_af _)

theorem full_overlap_iff : overlap p q = D ↔ ∀ i, p.mass i = q.mass i := by
  constructor
  · intro e i
    have h := (residual_total p q).trans (show rejected p q = 0 from isub_eq_zero_iff.mpr e.symm)
    have k := (total_variation_symmetry q p).trans h
    have h0 := vanishing_terms (f := rest p q) (fun _ => residual_nonnegative _ _) h i
    have k0 := vanishing_terms (f := rest q p) (fun _ => residual_nonnegative _ _) k i
    rw [← decoded_law p q i, ← decoded_law q p i, h0, k0, shared_symmetry]
  · intro h
    refine Eq.trans (total_ext ?_) p.normalised
    intro i
    unfold shared
    rw [← h i, min_left (ile_refl_af _)]

/-! ## A coupling attaining the largest possible probability of agreement -/

def agreement (M : Matrix n n) := total (fun i => M i i)

/-- Arbitrary rational plans are compared after clearing their own denominators. -/
theorem agreement_bound {s : Int} (hs : 0 ≤ s) {M : Matrix n n}
    (hM : Feasible M (fun i => s * p.mass i) (fun i => s * q.mass i)) :
    agreement M ≤ s * overlap p q := by
  unfold agreement overlap
  rw [← total_scale]
  apply total_mono
  intro i
  change M i i ≤ s * min (p.mass i) (q.mass i)
  rw [← minimum_scale hs, ← hM.row i, ← hM.col i]
  exact le_minimum (term_le_total (hM.nonneg i) i)
    (term_le_total (f := fun j => M j i) (fun j => hM.nonneg j i) i)

/-- Diagonal acceptance plus independent draws from the two residual laws.
The matrix has denominator `s * D`, with `s` equal to the rejected mass unless
the proposal is accepted with certainty. -/
def joint (s : Int) (i j : Fin n) :=
  spike i j (s * shared p q i) + rest p q i * rest q p j

theorem joint_transpose (s : Int) (i j : Fin n) : joint p q s i j = joint q p s j i := by
  unfold joint spike
  rw [imul_comm (rest p q i)]
  by_cases e : i = j
  · rw [e, shared_symmetry]
  · rw [ite_eq_right e, ite_eq_right (fun h => e (Eq.symm h))]

theorem joint_nonnegative {s : Int} (hs : 0 ≤ s) (i j : Fin n) : 0 ≤ joint p q s i j := by
  apply ile_add_nonneg
  · unfold spike
    by_cases e : i = j
    · rw [ite_eq_left e]
      exact imul_nonneg_af hs (shared_nonneg p q i)
    · rw [ite_eq_right e]
      exact ile_refl_af 0
  · exact imul_nonneg_af (residual_nonnegative _ _) (residual_nonnegative _ _)

theorem joint_diagonal (s : Int) (i : Fin n) : joint p q s i i = s * shared p q i := by
  unfold joint spike rest
  rw [ite_eq_left rfl, residual_disjoint, iadd_zero]

theorem joint_agreement (s : Int) : agreement (joint p q s) = s * overlap p q := by
  unfold agreement overlap
  rw [total_ext (joint_diagonal p q s), total_scale]

theorem joint_row {s : Int} (h : s = rejected p q ∨ overlap p q = D) (i : Fin n) :
    total (joint p q s i) = s * p.mass i := by
  unfold joint
  rw [total_add, total_spike, total_scale, total_variation_symmetry q p, residual_total]
  cases h with
  | inl e =>
    rw [imul_comm (rest p q i), ← e, ← imul_add, decoded_law]
  | inr e =>
    have hm := (full_overlap_iff p q).mp e i
    have hr : rest p q i = 0 := residual_zero (hm ▸ ile_refl_af _)
    rw [hr, izero_mul, iadd_zero]
    unfold shared
    rw [hm, min_left (ile_refl_af _)]

theorem joint_feasible {s : Int} (hs : 0 ≤ s) (h : s = rejected p q ∨ overlap p q = D) :
    Feasible (joint p q s) (fun i => s * p.mass i) (fun j => s * q.mass j) := by
  refine ⟨joint_nonnegative p q hs, joint_row p q h, ?_⟩
  intro j
  rw [total_ext (fun i => joint_transpose p q s i j)]
  apply joint_row
  unfold rejected
  rw [overlap_symmetry]
  exact h

/-- This plan is optimal against competitors on *any* positive integer scale. -/
theorem maximal_coupling :
    ∃ s : Int, 0 < s ∧
      Feasible (joint p q s) (fun i => s * p.mass i) (fun j => s * q.mass j) ∧
      agreement (joint p q s) = s * overlap p q ∧
      ∀ (t : Int) (M : Matrix n n), 0 ≤ t →
        Feasible M (fun i => t * p.mass i) (fun j => t * q.mass j) →
        s * agreement M ≤ t * agreement (joint p q s) := by
  have hs : ∃ s : Int, 0 < s ∧ (s = rejected p q ∨ overlap p q = D) := by
    cases zero_or_positive (rejected_nonneg p q) with
    | inl hz => exact ⟨D, p.positive, Or.inr (isub_eq_zero_iff.mp hz).symm⟩
    | inr hp => exact ⟨rejected p q, hp, Or.inl rfl⟩
  obtain ⟨s, hp, ht⟩ := hs
  have hn : 0 ≤ s := ile_trans_af (ile_nonneg_ofNat 1) hp
  refine ⟨s, hp, joint_feasible p q hn ht, joint_agreement p q s, ?_⟩
  intro t M h0 hM
  rw [joint_agreement, ← imul_assoc, imul_comm t s, imul_assoc]
  exact imul_le_left hn (agreement_bound p q h0 hM)

/-! ## Redrawing directly from the target -/

/-- Difference from the target on the common denominator `D * D`. -/
def redrawDefect (i : Fin n) :=
  D * shared p q i + (D - overlap p q) * p.mass i - D * p.mass i

theorem wrong_redraw_defect (i : Fin n) :
    redrawDefect p q i = D * min (p.mass i) (q.mass i) - overlap p q * p.mass i := by
  unfold redrawDefect shared
  rw [isub_mul, isub_eq, isub_eq, iadd_assoc, iadd_comm (D * p.mass i),
    iadd_assoc, iadd_neg_right, iadd_zero, isub_eq]

/-- Wrong redraw is exact precisely when the accepted law is proportional to the target. -/
theorem wrong_redraw_exact_iff :
    (∀ i, redrawDefect p q i = 0) ↔
    (∀ i, D * shared p q i = overlap p q * p.mass i) := by
  constructor
  · intro h i
    have e := h i
    rw [wrong_redraw_defect] at e
    exact isub_eq_zero_iff.mp e
  · intro h i
    rw [wrong_redraw_defect]
    exact isub_eq_zero_iff.mpr (h i)

theorem redraw_conserves_mass : total (redrawDefect p q) = 0 := by
  rw [total_ext (wrong_redraw_defect p q), total_sub, total_scale, total_scale, p.normalised]
  change D * overlap p q - overlap p q * D = 0
  rw [imul_comm, isub_self]

/-- A target atom of positive mass that never rejects is overweighted by any
further redraw from the target, provided some proposal mass was rejected. -/
theorem wrong_redraw_positive (i : Fin n) (hp : 0 < p.mass i) (hq : p.mass i ≤ q.mass i)
    (ha : overlap p q < D) : 0 < redrawDefect p q i := by
  rw [wrong_redraw_defect, min_left hq, ← isub_mul]
  apply imul_pos_af _ hp
  obtain ⟨k, hk⟩ := (ilt_iff_exists_succ _ _).mp ha
  apply (ilt_iff_exists_succ _ _).mpr
  refine ⟨k, ?_⟩
  exact iadd_left_cancel (k := overlap p q) (by
    rw [isub_eq, iadd_comm D, ← iadd_assoc, iadd_neg_right, izero_add, izero_add]
    exact hk)

def binary (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x + y) : Law 2 (x + y) where
  mass := fun i => if i.val = 0 then x else y
  nonneg := by
    intro i
    by_cases e : i.val = 0
    · rw [ite_eq_left e]; exact hx
    · rw [ite_eq_right e]; exact hy
  normalised := by
    change x + (y + 0) = x + y
    rw [iadd_zero]
  positive := hs

/-- With target `(2,0)/2` and proposal `(1,1)/2`, both the accepted and the
redrawn sample always land on the first atom. -/
theorem wrong_redraw_can_be_exact :
    ∃ p q : Law 2 2, (∃ i, p.mass i ≠ q.mass i) ∧ 0 < overlap p q ∧ overlap p q < 2 ∧
      ∀ i, redrawDefect p q i = 0 := by
  let a : Law 2 2 := binary 2 0 (by decide) (by decide) (by decide)
  let b : Law 2 2 := binary 1 1 (by decide) (by decide) (by decide)
  refine ⟨a, b, ⟨firstIndex, ?_⟩, ?_, ?_, ?_⟩
  · change (2 : Int) ≠ 1
    decide
  · change (0 : Int) < 1
    decide
  · change (1 : Int) < 2
    decide
  · intro i
    rw [wrong_redraw_defect]
    change 2 * min (if i.val = 0 then 2 else 0) (if i.val = 0 then 1 else 1) -
      1 * (if i.val = 0 then 2 else 0) = (0 : Int)
    by_cases h : i.val = 0
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

/-- With full support on both sides, the two biases can have opposite signs.
The first defect also has the opposite sign from `(D - α) * (p₀ - q₀)`. -/
theorem wrong_redraw_signs :
    ∃ p q : Law 2 3, redrawDefect p q firstIndex = -1 ∧
      redrawDefect p q firstIndex.succ = 1 ∧
      (3 - overlap p q) * (p.mass firstIndex - q.mass firstIndex) = 1 := by
  exact ⟨binary 2 1 (by decide) (by decide) (by decide),
    binary 1 2 (by decide) (by decide) (by decide), rfl, rfl, rfl⟩

end ExactCert.Transport
