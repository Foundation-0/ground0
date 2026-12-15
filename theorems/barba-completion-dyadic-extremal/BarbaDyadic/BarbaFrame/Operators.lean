/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Parity

@[expose] public section

namespace BarbaFrame
open CoreInit

variable {α β : Type}

def tr (X : α → β → Int) (j : β) (i : α) := X i j

theorem signed_tr {rs : List α} {cs : List β} {X : α → β → Int}
    (s : Signed rs cs X) : Signed cs rs (tr X) := fun j hj i hi => s i hi j hj

def energy (xs : List α) (F : α → α → Int) := sum xs (fun i => dot xs (F i) (F i))

/-- Matrix products as bilinear forms. -/
theorem dot_linear (xs : List α) (ys : List β) (X : α → β → Int) (f : α → Int) (g : β → Int) :
    dot ys (fun j => dot xs f (tr X j)) g = dot xs f (fun i => dot ys (X i) g) := by
  unfold dot tr
  calc
    _ = sum ys (fun j => sum xs (fun i => f i * (X i j * g j))) := by
      apply sum_congr
      intro j _
      rw [← sum_mul]
      exact sum_congr xs (fun _ _ => zmul_assoc _ _ _)
    _ = _ := by
      rw [sum_swap ys xs (fun j i => f i * (X i j * g j))]
      exact sum_congr xs (fun _ _ => mul_sum _ _ _)

theorem sum_nn (xs : List α) (f : α → Int) (h : ∀ i, i ∈ xs → 0 ≤ f i) :
    0 ≤ sum xs f := by
  have h' := sum_le xs (f := fun _ => 0) h
  rw [sum_const, zmul_zero] at h'
  exact h'

theorem square_form (xs : List α) (f : α → Int) (a b : Int) :
    sum xs (fun i => sum xs (fun j => a + b * (f i * f j))) =
      card xs * (card xs * a) + b * (sum xs f * sum xs f) := by
  have hs : ∀ i, sum xs (fun j => a + b * (f i * f j)) =
      card xs * a + b * (f i * sum xs f) := by
    intro i
    rw [sum_add xs (fun _ => a) (fun j => b * (f i * f j)),
      sum_const, mul_sum xs b (fun j => f i * f j), mul_sum]
  rw [sum_congr xs (f := fun i => sum xs (fun j => a + b * (f i * f j)))
    (g := fun i => card xs * a + b * (f i * sum xs f)) (fun i _ => hs i),
    sum_add xs (fun _ => card xs * a) (fun i => b * (f i * sum xs f)),
    sum_const, mul_sum xs b (fun i => f i * sum xs f), sum_mul]

variable [DecidableEq α]

/-- Gram residual with the same shift on both sides, even for rectangular X. -/
def gram (ys : List β) (X : α → β → Int) (n : Int) (i k : α) :=
  if i = k then dot ys (X i) (X k) - n else dot ys (X i) (X k)

theorem gram_off (ys : List β) (X : α → β → Int) (n : Int) {i k : α} (h : i ≠ k) :
    gram ys X n i k = dot ys (X i) (X k) := ite_eq_right h

theorem gram_self (ys : List β) (X : α → β → Int) (n : Int) (i : α)
    (s : ∀ j, j ∈ ys → Sign (X i j)) : gram ys X n i i = card ys - n := by
  unfold gram
  rw [ite_eq_left rfl, dot_self _ _ s]

theorem gram_sym (ys : List β) (X : α → β → Int) (n : Int) (i k : α) :
    gram ys X n i k = gram ys X n k i := by
  cases (inferInstance : Decidable (i = k)) with
  | isTrue h => rw [h]
  | isFalse h => rw [gram_off _ _ _ h, gram_off _ _ _ (Ne.symm h), dot_sym]

theorem gram_apply (xs : List α) (hs : Simple xs) (ys : List β) (X : α → β → Int)
    (n : Int) (i : α) (hi : i ∈ xs) (f : α → Int) :
    dot xs (gram ys X n i) f =
    dot xs (fun k => dot ys (X i) (X k)) f + (-n) * f i := by
  apply sum_diag xs hs i hi
  · unfold gram
    rw [ite_eq_left rfl, zsub_eq_add_neg, zadd_mul]
  · intro k _ h
    rw [gram_off _ _ _ h]

theorem transfer (xs : List α) (hs : Simple xs) (ys : List β) (X : α → β → Int)
    (n : Int) (i : α) (hi : i ∈ xs) (f : α → Int) :
    dot xs f (fun k => dot ys (X k) (X i)) =
      dot xs f (gram ys X n i) + n * f i := by
  apply sum_diag xs hs i hi
  · unfold gram
    rw [ite_eq_left rfl, zmul_comm n, ← zmul_add, zsub_eq_add_neg,
      zadd_assoc, zneg_add_self, zadd_zero]
  · intro k _ h
    rw [gram_off _ _ _ h, dot_sym ys (X i)]

variable [DecidableEq β]

/-- X (XᵀX-nI) = (XXᵀ-nI) X. -/
theorem intertwine (rs : List α) (cs : List β) (hr : Simple rs) (hc : Simple cs)
    (X : α → β → Int) (n : Int) (i : α) (hi : i ∈ rs) (j : β) (hj : j ∈ cs) :
    dot cs (gram rs (tr X) n j) (X i) = dot rs (gram cs X n i) (tr X j) := by
  rw [gram_apply cs hc rs _ n j hj, gram_apply rs hr cs _ n i hi]
  apply congrArg (· + (-n) * X i j)
  rw [dot_linear rs cs X (tr X j) (X i)]
  rw [dot_sym rs (tr X j)]
  exact sum_congr rs (fun _ _ => congrArg (· * _) (dot_sym _ _ _))

theorem sandwich (rs : List α) (cs : List β) (hr : Simple rs) (hc : Simple cs)
    (X : α → β → Int) (n : Int) (i k : α) (hi : i ∈ rs) (hk : k ∈ rs) :
    dot cs (fun j => dot cs (gram rs (tr X) n j) (X i)) (X k) =
      dot rs (gram cs X n i) (gram cs X n k) + n * gram cs X n i k := by
  calc
    _ = dot cs (fun j => dot rs (gram cs X n i) (tr X j)) (X k) :=
      sum_congr cs (fun j hj => congrArg (· * X k j) (intertwine rs cs hr hc X n i hi j hj))
    _ = _ := by
      rw [dot_linear, transfer rs hr cs X n k hk]

/-- Both second moments differ only by the rectangular trace correction. -/
theorem rectangular (rs : List α) (cs : List β) (hr : Simple rs) (hc : Simple cs)
    (X : α → β → Int) (s : Signed rs cs X) (n : Int) :
    energy rs (gram cs X n) + card rs * (n * (card cs - n)) =
    energy cs (gram rs (tr X) n) + card cs * (n * (card rs - n)) := by
  let C := gram rs (tr X) n
  let F := fun i j => dot cs (C j) (X i) * X i j
  calc
    _ = sum rs (fun i => sum cs (F i)) := by
      unfold energy
      rw [← sum_const rs, ← sum_add]
      apply sum_congr
      intro i hi
      have e := sandwich rs cs hr hc X n i i hi hi
      rw [gram_self _ _ _ i (s i hi)] at e
      exact e.symm
    _ = sum cs (fun j => sum rs (fun i => F i j)) := sum_swap rs cs F
    _ = _ := by
      unfold energy
      rw [← sum_const cs, ← sum_add]
      apply sum_congr
      intro j hj
      have e := sandwich cs rs hc hr (tr X) n j j hj hj
      rw [gram_self _ _ _ j (signed_tr s j hj)] at e
      refine Eq.trans ?_ e
      exact sum_congr rs (fun i hi =>
        congrArg (· * X i j) (intertwine rs cs hr hc X n i hi j hj))

end BarbaFrame

end
