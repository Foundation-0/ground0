/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Barba

@[expose] public section

namespace BarbaFrame
open CoreInit

variable {α β : Type}

private theorem summand_le (xs : List α) (f : α → Int)
    (h : ∀ i, i ∈ xs → 0 ≤ f i) (i : α) (hi : i ∈ xs) : f i ≤ sum xs f := by
  induction xs with
  | nil => cases hi
  | cons a xs ih =>
    have ht := fun j (hj : j ∈ xs) => h j (.tail _ hj)
    cases hi with
    | head =>
      have he := zle_add_left (sum_nn _ _ ht) (f i)
      rw [zadd_zero] at he
      exact he
    | tail _ h' =>
      have he := zle_add_both (h a (.head _)) (ih ht h')
      rw [zzero_add] at he
      exact he

namespace Frame
variable (F : Frame α β) [DecidableEq α] [DecidableEq β]

/-- In the original coordinates the column residual is the outer
    product of column parities. No column switches are assumed. -/
theorem column_rigidity (hm : F.m = F.n+1) (j : β) (hj : j ∈ F.cs) (l : β) (hl : l ∈ F.cs) :
    F.C j l = F.v j * F.v l := by
  have h := F.budget hm
  rw [F.rigidity hm, zmul_add, ← zmul_assoc, zmul_one, zadd_comm F.S] at h
  have he : F.S ≤ 0 := by
    apply zle_of_add_le_add_left (c:=8*F.n+4)
    rw [zadd_zero]
    exact h
  have hi := summand_le F.cs (fun k => dot F.cs (F.R k) (F.R k))
    (fun _ _ => sum_nn _ _ (fun _ _ => zsq_nonneg _)) j hj
  have hk := summand_le F.cs (fun i => F.R j i * F.R j i)
    (fun _ _ => zsq_nonneg _) l hl
  have h0 := zle_antisymm (zle_trans hk (zle_trans hi he)) (zsq_nonneg _)
  exact zeq_of_sub_eq_zero ((zsq_eq_zero_iff _).mp h0)

theorem score_square (hm : F.m = F.n+1) (i : α) (hi : i ∈ F.rs) :
    F.score i * F.score i = F.m * 2 + (-2) * (F.p i * F.r) := by
  have h := sandwich F.rs F.cs F.hr F.hc F.X F.n i i hi hi
  change dot F.cs (fun j => dot F.cs (F.C j) (F.X i)) (F.X i) =
    dot F.rs (F.B i) (F.B i) + F.n * F.B i i at h
  rw [F.b_diag i hi, zmul_zero, zadd_zero, F.row_norm i hi] at h
  refine Eq.trans ?_ h
  change F.score i * dot F.cs F.v (F.X i) = _
  rw [dot, dot, ← mul_sum]
  apply sum_congr
  intro j hj
  change F.score i * (F.v j * F.X i j) = dot F.cs (F.C j) (F.X i) * F.X i j
  rw [← zmul_assoc, zmul_comm (F.score i)]
  apply congrArg (· * F.X i j)
  unfold score dot
  rw [← mul_sum]
  apply sum_congr
  intro k hk
  rw [F.column_rigidity hm j hj k hk, zmul_assoc]

end Frame
end BarbaFrame

end
