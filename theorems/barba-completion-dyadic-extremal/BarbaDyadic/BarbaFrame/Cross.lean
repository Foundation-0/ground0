/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Bound

@[expose] public section

namespace BarbaFrame
open CoreInit

variable {α β : Type}
namespace Frame

variable (F : Frame α β) [DecidableEq α]

theorem same (i : α) (hi : i ∈ F.rs) (k : α) (hk : k ∈ F.rs)
    (h : F.p i * F.p k = 1) : F.B i k = 0 := by
  have e := F.b_square i hi k hk
  rw [h] at e
  exact (zsq_eq_zero_iff _).mp e

private theorem split (u v w : Int) (su : Sign u) (sv : Sign v) (sw : Sign w)
    (h : u*v = -1) : u*w = 1 ∨ v*w = 1 := by
  cases su <;> cases sv <;> cases sw <;> subst u <;> subst v <;> subst w
  all_goals first | exact Or.inl rfl | exact Or.inr rfl | cases h

theorem cross (i : α) (hi : i ∈ F.rs) (k : α) (hk : k ∈ F.rs)
    (h : F.p i * F.p k = -1) : dot F.rs (F.B i) (F.B k) = 0 := by
  have he : ∀ j, j ∈ F.rs → F.B i j * F.B k j = 0 := by
    intro j hj
    cases split _ _ _ (F.ps i hi) (F.ps k hk) (F.ps j hj) h with
    | inl e => rw [F.same i hi j hj e, zzero_mul]
    | inr e => rw [F.same k hk j hj e, zmul_zero]
  exact (sum_congr F.rs (g:=fun _ => 0) he).trans ((sum_const _ _).trans (zmul_zero _))

theorem row_norm (i : α) (hi : i ∈ F.rs) :
    dot F.rs (F.B i) (F.B i) = F.m*2 + (-2)*(F.p i*F.r) := by
  rw [dot, sum_congr F.rs (g := fun j => 2 + (-2)*(F.p i * F.p j)) (F.b_square i hi),
    sum_add F.rs (fun _ => 2) (fun j => (-2)*(F.p i * F.p j)),
    sum_const, mul_sum F.rs (-2) (fun j => F.p i * F.p j), mul_sum]
  rfl

/-- Acting on one row and taking its norm. Only opposite-parity rows
    contribute, and those are mutually orthogonal. -/
theorem synthesis (i : α) (hi : i ∈ F.rs) :
    let y := fun j => dot F.rs (F.B i) (tr F.X j)
    dot F.cs y y = F.n * dot F.rs (F.B i) (F.B i) := by
  intro y
  rw [dot_linear F.rs F.cs F.X (F.B i) y, dot, dot, ← mul_sum]
  apply sum_congr
  intro k hk
  change F.B i k * dot F.cs (F.X k) y = _
  rw [dot_sym F.cs (F.X k), dot_linear, transfer F.rs F.hr F.cs F.X F.n k hk]
  cases sign_mul (F.ps i hi) (F.ps k hk) with
  | inl h => rw [F.same i hi k hk h, zzero_mul, zzero_mul, zmul_zero]
  | inr h =>
    rw [F.cross i hi k hk h, zzero_add, ← zmul_assoc, zmul_comm (F.B i k) F.n, zmul_assoc]

end Frame
end BarbaFrame

end
