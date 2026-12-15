/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Residual
public import BarbaDyadic.BarbaFrame.Cross

@[expose] public section

namespace BarbaFrame
open CoreInit

variable {α β : Type}

theorem positive_mag {x : Int} (h : x ≠ 0) : 0 < mag x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ n => exact zpos_of_nat_succ _
  | negSucc n => exact zpos_of_nat_succ _

def orientation : Int → Int
  | .ofNat _ => 1
  | .negSucc _ => -1

theorem unit_orientation (z : Int) : Sign (orientation z) := by
  cases z with
  | ofNat _ => exact Or.inl rfl
  | negSucc _ => exact Or.inr rfl

theorem oriented (z : Int) : orientation z * z = mag z := by
  cases z with
  | ofNat _ => exact zone_mul _
  | negSucc n =>
    change (-1 : Int) * (-(Int.ofNat (n+1))) = _
    rw [zneg_mul_neg, zone_mul]
    rfl

theorem bound_sign {a b : Int} (h : -b ≤ a ∧ a ≤ b) (u : Int) (s : Sign u) :
    u*a ≤ b := by
  cases s with
  | inl e => rw [e, zone_mul]; exact h.right
  | inr e =>
    rw [e, zneg_mul, zone_mul]
    have h' := zneg_le_neg h.left
    rw [zneg_neg] at h'
    exact h'

namespace Frame
variable (F : Frame α β)

/-- Column parity gives an intrinsic choice of orientation. -/
def score (i : α) := dot F.cs F.v (F.X i)
def σ (i : α) := orientation (F.score i)

theorem pos : 0 < F.n := zlt_of_lt_of_le (zpos_of_nat_succ 7) F.large

variable [DecidableEq β]

theorem action (i : α) (j : β) :
    dot F.cs (F.C j) (F.X i) = dot F.cs (F.R j) (F.X i) + F.v j * F.score i := by
  unfold score dot
  rw [← mul_sum, ← sum_add]
  apply sum_congr
  intro l _
  unfold R
  rw [zsub_mul, zmul_assoc (F.v j), zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero]

theorem pairing (i k : α) (hi : i ∈ F.rs) (hk : k ∈ F.rs) (u : Int) (su : Sign u) :
    u * dot F.cs (fun j => dot F.cs (F.R j) (F.X i)) (F.X k) ≤ F.T := by
  unfold T dot
  rw [← mul_sum]
  apply sum_le
  intro j hj
  rw [zmul_comm _ (F.X k j), ← zmul_assoc]
  exact bound_sign (row_bounds _ _ _ (F.sign i hi)) _ (sign_mul su (F.sign k hk j hj))

variable [DecidableEq α]

/-- At full residual mass, the row imbalances are minimal. -/
theorem full_mass (hm : F.m = F.n+1) (ht : 2*F.n ≤ F.T) : F.r*F.r ≤ 1 := by
  have hs := zle_trans (zle_mul_nonneg_left (znonneg_ofNat 4) ht) (F.mass_cost hm)
  rw [← zmul_assoc] at hs
  have h := zle_trans (zle_add_right hs _) (F.budget hm)
  exact mul_cancel_le (zpos_of_nat_succ 3) (zle_of_add_le_add_left (c := 8*F.n) h)

theorem near_balance (hm : F.m = F.n+1) (ht : 2*F.n ≤ F.T) (i : α) (hi : i ∈ F.rs) :
    2*F.n ≤ dot F.rs (F.B i) (F.B i) := by
  have h := zam_gm_int (F.p i) F.r
  rw [sign_sq (F.ps i hi)] at h
  have h' := zle_trans h (zle_add_left (F.full_mass hm ht) 1)
  have hn := zneg_le_neg h'
  rw [F.row_norm i hi, hm, zadd_mul, zone_mul, zmul_comm F.n, zneg_mul, zadd_assoc]
  have step := zle_add_left hn 2
  change 0 ≤ 2 + -(2 * (F.p i * F.r)) at step
  have e := zle_add_left step (2*F.n)
  rw [zadd_zero] at e
  exact e

private theorem strict_gap (n : Int) (hn : 8 ≤ n) :
    (2*n)*(2*n) + 2*(8*n) < 4*(n*(2*n)) := by
  have h4 : 0 < n - 4 := zsub_pos_of_lt
    (zlt_of_lt_of_le (zlt_intro (k:=3) rfl) hn)
  have hp := zlt_of_lt_of_le (zpos_of_nat_succ 7) hn
  apply zlt_of_sub_pos
  have e : 4*(n*(2*n)) - ((2*n)*(2*n) + 2*(8*n)) = 4*n*(n-4) := by
    let a := PExpr.var 0
    let b := pconst 2 * a
    exact zring_eq (env:=fun _ => n)
      (e₁ := pconst 4 * (a * b) - (b * b + pconst 2 * (pconst 8 * a)))
      (e₂ := pconst 4 * a * (a - pconst 4)) rfl
  rw [e]
  exact zpos_mul (zpos_mul (zpos_of_nat_succ 3) hp) h4

/-- R cannot saturate a cross entry if the corresponding row score vanishes.
    The energy needed for such a row exceeds the weighted degree bound. -/
theorem nonzero_at_boundary (hm : F.m = F.n+1) (ht : 2*F.n ≤ F.T)
    (i : α) (hi : i ∈ F.rs) : F.score i ≠ 0 := by
  intro hz
  have h := degree_bound F.cs F.hc F.R F.R_sym (F.R_zero hm) (F.X i) (F.sign i hi)
  let y := fun j => dot F.rs (F.B i) (tr F.X j)
  have he : ∀ j, j ∈ F.cs → dot F.cs (F.R j) (F.X i) = y j := by
    intro j hj
    have e := intertwine F.rs F.cs F.hr F.hc F.X F.n i hi j hj
    change dot F.cs (F.C j) (F.X i) = y j at e
    rw [F.action, hz, zmul_zero, zadd_zero] at e
    exact e
  have eq : (sum F.cs (fun j => dot F.cs (F.R j) (F.X i) * dot F.cs (F.R j) (F.X i))) =
      F.n * dot F.rs (F.B i) (F.B i) :=
    (sum_congr F.cs (g:=fun j => y j*y j)
      (fun j hj => CoreInit.congrArg2 (· * ·) (he j hj) (he j hj))).trans (F.synthesis i hi)
  rw [eq] at h
  change _ ≤ F.T * F.T + 2*F.S at h
  obtain ⟨hs, ht'⟩ := F.limits hm
  rw [zle_antisymm ht' ht] at h
  have low := zle_mul_nonneg_left (znonneg_ofNat 4)
    (zle_mul_nonneg_left (zle_of_lt F.pos) (F.near_balance hm ht i hi))
  exact znot_le_of_lt (strict_gap _ F.large)
    (zle_trans low (zle_trans h (zle_add_left (zle_mul_nonneg_left (znonneg_ofNat 2) hs) _)))

end Frame
end BarbaFrame

end
