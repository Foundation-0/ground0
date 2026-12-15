/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Finite

@[expose] public section

namespace BarbaFrame
open CoreInit
variable {α : Type}

/-- Product of the signs. Its value distinguishes the two weight parities. -/
def parity : List α → (α → Int) → Int
  | [], _ => 1
  | i::is, f => f i * parity is f

theorem parity_sign (xs : List α) (f : α → Int)
    (h : ∀ i, i ∈ xs → Sign (f i)) : Sign (parity xs f) := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    exact sign_mul (h x (.head _)) (ih (fun i hi => h i (.tail _ hi)))

private theorem carry (u v : Int) (hu : Sign u) (hv : Sign v) :
    ∃ d : Int, u + v = 1 + u*v + 4*d := by
  cases hu <;> cases hv <;> subst u <;> subst v
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨-1, rfl⟩

/-- The exact mod-4 lift, including the carry at two minus signs. -/
theorem residue (xs : List α) (f g : α → Int)
    (hf : ∀ i, i ∈ xs → Sign (f i)) (hg : ∀ i, i ∈ xs → Sign (g i)) :
    ∃ k : Int, dot xs f g = card xs + (parity xs f * parity xs g - 1) + 4*k := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    have tf := fun i (hi : i ∈ xs) => hf i (.tail _ hi)
    have tg := fun i (hi : i ∈ xs) => hg i (.tail _ hi)
    obtain ⟨k, hk⟩ := ih tf tg
    obtain ⟨d, hd⟩ := carry _ _ (sign_mul (hf x (.head _)) (hg x (.head _)))
      (sign_mul (parity_sign _ _ tf) (parity_sign _ _ tg))
    refine ⟨k+d, ?_⟩
    change f x * g x + dot xs f g = _
    rw [hk, card_cons, parity, parity, zmul_swap_pair (f x) (parity xs f)]
    rw [zsub_eq_add_neg, ← zadd_assoc (card xs) _ (-1), ← zadd_assoc,
      ← zadd_assoc, ← zadd_assoc, zadd_comm (f x * g x) (card xs),
      zadd_assoc (card xs) _ (parity xs f * parity xs g), hd]
    rw [zsub_eq_add_neg, zmul_add]
    rw [← zadd_assoc (card xs) _ (4*d), ← zadd_assoc (card xs) 1,
      zadd_assoc _ (4*d) (-1), zadd_comm (4*d) (-1), ← zadd_assoc,
      zadd_assoc _ (4*d) (4*k), zadd_comm (4*d), zadd_assoc (card xs + 1)]

theorem consecutive (k : Int) : 0 ≤ k * (k+1) := by
  cases k with
  | ofNat n => exact znonneg_mul (znonneg_ofNat n) (znonneg_ofNat (n+1))
  | negSucc n =>
    change 0 ≤ -(Int.ofNat n + 1) * (-(Int.ofNat n + 1) + 1)
    rw [zneg_add, zadd_assoc, zneg_add_self, zadd_zero, ← zneg_add, zneg_mul_neg]
    exact znonneg_mul (znonneg_ofNat (n+1)) (znonneg_ofNat n)

private theorem half_floor (k : Int) : 4 ≤ (4*k + 2)*(4*k + 2) := by
  have e : (4*k + 2)*(4*k + 2) = 4 + 16*(k*(k+1)) := by
    let w := PExpr.add (.mul (.const 4) (.var 0)) (.const 2)
    exact zring_eq (env := fun _ => k) (e₁ := .mul w w)
      (e₂ := .add (.const 4) (.mul (.const 16) (.mul (.var 0) (.add (.var 0) (.const 1))))) rfl
  rw [e]
  exact zle_add_left (znonneg_mul (znonneg_ofNat 16) (consecutive k)) 4

private theorem tiny_four (k : Int) (h : (4*k)*(4*k) ≤ 4) : (4*k)*(4*k) = 0 := by
  have e : (4*k)*(4*k) = 16*(k*k) := zmul_swap_pair 4 k 4 k
  rw [e] at h ⊢
  obtain ⟨s, hs⟩ := zle_elim (zsq_nonneg k)
  rw [zsub_zero] at hs
  rw [hs] at h ⊢
  cases s with
  | zero => rfl
  | succ t =>
    have h1 : (1 : Int) ≤ Int.ofNat (t+1) := zle_add_right (znonneg_ofNat t) 1
    have h2 : (16 : Int) ≤ 4 :=
      zle_trans (zle_mul_nonneg_left (znonneg_ofNat 16) h1) h
    exact False.elim (znot_le_of_lt (show (4 : Int) < 16 from zlt_intro (k:=11) rfl) h2)

theorem row_value {z p : Int} (s : Sign p) (h : z*z ≤ 4)
    (k : Int) (e : z = 4*k + (p - 1)) : z*z = 2 + (-2)*p := by
  cases s with
  | inl hp =>
    rw [hp] at e ⊢
    change z = 4*k + 0 at e
    rw [zadd_zero] at e
    rw [e] at h ⊢
    exact tiny_four k h
  | inr hp =>
    rw [hp] at e ⊢
    have he : z = 4*(k + (-1)) + 2 := by
      rw [e, zmul_add, zadd_assoc]
      rfl
    apply zle_antisymm h
    rw [he]
    exact half_floor _

theorem column_floor {z p : Int} (s : Sign p)
    (k : Int) (e : z = 4*k + 2 + (p - 1)) : 2 + 2*p ≤ z*z := by
  cases s with
  | inl hp =>
    rw [hp] at e ⊢
    rw [e, zsub_self, zadd_zero]
    exact half_floor k
  | inr hp =>
    rw [hp]
    exact zsq_nonneg _

theorem reduce_residue {z n p : Int} (q t : Int) (hn : n = 4*q+t)
    (hr : ∃ k : Int, z = n + (p - 1) + 4*k) :
    ∃ l : Int, z = 4*l + t + (p - 1) := by
  obtain ⟨k, hk⟩ := hr
  refine ⟨q+k, ?_⟩
  rw [hk, hn, zmul_add, zadd_assoc (4*q) t, zadd_assoc (4*q) (4*k),
    zadd_assoc (4*q), zadd_comm (t + _), zadd_assoc, zadd_assoc (4*k)]

end BarbaFrame

end
