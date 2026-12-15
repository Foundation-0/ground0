/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Barba
public import BarbaDyadic.BarbaFrame.Dyadic
public import BarbaDyadic.BarbaFrame.Sylvester
public import BarbaDyadic.BarbaFrame.Examples

@[expose] public section

namespace BarbaFrame
open CoreInit

theorem nonsquare_upper {n m : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4*k)
    (ns : ∀ r : Int, r*r ≠ 2 * Int.ofNat n + 1) (h : Realizes n m) : m ≤ n := by
  cases nat_lt_or_ge_af n m with
  | inr hm => exact hm
  | inl hm =>
    have e := Nat.le_antisymm (upper hn hd h) hm
    obtain ⟨r, hr⟩ := necessary_square hn hd (e ▸ h)
    exact False.elim (ns r hr)

private theorem powers (k : Nat) :
    8 ≤ 2^(k+3) ∧ ∃ d : Nat, 2^(k+3) = 4*d := by
  induction k with
  | zero => exact ⟨Nat.le_refl 8, 2, rfl⟩
  | succ k ih =>
    obtain ⟨h, d, hd⟩ := ih
    change 8 ≤ 2^(k+3)*2 ∧ ∃ t : Nat, 2^(k+3)*2 = 4*t
    exact ⟨Nat.le_trans (show 8 ≤ 8*2 from Nat.le.intro (k:=8) rfl)
      (nat_mul_le_mul_right_af 2 h), d*2, by rw [hd, nat_mul_assoc_af]⟩

/-- Even with two units of inner-product tolerance, Sylvester is optimal
    in every dyadic dimension at least eight. -/
theorem sharp_dyadic (k : Nat) : Sharp (2^(k+3)) (2^(k+3)) :=
  ⟨sylvester _, fun _ => nonsquare_upper (powers k).left (powers k).right (dyadic_nonsquare k)⟩

theorem sharp12 : Sharp 12 13 :=
  ⟨frame12, fun _ => upper (Nat.le.intro (k:=4) rfl) ⟨3, rfl⟩⟩

theorem sharp24 : Sharp 24 25 :=
  ⟨frame24, fun _ => upper (Nat.le.intro (k:=16) rfl) ⟨6, rfl⟩⟩

theorem sharp112 : Sharp 112 113 :=
  ⟨frame112, fun _ => upper (Nat.le.intro (k:=104) rfl) ⟨28, rfl⟩⟩

theorem sharp264 : Sharp 264 265 :=
  ⟨frame264, fun _ => upper (Nat.le.intro (k:=256) rfl) ⟨66, rfl⟩⟩

theorem sharp760 : Sharp 760 761 :=
  ⟨frame760, fun _ => upper (Nat.le.intro (k:=752) rfl) ⟨190, rfl⟩⟩

end BarbaFrame

end
