/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Barba

@[expose] public section

namespace BarbaFrame
open CoreInit

namespace Boundary

def rows : List Nat := [0,1,2,3,4]
def cols : List Nat := [0,1,2,3]

/- The first four rows form a negative rectangle across the two
   parity classes. The fifth gives the required surplus of one. -/
def X : Nat → Nat → Int
  | 1, 2 | 1, 3 | 2, 3 | 3, 1 | 4, 1 | 4, 3 => -1
  | _, _ => 1

private theorem apart {x y : Nat} {ys : List Nat} (h : decide (x = y) = false) (ht : x ∉ ys) :
    x ∉ y::ys := by
  intro e
  cases e with
  | head => exact of_decide_eq_false h rfl
  | tail _ w => exact ht w

private theorem sr : Simple rows := by
  refine ⟨?_, ?_, ?_, ?_, ?_, True.intro⟩
  all_goals repeat' first | apply apart | rfl | intro e; cases e

private theorem sc : Simple cols := by
  refine ⟨?_, ?_, ?_, ?_, True.intro⟩
  all_goals repeat' first | apply apart | rfl | intro e; cases e

private theorem five (i : Nat) (hi : i ∈ rows) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
  cases hi with
  | head => exact Or.inl rfl
  | tail _ h =>
    cases h with
    | head => exact Or.inr (Or.inl rfl)
    | tail _ h =>
      cases h with
      | head => exact Or.inr (Or.inr (Or.inl rfl))
      | tail _ h =>
        cases h with
        | head => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | tail _ h =>
          cases h with
          | head => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | tail _ h => cases h

private theorem entry_sign (i j : Nat) : Sign (X i j) := by
  unfold X
  split <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem packX : Packed rows cols X := by
  intro i hi k hk h
  rcases five i hi with e|e|e|e|e <;> subst i
  all_goals rcases five k hk with e|e|e|e|e <;> subst k
  all_goals first | exact False.elim (h rfl) | exact zle_refl 4 | exact znonneg_ofNat 4

private theorem force (u v : Int) (a : Sign u) (b : Sign v) (h : u*2+v=1) : u=1 := by
  cases a with
  | inl e => exact e
  | inr e =>
    rw [e] at h
    cases b with
    | inl ev => rw [ev] at h; cases h
    | inr ev => rw [ev] at h; cases h

theorem obstruction :
    Simple rows ∧ Simple cols ∧ Signed rows cols X ∧ Packed rows cols X ∧
    ∀ s e : Nat → Int, (∀ i, i ∈ rows → Sign (s i)) →
      ¬ Barba rows cols (fun i j => s i * X i j) e := by
  refine ⟨sr, sc, fun i _ j _ => entry_sign i j, packX, ?_⟩
  intro s e hs hb
  have h0 : 0 ∈ rows := .head _
  have h1 : 1 ∈ rows := .tail _ (.head _)
  have h2 : 2 ∈ rows := .tail _ (.tail _ (.head _))
  have h3 : 3 ∈ rows := .tail _ (.tail _ (.tail _ (.head _)))
  have pair (i j : Nat) (hi : i ∈ rows) (hj : j ∈ rows) (ne : i ≠ j) :
      s i * s j * dot cols (X i) (X j) + e i * e j = 1 := by
    rw [← switched_dot]
    exact hb.right.right i hi j hj ne
  have hu (i j : Nat) (hi : i ∈ rows) (hj : j ∈ rows) (ne : i ≠ j)
      (d : dot cols (X i) (X j) = 2) : s i * s j = 1 := by
    have z := pair i j hi hj ne
    rw [d] at z
    exact force _ _ (sign_mul (hs i hi) (hs j hj))
      (sign_mul (hb.right.left i hi) (hb.right.left j hj)) z
  have a := hu 0 2 h0 h2 (of_decide_eq_false rfl) rfl
  have b := hu 0 3 h0 h3 (of_decide_eq_false rfl) rfl
  have c := hu 1 2 h1 h2 (of_decide_eq_false rfl) rfl
  have d : s 1 * s 3 = 1 := by
    have eq := zmul_swap_pair (s 0) (s 3) (s 2) (s 1)
    rw [b, a, zmul_comm (s 2), c, zone_mul, zone_mul, zmul_comm (s 3)] at eq
    exact eq.symm
  have z := pair 1 3 h1 h3 (of_decide_eq_false rfl)
  rw [d, zone_mul] at z
  change (-2 : Int) + e 1 * e 3 = 1 at z
  cases sign_mul (hb.right.left 1 h1) (hb.right.left 3 h3) with
  | inl f => rw [f] at z; cases z
  | inr f => rw [f] at z; cases z

end Boundary
end BarbaFrame

end
