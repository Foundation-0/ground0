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

private theorem find_opposite (xs : List α) (p : α → Int)
    (hp : ∀ i, i ∈ xs → Sign (p i)) (a : Int) (ha : Sign a) :
    (∃ k, k ∈ xs ∧ a*p k = -1) ∨ sum xs p = card xs * a := by
  induction xs with
  | nil => exact Or.inr (zzero_mul a).symm
  | cons i xs ih =>
    cases sign_mul ha (hp i (.head _)) with
    | inr he => exact Or.inl ⟨i, .head _, he⟩
    | inl he =>
      cases ih (fun k hk => hp k (.tail _ hk)) with
      | inl h =>
        obtain ⟨k, hk, he'⟩ := h
        exact Or.inl ⟨k, .tail _ hk, he'⟩
      | inr h =>
        have e := congrArg (a * ·) he
        change a * (a*p i) = a*1 at e
        rw [← zmul_assoc, sign_sq ha, zone_mul, zmul_one] at e
        exact Or.inr (by rw [sum, e, h, card_cons, zadd_mul, zone_mul, zadd_comm])

private theorem sign_pair (u v : Int) (hv : Sign v) (h : u*v = 1) : u = v := by
  have e := congrArg (· * v) h
  change u*v*v = 1*v at e
  rw [zmul_assoc, sign_sq hv, zmul_one, zone_mul] at e
  exact e

namespace Frame
variable (F : Frame α β) [DecidableEq α] [DecidableEq β]

theorem opposite_exists (hm : F.m = F.n+1) (i : α) (hi : i ∈ F.rs) :
    ∃ l, l ∈ F.rs ∧ F.p i*F.p l = -1 := by
  cases find_opposite F.rs F.p F.ps _ (F.ps i hi) with
  | inl he => exact he
  | inr he =>
    change F.r = F.m*F.p i at he
    have e := F.rigidity hm
    rw [he, zmul_swap_pair, sign_sq (F.ps i hi), zmul_one, hm, zadd_mul, zone_mul,
      zmul_add, zmul_one, zadd_assoc (F.n*F.n), ← zadd_assoc F.n F.n, ← ztwo_mul] at e
    have nz := zne_of_lt (zpos_mul F.pos F.pos)
    exact False.elim (nz (zadd_right_cancel (e.trans (zzero_add _).symm)).symm)

private theorem opposite_switch (hm : F.m = F.n+1) (u e : α → Int)
    (hu : ∀ i, i ∈ F.rs → Sign (u i))
    (hb : Barba F.rs F.cs (fun i j => u i * F.X i j) e)
    (i : α) (hi : i ∈ F.rs) (k : α) (hk : k ∈ F.rs) (hop : F.p i*F.p k = -1) :
    u i * u k = F.σ i * F.σ k := by
  have ne : i ≠ k := by
    intro h
    rw [h, sign_sq (F.ps k hk)] at hop
    cases hop
  have ec := hb.right.right i hi k hk ne
  have eq := F.switched hm i hi k hk
  rw [B, gram_off _ _ _ ne, hop] at eq
  rw [switched_dot, eq, ← zmul_assoc] at ec
  have s : Sign (F.σ i*F.σ k) := sign_mul (unit_orientation _) (unit_orientation _)
  have t := sign_mul (hu i hi) (hu k hk)
  cases sign_mul t s with
  | inl h => exact sign_pair _ _ s h
  | inr h =>
    rw [h] at ec
    cases sign_mul (hb.right.left _ hi) (hb.right.left _ hk) with
    | inl hc => rw [hc] at ec; cases ec
    | inr hc => rw [hc] at ec; cases ec

/-- Relative signs are unique. Only a global reversal of the row switches
    and an independent global reversal of the extra column can remain. -/
theorem unique_completion (hm : F.m = F.n+1) (u e : α → Int)
    (hu : ∀ i, i ∈ F.rs → Sign (u i))
    (hb : Barba F.rs F.cs (fun i j => u i * F.X i j) e)
    (i : α) (hi : i ∈ F.rs) (k : α) (hk : k ∈ F.rs) :
    u i * u k = F.σ i * F.σ k ∧ e i * e k = F.p i * F.p k := by
  have eq : u i * u k = F.σ i * F.σ k := by
    cases sign_mul (F.ps i hi) (F.ps k hk) with
    | inr h => exact F.opposite_switch hm u e hu hb i hi k hk h
    | inl h =>
      obtain ⟨l, hl, hop⟩ := F.opposite_exists hm i hi
      have h' : F.p k * F.p l = -1 := by
        rw [← sign_pair _ _ (F.ps k hk) h]
        exact hop
      have a := F.opposite_switch hm u e hu hb i hi l hl hop
      have b := F.opposite_switch hm u e hu hb k hk l hl h'
      have ab := CoreInit.congrArg2 (· * ·) a b
      have sl : Sign (F.σ l) := unit_orientation _
      change (u i*u l)*(u k*u l) = (F.σ i*F.σ l)*(F.σ k*F.σ l) at ab
      rw [zmul_swap_pair, sign_sq (hu l hl), zmul_one, zmul_swap_pair (F.σ i),
        sign_sq sl, zmul_one] at ab
      exact ab
  refine ⟨eq, ?_⟩
  cases (inferInstance : Decidable (i = k)) with
  | isTrue h => rw [h, sign_sq (hb.right.left k hk), sign_sq (F.ps k hk)]
  | isFalse h =>
    have he := hb.right.right i hi k hk h
    rw [switched_dot, eq] at he
    exact zadd_left_cancel (he.trans (F.completion hm i hi k hk h).symm)

end Frame
end BarbaFrame

end
