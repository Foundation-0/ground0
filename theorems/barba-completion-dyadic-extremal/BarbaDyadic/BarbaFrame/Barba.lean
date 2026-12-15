/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Rigidity

@[expose] public section

namespace BarbaFrame
open CoreInit

variable {α β : Type}

/-- A sign matrix with a distinguished last column e. The diagonal is
    the row length, and all off-diagonal inner products are one. -/
def Barba (rs : List α) (cs : List β) (Y : α → β → Int) (e : α → Int) :=
  Signed rs cs Y ∧ (∀ i, i ∈ rs → Sign (e i)) ∧
  ∀ i, i ∈ rs → ∀ k, k ∈ rs → i ≠ k → dot cs (Y i) (Y k) + e i * e k = 1

def HasBarba (n : Nat) : Prop :=
  ∃ (α β : Type) (rs : List α) (cs : List β) (Y : α → β → Int) (e : α → Int)
      (_ : DecidableEq α) (_ : DecidableEq β),
    cs.length = n ∧ rs.length = n+1 ∧ Simple rs ∧ Simple cs ∧ Barba rs cs Y e

theorem switched_dot (cs : List β) (X : α → β → Int) (s : α → Int) (i k : α) :
    dot cs (fun j => s i * X i j) (fun j => s k * X k j) =
      (s i * s k) * dot cs (X i) (X k) := by
  unfold dot
  rw [← mul_sum]
  exact sum_congr cs (fun _ _ => zmul_swap_pair _ _ _ _)

theorem Frame.barba (F : Frame α β) [DecidableEq α] [DecidableEq β]
    (hm : F.m = F.n+1) :
    Barba F.rs F.cs (fun i j => F.σ i * F.X i j) F.p := by
  refine ⟨fun i hi j hj => sign_mul (unit_orientation _) (F.sign i hi j hj), F.ps, ?_⟩
  intro i hi k hk ne
  rw [switched_dot]
  exact F.completion hm i hi k hk ne

theorem puncture {rs : List α} {cs : List β} {Y : α → β → Int} {e : α → Int}
    (h : Barba rs cs Y e) : Packed rs cs Y := by
  intro i hi k hk ne
  have eq := h.right.right i hi k hk ne
  have ed : dot cs (Y i) (Y k) = 1 - e i * e k := by
    rw [← eq, zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero]
  rw [ed]
  cases sign_mul (h.right.left i hi) (h.right.left k hk) with
  | inl hp => rw [hp]; exact znonneg_ofNat 4
  | inr hp => rw [hp]; exact zle_refl 4

/-- Equivalence at the extremal size. The stronger forward statement
    Frame.barba applies to each individual witness. -/
theorem sharp_iff_barba {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4*k) :
    Sharp n (n+1) ↔ HasBarba n := by
  constructor
  · intro h
    obtain ⟨α, β, rs, cs, X, da, db, hc, hr, sr, sc, s, p⟩ := h.left
    obtain ⟨q, hq⟩ := hd
    have nc : card cs = Int.ofNat n := congrArg Int.ofNat hc
    have large : 8 ≤ card cs := by
      rw [nc]
      obtain ⟨t, ht⟩ := nat_exists_eq_add_of_le hn
      rw [ht]
      exact zle_add_left (znonneg_ofNat t) 8
    let F : Frame α β := ⟨rs, cs, X, sr, sc, s, p, ⟨Int.ofNat q, nc.trans
      (congrArg Int.ofNat hq)⟩, large⟩
    have e : F.m = F.n + 1 := (congrArg Int.ofNat hr).trans (congrArg (· + 1) nc.symm)
    exact ⟨α, β, rs, cs, _, _, da, db, hc, hr, sr, sc, @Frame.barba α β F da db e⟩
  · intro h
    obtain ⟨α, β, rs, cs, X, e, da, db, hc, hr, sr, sc, hb⟩ := h
    exact ⟨⟨α, β, rs, cs, X, da, db, hc, hr, sr, sc, hb.left, puncture hb⟩,
      fun _ => upper hn hd⟩

end BarbaFrame

end
