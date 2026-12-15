/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Saturation
public import BarbaDyadic.BarbaFrame.Square

@[expose] public section

namespace BarbaFrame
open CoreInit

private theorem roots_four (z : Int) (h : z*z = 4) : z = 2 ∨ z = -2 := by
  have e : (mag z + 2) * mag z = (mag z + 2) * 2 := by
    rw [zadd_mul, zadd_mul, mag_sq, h, zmul_comm 2 (mag z), zadd_comm]
    rfl
  have hm := zeq_of_pos_mul_eq (znonneg_add_pos (mag_nn z) (zpos_of_nat_succ 1)) e
  cases mag_cases z with
  | inl hz => exact Or.inl (hz.symm.trans hm)
  | inr hz =>
    have h' := congrArg Neg.neg (hz.symm.trans hm)
    rw [zneg_neg] at h'
    exact Or.inr h'

namespace Frame
variable {α β : Type} (F : Frame α β) [DecidableEq α] [DecidableEq β]

/-- A misoriented cross pair would consume at least the entire budget,
    plus the product of the two absolute scores. -/
theorem wrong_sign (i k : α) (hi : i ∈ F.rs) (hk : k ∈ F.rs)
    (hop : F.p i * F.p k = -1) (bad : F.σ i * F.σ k * F.B i k = -2) :
    2 * F.n + mag (F.score i) * mag (F.score k) ≤ F.T := by
  let u := F.σ i * F.σ k
  let w := dot F.cs (fun j => dot F.cs (F.R j) (F.X i)) (F.X k)
  have h : w + F.score i * F.score k = F.n * F.B i k := by
    have e := sandwich F.rs F.cs F.hr F.hc F.X F.n i k hi hk
    change dot F.cs (fun j => dot F.cs (F.C j) (F.X i)) (F.X k) =
      dot F.rs (F.B i) (F.B k) + F.n * F.B i k at e
    rw [F.cross i hi k hk hop, zzero_add] at e
    refine Eq.trans ?_ e
    unfold w
    change _ + F.score i * dot F.cs F.v (F.X k) = _
    rw [dot, dot, dot, ← mul_sum, ← sum_add]
    apply sum_congr
    intro j _
    change dot F.cs (F.R j) (F.X i) * F.X k j + _ = dot F.cs (F.C j) (F.X i) * F.X k j
    rw [F.action, zadd_mul, zmul_comm (F.v j) (F.score i), zmul_assoc]
  have e := congrArg (u * ·) h
  change u * (w + F.score i * F.score k) = u * (F.n * F.B i k) at e
  change u * F.B i k = -2 at bad
  rw [zmul_add, ← zmul_assoc u F.n, zmul_comm u F.n, zmul_assoc F.n, bad,
    zmul_comm F.n (-2), zneg_mul] at e
  unfold u σ at e
  rw [zmul_swap_pair _ _ (F.score i) (F.score k), oriented, oriented] at e
  change u * w + mag (F.score i) * mag (F.score k) = -(2 * F.n) at e
  have hu : Sign (-u) := by
    have h' : Sign u := sign_mul (unit_orientation _) (unit_orientation _)
    cases h' with
    | inl he => rw [he]; exact Or.inr rfl
    | inr he => rw [he, zneg_neg]; exact Or.inl rfl
  have eq : 2*F.n + mag (F.score i)*mag (F.score k) = -u * w := by
    rw [zneg_mul]
    apply zadd_left_cancel (x:=u*w)
    rw [zadd_neg_self, ← zadd_assoc, zadd_comm (u*w), zadd_assoc, e, zadd_neg_self]
  rw [eq]
  exact F.pairing i k hi hk _ hu

/-- No choice of row signs is needed from an external certificate. -/
theorem switched (hm : F.m = F.n+1) (i : α) (hi : i ∈ F.rs) (k : α) (hk : k ∈ F.rs) :
    F.B i k = (F.σ i * F.σ k) * (1 - F.p i * F.p k) := by
  cases sign_mul (F.ps i hi) (F.ps k hk) with
  | inl e => rw [F.same i hi k hk e, e, zsub_self, zmul_zero]
  | inr e =>
    let u := F.σ i * F.σ k
    have hs : u*u = 1 := sign_sq (sign_mul (unit_orientation _) (unit_orientation _))
    have eq : (u * F.B i k) * (u * F.B i k) = 4 := by
      rw [zmul_swap_pair, hs, zone_mul, F.b_square i hi k hk, e]
      rfl
    cases roots_four _ eq with
    | inl h =>
      have he := congrArg (u * ·) h
      change u * (u * F.B i k) = u * 2 at he
      rw [← zmul_assoc, hs, zone_mul] at he
      rw [e]
      exact he
    | inr h =>
      have wrong := F.wrong_sign i k hi hk e h
      have hn := zle_add_left (znonneg_mul (mag_nn (F.score i)) (mag_nn (F.score k))) (2*F.n)
      rw [zadd_zero] at hn
      have ht := zle_trans hn wrong
      have hp := zpos_mul (positive_mag (F.nonzero_at_boundary hm ht i hi))
        (positive_mag (F.nonzero_at_boundary hm ht k hk))
      have hlt := zlt_add_left hp (2*F.n)
      rw [zadd_zero] at hlt
      exact False.elim (znot_le_of_lt hlt (zle_trans wrong (F.limits hm).right))

theorem rigidity (hm : F.m = F.n+1) : F.r * F.r = 2*F.n + 1 :=
  zle_antisymm (F.imbalance_max hm)
    (F.psd_imbalance hm F.σ (fun _ _ => unit_orientation _) (F.switched hm))

/-- After switching by the scores, appending the row parity column
    makes all distinct inner products one. -/
theorem completion (hm : F.m = F.n+1) :
    ∀ i, i ∈ F.rs → ∀ k, k ∈ F.rs → i ≠ k →
      (F.σ i * F.σ k) * dot F.cs (F.X i) (F.X k) + F.p i * F.p k = 1 := by
  intro i hi k hk h
  have e := F.switched hm i hi k hk
  rw [B, gram_off _ _ _ h] at e
  have hs : Sign (F.σ i * F.σ k) := sign_mul (unit_orientation _) (unit_orientation _)
  rw [e, ← zmul_assoc, sign_sq hs, zone_mul, zsub_eq_add_neg, zadd_assoc, zneg_add_self,
    zadd_zero]

end Frame

theorem necessary_square {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4*k)
    (h : Realizes n (n+1)) : ∃ r : Int, r*r = 2*Int.ofNat n + 1 := by
  obtain ⟨α, β, rs, cs, X, da, db, hc, hr, sr, sc, s, p⟩ := h
  obtain ⟨q, hq⟩ := hd
  have nc : card cs = Int.ofNat n := congrArg Int.ofNat hc
  have large : 8 ≤ card cs := by
    rw [nc]
    obtain ⟨t, ht⟩ := nat_exists_eq_add_of_le hn
    rw [ht]
    exact zle_add_left (znonneg_ofNat t) 8
  let F : Frame α β := ⟨rs, cs, X, sr, sc, s, p,
    ⟨Int.ofNat q, nc.trans (congrArg Int.ofNat hq)⟩, large⟩
  have e : F.m = F.n + 1 := (congrArg Int.ofNat hr).trans (congrArg (· + 1) nc.symm)
  exact ⟨F.r, (@Frame.rigidity α β F da db e).trans (congrArg (fun z => 2*z + 1) nc)⟩

end BarbaFrame

end
