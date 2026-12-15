/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Bound
public import BarbaDyadic.BarbaFrame.Degrees

@[expose] public section

namespace BarbaFrame
open CoreInit

theorem mul_cancel_le {a b c : Int} (hc : 0 < c) (h : c*a ≤ c*b) : a ≤ b := by
  apply zle_of_nonneg_diff
  apply znonneg_of_pos_mul_nonneg hc
  rw [zmul_sub]
  exact znonneg_diff_of_le h

private theorem step_sign (k u : Int) (h : Sign u) : 0 ≤ k*(k+u) := by
  cases h with
  | inl e => rw [e]; exact consecutive _
  | inr e =>
    have h' := consecutive (k + (-1))
    rw [zadd_assoc, zneg_add_self, zadd_zero, zmul_comm] at h'
    rw [e]
    exact h'

theorem mag_cases (z : Int) : mag z = z ∨ mag z = -z := by
  cases z with
  | ofNat _ => exact Or.inl rfl
  | negSucc _ => exact Or.inr rfl

private theorem lattice_cost (k u : Int) (h : Sign u) :
    4 * mag (4*k) ≤ (4*k)*(4*k) ∧
    (4*k)*(4*k) + 2 ≤ 2 * ((4*k+u)*(4*k+u)) := by
  let a := PExpr.var 0
  let b := PExpr.var 1
  let t := pconst 4 * a
  constructor
  · have he : ∃ v, Sign v ∧ mag (4*k) = -(4*k*v) := by
      cases mag_cases (4*k) with
      | inl e => exact ⟨-1, Or.inr rfl, by rw [e, zmul_neg, zmul_one, zneg_neg]⟩
      | inr e => exact ⟨1, Or.inl rfl, by rw [e, zmul_one]⟩
    obtain ⟨v, hv, ev⟩ := he
    apply zle_of_nonneg_diff
    rw [ev]
    have eq : 4*k*(4*k) - 4 * (-(4*k*v)) = 16*(k*(k+v)) := by
      let env : Nat → Int | 0 => k | _ => v
      exact zring_eq (env := env)
        (e₁ := t * t - pconst 4 * .neg (t * b))
        (e₂ := pconst 16 * (a * (a + b))) rfl
    rw [eq]
    exact znonneg_mul (znonneg_ofNat 16) (step_sign _ _ hv)
  · apply zle_of_nonneg_diff
    have eq : 2*((4*k+u)*(4*k+u)) - (4*k*(4*k)+2) =
        16*(k*(k+u)) + 2*(u*u-1) := by
      let env : Nat → Int | 0 => k | _ => u
      exact zring_eq (env := env)
        (e₁ := pconst 2 * ((t + b) * (t + b)) - (t * t + pconst 2))
        (e₂ := pconst 16 * (a * (a + b)) + pconst 2 * (b * b - pconst 1)) rfl
    rw [eq, sign_sq h, zsub_self, zmul_zero, zadd_zero]
    exact znonneg_mul (znonneg_ofNat 16) (step_sign _ _ h)

variable {α β : Type}

theorem sign_sum (xs : List α) (f : α → Int) (h : ∀ i, i ∈ xs → Sign (f i)) :
    ∃ k : Int, sum xs f = card xs + 2*k := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons i xs ih =>
    obtain ⟨k, hk⟩ := ih (fun j hj => h j (.tail _ hj))
    have hi : ∃ d : Int, f i = 1 + 2*d := by
      cases h i (.head _) with
      | inl he => exact ⟨0, he⟩
      | inr he => exact ⟨-1, by rw [he]; rfl⟩
    obtain ⟨d, hd⟩ := hi
    exact ⟨k+d, by rw [sum, hd, hk, card_cons, zmul_add, zadd_comm (1 + _), zadd_four_swap]⟩

namespace Frame
variable (F : Frame α β)

theorem imbalance_min (hm : F.m = F.n+1) : 1 ≤ F.r * F.r := by
  obtain ⟨q, hq⟩ := F.div4
  obtain ⟨k, hk⟩ := sign_sum F.rs F.p F.ps
  have hr : F.r = 2*(2*q+k)+1 := by
    change F.r = F.m + 2*k at hk
    change F.n = 4*q at hq
    rw [hk, hm, hq, zmul_add, ← zmul_assoc 2 2, zadd_assoc, zadd_comm (1 : Int), zadd_assoc]
    rfl
  have h : ∀ t : Int, (2*t+1)*(2*t+1) = 1 + 4*(t*(t+1)) := by
    intro t
    let a := PExpr.var 0
    let b := pconst 2 * a + pconst 1
    exact zring_eq (env := fun _ => t) (e₁ := b * b)
      (e₂ := pconst 1 + pconst 4 * (a * (a + pconst 1))) rfl
  rw [hr, h]
  exact zle_add_left (znonneg_mul (znonneg_ofNat 4) (consecutive _)) 1

variable [DecidableEq β]

/-- Remove the rank-one lift of column parity. Every remaining entry
    is divisible by four in the one-extra-row case. -/
def R (j l : β) := F.C j l - F.v j * F.v l

def T := sum F.cs (fun j => sum F.cs (fun l => mag (F.R j l)))
def S := energy F.cs F.R

theorem R_sym (j l : β) : F.R j l = F.R l j := by
  unfold R C
  rw [gram_sym _ _ _ j l, zmul_comm (F.v j)]

theorem R_zero (hm : F.m = F.n + 1) (j : β) (hj : j ∈ F.cs) : F.R j j = 0 := by
  unfold R
  rw [F.c_diag j hj, sign_sq (F.vs _ hj), hm, zadd_comm F.n, zsub_eq_add_neg (1 + F.n),
    zadd_assoc, zadd_neg_self, zadd_zero, zsub_self]

theorem cost (hm : F.m = F.n+1) (j : β) (hj : j ∈ F.cs) (l : β) (hl : l ∈ F.cs) :
    4 * mag (F.R j l) ≤ F.R j l * F.R j l ∧
    F.R j l * F.R j l + 2 ≤ 2 * (F.C j l * F.C j l) := by
  have e : ∃ k : Int, F.R j l = 4*k := by
    cases (inferInstance : Decidable (j = l)) with
    | isTrue h => exact ⟨0, by rw [h, F.R_zero hm l hl]; rfl⟩
    | isFalse h =>
      obtain ⟨q, hq⟩ := F.div4
      obtain ⟨k, hk⟩ := reduce_residue q 1 (hm.trans (congrArg (· + 1) hq))
        (residue F.rs _ _ (signed_tr F.sign j hj) (signed_tr F.sign l hl))
      change dot F.rs (tr F.X j) (tr F.X l) = 4*k + 1 + (F.v j * F.v l - 1) at hk
      refine ⟨k, ?_⟩
      unfold R C
      rw [gram_off _ _ _ h, hk, zadd_assoc, zadd_comm (1 : Int),
        zsub_eq_add_neg _ 1, zadd_assoc _ (-1), zneg_add_self, zadd_zero,
        zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero]
  obtain ⟨k, hk⟩ := e
  have he : F.C j l = 4*k + F.v j * F.v l := by
    rw [← hk, R, zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero]
  rw [hk, he]
  exact lattice_cost k _ (sign_mul (F.vs j hj) (F.vs l hl))

theorem mass_cost (hm : F.m = F.n+1) : 4 * F.T ≤ F.S := by
  unfold T S energy
  rw [← mul_sum]
  apply sum_le
  intro j hj
  rw [← mul_sum]
  exact sum_le F.cs (fun l hl => (F.cost hm j hj l hl).left)

theorem energy_cost (hm : F.m = F.n+1) :
    F.S + F.n * (F.n * 2) ≤ 2 * energy F.cs F.C := by
  unfold S energy
  rw [← sum_const F.cs, ← sum_add, ← mul_sum]
  apply sum_le
  intro j hj
  rw [← sum_const F.cs, dot, dot, ← sum_add, ← mul_sum]
  exact sum_le F.cs (fun l hl => (F.cost hm j hj l hl).right)

variable [DecidableEq α]

theorem budget (hm : F.m = F.n+1) : F.S + 4 * (F.r*F.r) ≤ 8 * F.n + 4 := by
  have e := F.second_moment
  rw [hm, zadd_comm F.n 1, zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero, zmul_one] at e
  have ee : energy F.cs F.C = (1+F.n)*((1+F.n)*2) + (-2)*(F.r*F.r) - F.n*F.n := by
    rw [e, zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero]
  have h := znonneg_diff_of_le (F.energy_cost hm)
  rw [ee] at h
  apply zle_of_nonneg_diff
  refine Eq.mp (congrArg (fun z : Int => 0 ≤ z) ?_) h
  let env : Nat → Int | 0 => F.n | 1 => F.r | _ => F.S
  let a := PExpr.var 0
  let b := PExpr.var 1
  let c := PExpr.var 2
  let u := pconst 1 + a
  exact zring_eq (env := env)
    (e₁ := pconst 2 * (u * (u * pconst 2) + pconst (-2) * (b * b) - a * a)
        - (c + a * (a * pconst 2)))
    (e₂ := pconst 8 * a + pconst 4 - (c + pconst 4 * (b * b))) rfl

theorem limits (hm : F.m = F.n+1) : F.S ≤ 8*F.n ∧ F.T ≤ 2*F.n := by
  have h := zle_trans (zle_add_left (zle_mul_nonneg_left (znonneg_ofNat 4)
    (F.imbalance_min hm)) F.S) (F.budget hm)
  rw [zmul_one, zadd_comm F.S, zadd_comm (8*F.n)] at h
  have hs := zle_of_add_le_add_left h
  refine ⟨hs, mul_cancel_le (zpos_of_nat_succ 3) ?_⟩
  rw [← zmul_assoc]
  exact zle_trans (F.mass_cost hm) hs

theorem imbalance_max (hm : F.m = F.n+1) : F.r*F.r ≤ 2*F.n + 1 := by
  have hs : 0 ≤ F.S := sum_nn F.cs _ (fun _ _ =>
    sum_nn F.cs _ (fun _ _ => zsq_nonneg _))
  have h := zle_trans (zle_add_right hs _) (F.budget hm)
  rw [zzero_add] at h
  apply mul_cancel_le (zpos_of_nat_succ 3)
  rw [zmul_add, ← zmul_assoc _ 2 F.n, zmul_one]
  exact h
end Frame
end BarbaFrame

end
