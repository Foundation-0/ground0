/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Operators

@[expose] public section

namespace BarbaFrame
open CoreInit

instance : Add PExpr := ⟨PExpr.add⟩
instance : Sub PExpr := ⟨PExpr.sub⟩
instance : Mul PExpr := ⟨PExpr.mul⟩
abbrev pconst := PExpr.const

variable {α β : Type}

-- Index data and their proofs need neither constructor-injectivity nor size helpers.
set_option genInjectivity false in
set_option genSizeOf false in
structure Frame (α β : Type) where
  rs : List α
  cs : List β
  X : α → β → Int
  hr : Simple rs
  hc : Simple cs
  sign : Signed rs cs X
  pack : Packed rs cs X
  div4 : ∃ q : Int, card cs = 4*q
  large : 8 ≤ card cs

namespace Frame
variable (F : Frame α β)

abbrev n := card F.cs
abbrev m := card F.rs
def p (i : α) := parity F.cs (F.X i)
def v (j : β) := parity F.rs (tr F.X j)
def r := sum F.rs F.p

theorem ps (i : α) (hi : i ∈ F.rs) : Sign (F.p i) :=
  parity_sign _ _ (F.sign i hi)
theorem vs (j : β) (hj : j ∈ F.cs) : Sign (F.v j) :=
  parity_sign _ _ (signed_tr F.sign j hj)

variable [DecidableEq α]
abbrev B := gram F.cs F.X F.n

theorem b_diag (i : α) (hi : i ∈ F.rs) : F.B i i = 0 :=
  (gram_self _ _ _ i (F.sign i hi)).trans (zsub_self _)

theorem b_square (i : α) (hi : i ∈ F.rs) (k : α) (hk : k ∈ F.rs) :
    F.B i k * F.B i k = 2 + (-2) * (F.p i * F.p k) := by
  cases (inferInstance : Decidable (i = k)) with
  | isTrue h => rw [h, F.b_diag k hk, sign_sq (F.ps k hk)]; rfl
  | isFalse h =>
    rw [B, gram_off _ _ _ h]
    obtain ⟨q, hq⟩ := F.div4
    obtain ⟨l, hl⟩ := reduce_residue q 0 (hq.trans (zadd_zero _).symm)
      (residue F.cs _ _ (F.sign i hi) (F.sign k hk))
    rw [zadd_zero] at hl
    exact row_value (sign_mul (F.ps i hi) (F.ps k hk)) (F.pack i hi k hk h) l hl

theorem row_energy :
    energy F.rs F.B = F.m * (F.m * 2) + (-2) * (F.r * F.r) := by
  refine Eq.trans ?_ (square_form F.rs F.p 2 (-2))
  exact sum_congr F.rs (fun i hi => sum_congr F.rs (F.b_square i hi))

variable [DecidableEq β]
abbrev C := gram F.rs (tr F.X) F.n

omit [DecidableEq α] in
theorem c_diag (j : β) (hj : j ∈ F.cs) : F.C j j = F.m - F.n :=
  gram_self _ _ _ j (signed_tr F.sign j hj)

theorem second_moment :
    F.m * (F.m * 2) + (-2) * (F.r * F.r) =
      energy F.cs F.C + F.n * (F.n * (F.m - F.n)) := by
  have e := rectangular F.rs F.cs F.hr F.hc F.X F.sign F.n
  rw [← F.row_energy]
  change energy F.rs F.B + F.m * (F.n * (F.n - F.n)) = _ at e
  rw [zsub_self, zmul_zero, zmul_zero, zadd_zero] at e
  exact e

omit [DecidableEq α] in
theorem floor_two (hm : F.m = F.n + 2) (j : β) (hj : j ∈ F.cs) (l : β) (hl : l ∈ F.cs) :
    2 + 2 * (F.v j * F.v l) ≤ F.C j l * F.C j l := by
  cases (inferInstance : Decidable (j = l)) with
  | isTrue h =>
    rw [h, F.c_diag l hl, hm, sign_sq (F.vs l hl), zadd_comm F.n, zsub_eq_add_neg,
      zadd_assoc, zadd_neg_self, zadd_zero]
    exact zle_refl 4
  | isFalse h =>
    rw [C, gram_off _ _ _ h]
    obtain ⟨q, hq⟩ := F.div4
    obtain ⟨k, hk⟩ := reduce_residue q 2 (hm.trans (congrArg (· + 2) hq))
      (residue F.rs _ _ (signed_tr F.sign j hj) (signed_tr F.sign l hl))
    exact column_floor (sign_mul (F.vs j hj) (F.vs l hl)) k hk

/-- The two parity imbalances add nonnegative squares to the obstruction. -/
theorem gap_two (hm : F.m = F.n + 2) :
    56 + 24 * (F.n - 8) + 2 * ((F.n - 8)*(F.n - 8)) +
      2 * (F.r*F.r + sum F.cs F.v * sum F.cs F.v) ≤ 0 := by
  have h : F.n * (F.n * 2) + 2 * (sum F.cs F.v * sum F.cs F.v) ≤ energy F.cs F.C := by
    rw [← square_form]
    exact sum_le F.cs (fun j hj => sum_le F.cs (F.floor_two hm j hj))
  have h1 := znonneg_diff_of_le h
  have h2 := F.second_moment
  rw [hm, zadd_comm F.n 2, zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero] at h2
  apply zle_of_nonneg_diff
  let t := sum F.cs F.v
  have he : energy F.cs F.C = (2 + F.n) * ((2 + F.n) * 2) + (-2) * (F.r*F.r) - F.n*(F.n*2) := by
    rw [h2, zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero]
  rw [he] at h1
  refine Eq.mp (congrArg (fun z : Int => 0 ≤ z) ?_) h1
  let a := PExpr.var 0
  let b := PExpr.var 1
  let c := PExpr.var 2
  let d := a - pconst 8
  let u := pconst 2 + a
  let env : Nat → Int | 0 => F.n | 1 => F.r | _ => t
  exact zring_eq (env := env)
    (e₁ := u * (u * pconst 2) + pconst (-2) * (b * b) - a * (a * pconst 2)
        - (a * (a * pconst 2) + pconst 2 * (c * c)))
    (e₂ := pconst 0 - (pconst 56 + pconst 24 * d + pconst 2 * (d * d)
        + pconst 2 * (b * b + c * c))) rfl

theorem exclude_two (hm : F.m = F.n + 2) : False := by
  have h := zpos_add_nonneg (zpos_of_nat_succ 55)
    (znonneg_mul (znonneg_ofNat 24) (znonneg_diff_of_le F.large))
  have h' := zpos_add_nonneg h (znonneg_mul (znonneg_ofNat 2) (zsq_nonneg (F.n-8)))
  exact znot_le_of_lt (zpos_add_nonneg h'
    (znonneg_mul (znonneg_ofNat 2) (zsum_sq_nonneg F.r (sum F.cs F.v)))) (F.gap_two hm)
end Frame

theorem upper {n m : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4*k)
    (h : Realizes n m) : m ≤ n+1 := by
  cases nat_lt_or_ge_af (n+1) m with
  | inr hl => exact hl
  | inl hl =>
    obtain ⟨α, β, rs, cs, X, da, db, hc, hr, sr, sc, s, p⟩ := h
    obtain ⟨q, hq⟩ := hd
    obtain ⟨ys, hy, sy, sub⟩ := shorter rs sr (n+2) (hr.symm ▸ hl)
    have nc : card cs = Int.ofNat n := congrArg Int.ofNat hc
    have large : 8 ≤ card cs := by
      rw [nc]
      obtain ⟨t, ht⟩ := nat_exists_eq_add_of_le hn
      rw [ht]
      exact zle_add_left (znonneg_ofNat t) 8
    let F : Frame α β := ⟨ys, cs, X, sy, sc, fun i hi => s i (sub i hi),
      fun i hi j hj => p i (sub i hi) j (sub j hj),
      ⟨Int.ofNat q, nc.trans (congrArg Int.ofNat hq)⟩, large⟩
    have e : F.m = F.n + 2 := (congrArg Int.ofNat hy).trans (congrArg (· + 2) nc.symm)
    exact False.elim (@Frame.exclude_two α β F da db e)

end BarbaFrame

end
