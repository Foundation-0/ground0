/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Bound

@[expose] public section

/- Positive semidefiniteness on the span of the switched constant vector
   and the switched parity vector gives the reverse imbalance inequality. -/
namespace BarbaFrame.Frame
open CoreInit
variable {α β : Type} (F : Frame α β) [DecidableEq α]

private theorem expand_entry (c r p q a b : Int) (hq : Sign q) (hb : Sign b) :
    b * (c*q - r) * ((a*b) * (1 - p*q)) =
      a * ((c+p*r)*q + (-(r+p*c))) := by
  rw [zmul_swap_pair b, zmul_comm a b, ← zmul_assoc b b, sign_sq hb, zone_mul]
  apply congrArg (a * ·)
  rw [zmul_sub, zmul_one, zsub_mul, zmul_swap_pair c q p q, sign_sq hq, zmul_one]
  let u := PExpr.var 0
  let v := PExpr.var 1
  let s := PExpr.var 2
  let t := PExpr.var 3
  let env : Nat → Int | 0 => c | 1 => r | 2 => p | _ => q
  exact zring_eq (env := env)
    (e₁ := u * t - v - (u * s - v * (s * t)))
    (e₂ := (u + s * v) * t - (v + s * u)) rfl

set_option maxHeartbeats 400000 in
private theorem collapse (n m r p a : Int) :
    a * (((n+m)+p*r)*r + m * (-(r+p*(n+m)))) + n * (a * ((n+m)*p - r)) =
      (a*p) * (n*n - m*m + r*r) := by
  rw [← zmul_assoc n a, zmul_comm n a, zmul_assoc a n, ← zmul_add, zmul_assoc a p]
  apply congrArg (a * ·)
  let u := PExpr.var 0
  let v := PExpr.var 1
  let s := PExpr.var 2
  let t := PExpr.var 3
  let c := u + v
  let env : Nat → Int | 0 => n | 1 => m | 2 => r | _ => p
  exact zring_eq (env := env)
    (e₁ := (c + t * s) * s + v * .neg (s + t * c)
      + u * (c * t - s))
    (e₂ := t * (u * u - v * v + s * s)) rfl

/-- Applying the full Gram operator to the chosen weights eliminates
    the switched constant component. -/
private theorem gram_weights (σ : α → Int) (ss : ∀ i, i ∈ F.rs → Sign (σ i))
    (hs : ∀ i, i ∈ F.rs → ∀ k, k ∈ F.rs → F.B i k = (σ i * σ k) * (1 - F.p i * F.p k))
    (i : α) (hi : i ∈ F.rs) :
    let w := fun k => σ k * ((F.n + F.m)*F.p k - F.r)
    dot F.cs (F.X i) (fun j => dot F.rs w (tr F.X j)) =
      σ i * F.p i * (F.n*F.n - F.m*F.m + F.r*F.r) := by
  intro w
  let c := F.n + F.m
  have he : dot F.rs w (F.B i) =
      σ i * ((c+F.p i*F.r)*F.r + F.m * (-(F.r+F.p i*c))) := by
    calc
      _ = sum F.rs (fun k =>
          σ i * ((c+F.p i*F.r)*F.p k + (-(F.r+F.p i*c)))) := by
        apply sum_congr
        intro k hk
        rw [hs i hi k hk]
        exact expand_entry c F.r _ _ _ _ (F.ps k hk) (ss k hk)
      _ = _ := by rw [mul_sum, sum_add, mul_sum, sum_const]; rfl
  rw [dot_sym, dot_linear, transfer F.rs F.hr F.cs F.X F.n i hi]
  change dot F.rs w (F.B i) + F.n * w i = _
  rw [he]
  exact collapse _ _ _ _ _

private theorem gram_factor (c r p a d : Int) (ha : Sign a) (hp : Sign p) :
    a * (c*p-r) * (a*p*d) = (c + (-r)*p)*d := by
  rw [← zmul_assoc, zmul_swap_pair a, sign_sq ha, zone_mul,
    zsub_mul, zmul_assoc, sign_sq hp, zmul_one, zneg_mul]
  rfl

private theorem gram_positive (hm : F.m = F.n + 1) :
    0 < F.m * (F.n + F.m) + (-F.r) * F.r := by
  have he : 0 ≤ energy F.rs F.B :=
    sum_nn F.rs _ (fun _ _ => sum_nn F.rs _ (fun _ _ => zsq_nonneg _))
  rw [F.row_energy, zmul_comm F.m 2, ← zmul_assoc, zmul_comm F.m 2,
    zmul_assoc, zneg_mul, ← zsub_eq_add_neg, ← zmul_sub] at he
  have hn : 0 < F.n := zlt_of_lt_of_le (zpos_of_nat_succ 7) F.large
  have hm' : 0 < F.m := hm.symm ▸ zpos_add_nonneg hn (znonneg_ofNat 1)
  rw [zmul_add, zneg_mul, zadd_assoc]
  exact zpos_add_nonneg (zpos_mul hm' hn) (znonneg_of_pos_mul_nonneg (zpos_of_nat_succ 1) he)

/-- Once the residual has switched parity form, the Gram matrix is
    positive semidefinite only when the parity imbalance is large enough. -/
theorem psd_imbalance (hm : F.m = F.n + 1)
    (σ : α → Int) (ss : ∀ i, i ∈ F.rs → Sign (σ i))
    (hs : ∀ i, i ∈ F.rs → ∀ k, k ∈ F.rs → F.B i k = (σ i * σ k) * (1 - F.p i * F.p k)) :
    2 * F.n + 1 ≤ F.r * F.r := by
  let c := F.n + F.m
  let d := F.n*F.n - F.m*F.m + F.r*F.r
  let w := fun i => σ i * (c*F.p i - F.r)
  let y := fun j => dot F.rs w (tr F.X j)
  have e : dot F.cs y y = (F.m * c + (-F.r) * F.r) * d := by
    calc
      _ = dot F.rs w (fun i => dot F.cs (F.X i) y) := dot_linear F.rs F.cs F.X w y
      _ = sum F.rs (fun i => (c + (-F.r)*F.p i)*d) := by
        apply sum_congr
        intro i hi
        change w i * dot F.cs (F.X i) y = _
        have h : dot F.cs (F.X i) y = σ i * F.p i * d := F.gram_weights σ ss hs i hi
        rw [h]
        exact gram_factor c F.r _ _ d (ss i hi) (F.ps i hi)
      _ = _ := by rw [sum_mul, sum_add, sum_const, mul_sum]; rfl
  have h : 0 ≤ dot F.cs y y := sum_nn F.cs _ (fun _ _ => zsq_nonneg _)
  rw [e] at h
  have hn := znonneg_of_pos_mul_nonneg (F.gram_positive hm) h
  apply zle_of_nonneg_diff
  have hd : d = F.r * F.r - (2 * F.n + 1) := by
    unfold d
    rw [hm]
    let u := PExpr.var 0
    let v := PExpr.var 1
    let a := u + pconst 1
    let env : Nat → Int | 0 => F.n | _ => F.r
    exact zring_eq (env := env)
      (e₁ := u * u - a * a + v * v)
      (e₂ := v * v - (pconst 2 * u + pconst 1)) rfl
  exact hd ▸ hn

end BarbaFrame.Frame

end
