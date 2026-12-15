/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Finite

@[expose] public section

/- The square obstruction for dimensions 8, 16, 32, ... .
   Only parity and cancellation are needed, even for unbounded exponents. -/
namespace BarbaFrame
open CoreInit

private theorem split_two (n : Nat) : ∃ u, n = 2*u ∨ n = 2*u + 1 := by
  induction n with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨u, h | h⟩ := ih
    · exact ⟨u, Or.inr (congrArg Nat.succ h)⟩
    · exact ⟨u+1, Or.inl (congrArg Nat.succ h)⟩

private theorem succ_nonzero (n : Nat) (h : n+1 = 0) : False :=
  Nat.lt_irrefl 0 (Eq.mp (congrArg (fun t : Nat => 0 < t) h) (Nat.succ_pos n))

private theorem separate (x y : Nat) : 2*x + 1 ≠ 2*y := by
  intro h
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => exact succ_nonzero 0 h
    | succ y => exact succ_nonzero (2*y) (Nat.succ.inj h.symm)
  | succ x ih =>
    cases y with
    | zero => exact succ_nonzero _ h
    | succ y => exact ih y (Nat.succ.inj (Nat.succ.inj h))

private theorem cancel_two {x y : Nat} (h : 2*x = 2*y) : x = y :=
  nat_mul_right_cancel_pos_af (Nat.succ_pos 1)
    ((nat_mul_comm x 2).trans (h.trans (nat_mul_comm 2 y)))

private theorem odd_product (x y : Nat) :
    (2*x + 1) * (2*y + 1) = 2 * (x * (2*y + 1) + y) + 1 := by
  rw [nat_add_mul_af, nat_one_mul, nat_mul_assoc_af, nat_mul_add 2 (x * _) y, nat_add_assoc]

/-- Cancel powers of two from the other factor. An odd divisor of a
    power of two must already divide one. -/
private theorem odd_divisor (x t k : Nat) (h : (2*x + 1) * t = 2^k) :
    2*x + 1 = 1 := by
  induction k generalizing t with
  | zero =>
    cases t with
    | zero => exact False.elim (succ_nonzero 0 h.symm)
    | succ t =>
      rw [nat_mul_succ, ← nat_add_assoc] at h
      cases x with
      | zero => rfl
      | succ _ => exact False.elim (succ_nonzero _ (Nat.succ.inj h))
  | succ k ih =>
    rw [nat_pow_succ_af, nat_mul_comm (2^k) 2] at h
    obtain ⟨u, e | e⟩ := split_two t
    · rw [e, nat_mul_comm 2 u, ← nat_mul_assoc_af, nat_mul_comm (_ * u) 2] at h
      exact ih u (cancel_two h)
    · rw [e, odd_product] at h
      exact False.elim (separate _ _ h)

private theorem dyadic_large (k : Nat) : ∃ u, 2^(k+2) = u+4 := by
  have e : ∃ v, 2^k = v+1 := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨v, hv⟩ := ih
      exact ⟨2*v+1, (nat_mul_comm (2^k) 2).trans (congrArg (2 * ·) hv)⟩
  obtain ⟨v, hv⟩ := e
  refine ⟨4*v, ?_⟩
  rw [nat_pow_succ_af 2 (k+1), nat_pow_succ_af, nat_mul_assoc_af,
    nat_mul_comm (2^k), hv]
  rfl

private theorem consecutive_obstruction (q k : Nat) :
    q * (q+1) ≠ 2^(k+2) := by
  intro h
  obtain ⟨t, ht⟩ := dyadic_large k
  obtain ⟨u, e | e⟩ := split_two q
  · have he : q + 1 = 1 := by
      rw [nat_mul_comm, e] at h
      rw [e]
      exact odd_divisor _ _ _ h
    have hz : q = 0 := Nat.succ.inj he
    rw [hz, ht] at h
    exact succ_nonzero (t+3) h.symm
  · have he : q = 1 := by
      rw [e] at h ⊢
      exact odd_divisor _ _ _ h
    rw [he, ht] at h
    exact succ_nonzero (t+1) (Nat.succ.inj (Nat.succ.inj h.symm))

private theorem dyadic_nat (k n : Nat) : n*n ≠ 2 * 2^(k+3) + 1 := by
  intro h
  obtain ⟨q, e | e⟩ := split_two n
  · rw [e, nat_mul_assoc_af] at h
    exact separate _ _ h.symm
  · rw [e, odd_product] at h
    have he := cancel_two (Nat.succ.inj h)
    change q * (2 * (q+1)) = 2^(k+3) at he
    rw [nat_mul_comm q, nat_mul_assoc_af, nat_mul_comm (q+1) q,
      nat_pow_succ_af 2 (k+2), nat_mul_comm (2^(k+2)) 2] at he
    exact consecutive_obstruction _ _ (cancel_two he)

/-- A frame of length a power of two at least eight cannot meet the
    necessary square condition for one extra row. -/
theorem dyadic_nonsquare (k : Nat) (r : Int) :
    r*r ≠ 2 * Int.ofNat (2^(k+3)) + 1 := by
  intro h
  cases r with
  | ofNat n => exact dyadic_nat k n (congrArg Int.natAbs h)
  | negSucc n => exact dyadic_nat k (n+1) (congrArg Int.natAbs h)

end BarbaFrame

end
