/-
SPDX-License-Identifier: Apache-2.0
Exact Vehicle & Propulsion Mathematical Operators (V1-V6)
and Constructive Obstructions.
Pure-Init Lean 4.36.0 library staged for Foundation-0/ground0.
Zero Mathlib, zero sorry, zero axiom, literal [] axioms on every public theorem,
verified by `leanchecker --fresh` (RC=0) and live `#print axioms`.
-/

namespace VehicleOperators

/-! ## Section 0: Axiom-Free Pure-Init Arithmetic, Order & Reflective `ZExpr` Core -/

def D (p n : Nat) : Int := Int.subNatNat p n

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_add_sub_cancel_af (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_add_right_cancel_af {k a b : Nat} (h : a + k = b + k) : a = b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_add_left_cancel_af h

theorem nat_le_of_add_le_add_left_af {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_of_add_le_add_right_af {k a b : Nat} (h : a + k ≤ b + k) : a ≤ b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_le_of_add_le_add_left_af h

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.succ_le_succ (Nat.zero_le b))
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_le_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_not_le_of_lt_af {a b : Nat} (h1 : a < b) (h2 : b ≤ a) : False := by
  induction a generalizing b with
  | zero => exact Nat.not_lt_zero 0 (Nat.le_trans h1 h2)
  | succ a ih =>
      cases b with
      | zero => exact Nat.not_lt_zero (a + 1) h1
      | succ b => exact ih (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2)

theorem nat_le_antisymm_af {a b : Nat} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b => exact False.elim (Nat.not_lt_zero b h2)
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h1)
      | succ b => exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h1) (Nat.le_of_succ_le_succ h2))

theorem nat_sub_eq_zero_of_le_af {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero =>
      induction b with
      | zero => rfl
      | succ b ihb => exact congrArg Nat.pred (ihb (Nat.zero_le b))
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_sub_succ_eq_of_lt_af {a b : Nat} (h : a < b) : b - a = (b - (a + 1)) + 1 := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero 0 h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub]
          rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero (a + 1) h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]
          exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_add_right_af (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih =>
      rw [Nat.add_succ]
      exact Nat.le_trans ih (Nat.le_succ (a + b))

theorem nat_le_add_left_af (a b : Nat) : a ≤ b + a := by
  rw [Nat.add_comm b a]
  exact nat_le_add_right_af a b

theorem d_of_ge {p n : Nat} (h : n ≤ p) : D p n = Int.ofNat (p - n) := by
  unfold D Int.subNatNat
  rw [nat_sub_eq_zero_of_le_af h]

theorem d_of_lt {p n : Nat} (h : p < n) : D p n = Int.negSucc (n - (p + 1)) := by
  unfold D Int.subNatNat
  rw [nat_sub_succ_eq_of_lt_af h]

theorem d_zero_right (p : Nat) : D p 0 = Int.ofNat p := by
  rw [d_of_ge (Nat.zero_le p)]
  rfl

theorem d_eq_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 = p2 + n1) : D p1 n1 = D p2 n2 := by
  cases nat_lt_or_ge_af p1 n1 with
  | inl h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_lt h1, d_of_lt h2]
          have h1s : (p1 + 1) + (n1 - (p1 + 1)) = n1 := nat_add_sub_of_le_af h1
          have h2s : (p2 + 1) + (n2 - (p2 + 1)) = n2 := nat_add_sub_of_le_af h2
          have h3 : (p1 + p2 + 1) + (n2 - (p2 + 1)) = (p1 + p2 + 1) + (n1 - (p1 + 1)) := by
            calc
              (p1 + p2 + 1) + (n2 - (p2 + 1))
                = p1 + ((p2 + 1) + (n2 - (p2 + 1))) := by
                    rw [Nat.add_assoc p1 p2 1, Nat.add_assoc p1 (p2 + 1)]
              _ = p1 + n2 := by rw [h2s]
              _ = p2 + n1 := h
              _ = p2 + ((p1 + 1) + (n1 - (p1 + 1))) := by rw [h1s]
              _ = (p1 + p2 + 1) + (n1 - (p1 + 1)) := by
                    rw [← Nat.add_assoc p2 (p1 + 1), ← Nat.add_assoc p2 p1 1, Nat.add_comm p2 p1]
          exact congrArg Int.negSucc (nat_add_left_cancel_af h3).symm
      | inr h2 =>
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          have hle0 : (p1 + 1) + n2 ≤ n1 + n2 := Nat.add_le_add h1 (Nat.le_refl n2)
          have hle : p1 + n2 < n1 + n2 := by
            change (p1 + n2) + 1 ≤ n1 + n2
            rw [Nat.add_assoc p1 n2 1, Nat.add_comm n2 1, ← Nat.add_assoc p1 1 n2]
            exact hle0
          have hge : n1 + n2 ≤ p2 + n1 := by
            rw [← h2s, Nat.add_comm n1 n2, Nat.add_assoc n2 (p2 - n2) n1, Nat.add_comm (p2 - n2) n1, ← Nat.add_assoc n2 n1 (p2 - n2)]
            exact nat_le_add_right_af (n2 + n1) (p2 - n2)
          rw [← h] at hge
          exact False.elim (nat_not_le_of_lt_af hle hge)
  | inr h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have hle0 : (p2 + 1) + n1 ≤ n2 + n1 := Nat.add_le_add h2 (Nat.le_refl n1)
          have hle : p2 + n1 < n2 + n1 := by
            change (p2 + n1) + 1 ≤ n2 + n1
            rw [Nat.add_assoc p2 n1 1, Nat.add_comm n1 1, ← Nat.add_assoc p2 1 n1]
            exact hle0
          have hge : n2 + n1 ≤ p1 + n2 := by
            rw [← h1s, Nat.add_comm n2 n1, Nat.add_assoc n1 (p1 - n1) n2, Nat.add_comm (p1 - n1) n2, ← Nat.add_assoc n1 n2 (p1 - n1)]
            exact nat_le_add_right_af (n1 + n2) (p1 - n1)
          rw [h] at hge
          exact False.elim (nat_not_le_of_lt_af hle hge)
      | inr h2 =>
          rw [d_of_ge h1, d_of_ge h2]
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          have h3 : (n1 + n2) + (p1 - n1) = (n1 + n2) + (p2 - n2) := by
            calc
              (n1 + n2) + (p1 - n1)
                = n2 + (n1 + (p1 - n1)) := by rw [Nat.add_comm n1 n2, Nat.add_assoc n2 n1]
              _ = n2 + p1 := by rw [h1s]
              _ = p1 + n2 := Nat.add_comm n2 p1
              _ = p2 + n1 := h
              _ = n1 + p2 := Nat.add_comm p2 n1
              _ = n1 + (n2 + (p2 - n2)) := by rw [h2s]
              _ = (n1 + n2) + (p2 - n2) := (Nat.add_assoc n1 n2 (p2 - n2)).symm
          exact congrArg Int.ofNat (nat_add_left_cancel_af h3)

theorem d_cross_of_eq {p1 n1 p2 n2 : Nat} (h : D p1 n1 = D p2 n2) : p1 + n2 = p2 + n1 := by
  cases nat_lt_or_ge_af p1 n1 with
  | inl h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_lt h1, d_of_lt h2] at h
          have heq : n1 - (p1 + 1) = n2 - (p2 + 1) := Int.negSucc.inj h
          have h1s : (p1 + 1) + (n1 - (p1 + 1)) = n1 := nat_add_sub_of_le_af h1
          have h2s : (p2 + 1) + (n2 - (p2 + 1)) = n2 := nat_add_sub_of_le_af h2
          have h3 : (p1 + 1) + n2 = (p2 + 1) + n1 := by
            calc
              (p1 + 1) + n2
                = (p1 + 1) + ((p2 + 1) + (n2 - (p2 + 1))) := by rw [h2s]
              _ = (p1 + 1) + ((p2 + 1) + (n1 - (p1 + 1))) := by rw [heq]
              _ = (p2 + 1) + ((p1 + 1) + (n1 - (p1 + 1))) := nat_add_mid_swap (p1 + 1) (p2 + 1) (n1 - (p1 + 1))
              _ = (p2 + 1) + n1 := by rw [h1s]
          rw [Nat.add_assoc p1 1 n2, Nat.add_comm 1 n2, ← Nat.add_assoc p1 n2 1] at h3
          rw [Nat.add_assoc p2 1 n1, Nat.add_comm 1 n1, ← Nat.add_assoc p2 n1 1] at h3
          exact Nat.succ.inj h3
      | inr h2 =>
          rw [d_of_lt h1, d_of_ge h2] at h
          cases h
  | inr h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_ge h1, d_of_lt h2] at h
          cases h
      | inr h2 =>
          rw [d_of_ge h1, d_of_ge h2] at h
          have heq : p1 - n1 = p2 - n2 := Int.ofNat.inj h
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          calc
            p1 + n2 = (n1 + (p1 - n1)) + n2 := by rw [h1s]
            _ = (n1 + (p2 - n2)) + n2 := by rw [heq]
            _ = (n2 + (p2 - n2)) + n1 := by
                  rw [Nat.add_assoc n1 (p2 - n2) n2, Nat.add_comm (p2 - n2) n2]
                  rw [← Nat.add_assoc n1 n2 (p2 - n2), Nat.add_comm n1 n2]
                  rw [Nat.add_assoc n2 n1 (p2 - n2), Nat.add_comm n1 (p2 - n2), ← Nat.add_assoc n2 (p2 - n2) n1]
            _ = p2 + n1 := by rw [h2s]

def posPart : Int → Nat
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def negPart : Int → Nat
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

theorem int_eq_d (x : Int) : x = D (posPart x) (negPart x) := by
  cases x with
  | ofNat n => exact (d_zero_right n).symm
  | negSucc n => rfl

theorem d_add_d (p1 n1 p2 n2 : Nat) : D p1 n1 + D p2 n2 = D (p1 + p2) (n1 + n2) := by
  cases nat_lt_or_ge_af p1 n1 with
  | inl h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_lt h1, d_of_lt h2]
          have h1s : (p1 + 1) + (n1 - (p1 + 1)) = n1 := nat_add_sub_of_le_af h1
          have h2s : (p2 + 1) + (n2 - (p2 + 1)) = n2 := nat_add_sub_of_le_af h2
          have hsum0 : (p1 + 1) + (p2 + 1) ≤ n1 + n2 := Nat.add_le_add h1 h2
          have hsum : p1 + p2 < n1 + n2 := by
            change (p1 + p2) + 1 ≤ n1 + n2
            have hstep : (p1 + p2) + 1 ≤ (p1 + 1) + (p2 + 1) := by
              have heq : (p1 + 1) + (p2 + 1) = ((p1 + p2) + 1) + 1 := by
                rw [nat_add_four_swap p1 1 p2 1, Nat.add_assoc (p1 + p2) 1 1]
              rw [heq]
              exact Nat.le_succ ((p1 + p2) + 1)
            exact Nat.le_trans hstep hsum0
          rw [d_of_lt hsum]
          change Int.negSucc ((n1 - (p1 + 1)) + (n2 - (p2 + 1)) + 1) =
            Int.negSucc ((n1 + n2) - (p1 + p2 + 1))
          have hcancel : (p1 + p2 + 1) + ((n1 - (p1 + 1)) + (n2 - (p2 + 1)) + 1) =
              (p1 + p2 + 1) + ((n1 + n2) - (p1 + p2 + 1)) := by
            rw [nat_add_sub_of_le_af hsum]
            let a := n1 - (p1 + 1)
            let b := n2 - (p2 + 1)
            calc
              (p1 + p2 + 1) + ((a + b) + 1)
                = ((p1 + p2 + 1) + 1) + (a + b) := by
                    rw [Nat.add_comm (a + b) 1, ← Nat.add_assoc (p1 + p2 + 1) 1 (a + b)]
              _ = ((p1 + 1) + (p2 + 1)) + (a + b) := by
                    have hhdr : (p1 + 1) + (p2 + 1) = (p1 + p2 + 1) + 1 := by
                      rw [nat_add_four_swap p1 1 p2 1, Nat.add_assoc (p1 + p2) 1 1]
                    rw [hhdr]
              _ = ((p1 + 1) + a) + ((p2 + 1) + b) := nat_add_four_swap (p1 + 1) (p2 + 1) a b
              _ = n1 + n2 := by rw [h1s, h2s]
          exact congrArg Int.negSucc (nat_add_left_cancel_af hcancel)
      | inr h2 =>
          rw [d_of_lt h1, d_of_ge h2]
          change D (p2 - n2) (n1 - (p1 + 1) + 1) = D (p1 + p2) (n1 + n2)
          apply d_eq_of_cross
          have h1s : (p1 + 1) + (n1 - (p1 + 1)) = n1 := nat_add_sub_of_le_af h1
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          calc
            (p2 - n2) + (n1 + n2) = (n2 + (p2 - n2)) + n1 := by
              rw [Nat.add_comm n1 n2, ← Nat.add_assoc (p2 - n2) n2 n1, Nat.add_comm (p2 - n2) n2]
            _ = p2 + n1 := by rw [h2s]
            _ = p2 + ((p1 + 1) + (n1 - (p1 + 1))) := by rw [h1s]
            _ = (p1 + p2) + (n1 - (p1 + 1) + 1) := by
              rw [← Nat.add_assoc p2 (p1 + 1), ← Nat.add_assoc p2 p1 1, Nat.add_comm p2 p1]
              rw [Nat.add_assoc (p1 + p2) 1, Nat.add_comm 1 (n1 - (p1 + 1))]
  | inr h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_ge h1, d_of_lt h2]
          change D (p1 - n1) (n2 - (p2 + 1) + 1) = D (p1 + p2) (n1 + n2)
          apply d_eq_of_cross
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have h2s : (p2 + 1) + (n2 - (p2 + 1)) = n2 := nat_add_sub_of_le_af h2
          calc
            (p1 - n1) + (n1 + n2) = (n1 + (p1 - n1)) + n2 := by
              rw [← Nat.add_assoc (p1 - n1) n1 n2, Nat.add_comm (p1 - n1) n1]
            _ = p1 + n2 := by rw [h1s]
            _ = p1 + ((p2 + 1) + (n2 - (p2 + 1))) := by rw [h2s]
            _ = (p1 + p2) + (n2 - (p2 + 1) + 1) := by
              rw [← Nat.add_assoc p1 (p2 + 1), ← Nat.add_assoc p1 p2 1]
              rw [Nat.add_assoc (p1 + p2) 1, Nat.add_comm 1 (n2 - (p2 + 1))]
      | inr h2 =>
          rw [d_of_ge h1, d_of_ge h2]
          change Int.ofNat ((p1 - n1) + (p2 - n2)) = D (p1 + p2) (n1 + n2)
          rw [← d_zero_right]
          apply d_eq_of_cross
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          rw [Nat.add_zero]
          calc
            (p1 - n1) + (p2 - n2) + (n1 + n2)
              = (n1 + (p1 - n1)) + (n2 + (p2 - n2)) := by
                  rw [nat_add_four_swap (p1 - n1) (p2 - n2) n1 n2, Nat.add_comm (p1 - n1) n1, Nat.add_comm (p2 - n2) n2]
            _ = p1 + p2 := by rw [h1s, h2s]

theorem d_neg (p n : Nat) : -(D p n) = D n p := by
  cases nat_lt_or_ge_af p n with
  | inl h =>
      rw [d_of_lt h]
      have hge : p ≤ n := Nat.le_trans (nat_le_add_right_af p 1) h
      rw [d_of_ge hge]
      change Int.ofNat (n - (p + 1) + 1) = Int.ofNat (n - p)
      exact congrArg Int.ofNat (nat_sub_succ_eq_of_lt_af h).symm
  | inr h =>
      rw [d_of_ge h]
      cases hsub : (p - n) with
      | zero =>
          have heq : n = p := by
            have hs := nat_add_sub_of_le_af h
            rw [hsub, Nat.add_zero] at hs
            exact hs
          rw [heq]
          have hge2 : p ≤ p := Nat.le_refl p
          rw [d_of_ge hge2, nat_sub_eq_zero_of_le_af hge2]
          rfl
      | succ k =>
          have hlt : n < p := by
            have hs := nat_add_sub_of_le_af h
            rw [hsub, Nat.add_succ] at hs
            rw [← hs]
            exact Nat.succ_le_succ (nat_le_add_right_af n k)
          rw [d_of_lt hlt]
          have hk : p - (n + 1) = k := by
            have hs := nat_sub_succ_eq_of_lt_af hlt
            rw [hsub] at hs
            exact (Nat.succ.inj hs).symm
          rw [hk]
          rfl

theorem d_sub_d (p1 n1 p2 n2 : Nat) : D p1 n1 - D p2 n2 = D (p1 + n2) (n1 + p2) := by
  rw [Int.sub_eq_add_neg, d_neg, d_add_d]

theorem nat_mul_cross_both_pos (p1 a p2 b : Nat) :
    a * b + (p1 * (p2 + b) + (p1 + a) * p2) = p1 * p2 + (p1 + a) * (p2 + b) := by
  rw [Nat.mul_add p1 p2 b, nat_add_mul_af p1 a p2, nat_add_mul_af p1 a (p2 + b)]
  rw [Nat.mul_add p1 p2 b, Nat.mul_add a p2 b]
  calc
    a * b + (p1 * p2 + p1 * b + (p1 * p2 + a * p2))
      = (p1 * p2 + p1 * p2) + (p1 * b + a * p2 + a * b) := by
          rw [Nat.add_comm (a * b)]
          rw [nat_add_four_swap (p1 * p2) (p1 * b) (p1 * p2) (a * p2)]
          rw [Nat.add_assoc (p1 * p2 + p1 * p2) (p1 * b + a * p2) (a * b)]
    _ = p1 * p2 + (p1 * p2 + p1 * b + (a * p2 + a * b)) := by
          rw [Nat.add_assoc (p1 * p2) (p1 * p2) (p1 * b + a * p2 + a * b)]
          rw [← Nat.add_assoc (p1 * p2) (p1 * b + a * p2) (a * b)]
          rw [← Nat.add_assoc (p1 * p2) (p1 * b) (a * p2)]
          rw [Nat.add_assoc (p1 * p2 + p1 * b) (a * p2) (a * b)]

theorem nat_mul_cross_mixed (p1 a n2 b : Nat) :
    p1 * (n2 + b) + (p1 + a) * n2 + a * b = p1 * n2 + (p1 + a) * (n2 + b) := by
  rw [Nat.mul_add p1 n2 b, nat_add_mul_af p1 a n2, nat_add_mul_af p1 a (n2 + b)]
  rw [Nat.mul_add p1 n2 b, Nat.mul_add a n2 b]
  calc
    p1 * n2 + p1 * b + (p1 * n2 + a * n2) + a * b
      = p1 * n2 + (p1 * n2 + p1 * b) + a * n2 + a * b := by
          rw [← Nat.add_assoc (p1 * n2 + p1 * b) (p1 * n2) (a * n2)]
          rw [Nat.add_comm (p1 * n2 + p1 * b) (p1 * n2)]
    _ = p1 * n2 + ((p1 * n2 + p1 * b) + (a * n2 + a * b)) := by
          rw [Nat.add_assoc (p1 * n2 + (p1 * n2 + p1 * b)) (a * n2) (a * b)]
          rw [Nat.add_assoc (p1 * n2) (p1 * n2 + p1 * b) (a * n2 + a * b)]

theorem d_mul_d (p1 n1 p2 n2 : Nat) :
    D p1 n1 * D p2 n2 = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases nat_lt_or_ge_af p1 n1 with
  | inl h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_lt h1, d_of_lt h2]
          have h1s : (p1 + 1) + (n1 - (p1 + 1)) = n1 := nat_add_sub_of_le_af h1
          have h2s : (p2 + 1) + (n2 - (p2 + 1)) = n2 := nat_add_sub_of_le_af h2
          change Int.ofNat ((n1 - (p1 + 1) + 1) * (n2 - (p2 + 1) + 1)) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [← d_zero_right]
          apply d_eq_of_cross
          rw [Nat.add_zero]
          have h1' : n1 = p1 + (n1 - (p1 + 1) + 1) := by
            calc
              n1 = (p1 + 1) + (n1 - (p1 + 1)) := h1s.symm
              _ = p1 + (n1 - (p1 + 1) + 1) := by rw [Nat.add_assoc p1 1, Nat.add_comm 1]
          have h2' : n2 = p2 + (n2 - (p2 + 1) + 1) := by
            calc
              n2 = (p2 + 1) + (n2 - (p2 + 1)) := h2s.symm
              _ = p2 + (n2 - (p2 + 1) + 1) := by rw [Nat.add_assoc p2 1, Nat.add_comm 1]
          generalize ha : (n1 - (p1 + 1) + 1) = a
          generalize hb : (n2 - (p2 + 1) + 1) = b
          rw [ha] at h1'
          rw [hb] at h2'
          rw [h1', h2']
          exact nat_mul_cross_both_pos p1 a p2 b
      | inr h2 =>
          rw [d_of_lt h1, d_of_ge h2]
          change -(Int.ofNat ((n1 - (p1 + 1) + 1) * (p2 - n2))) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [← d_zero_right, d_neg]
          apply d_eq_of_cross
          rw [Nat.zero_add]
          have h1s : (p1 + 1) + (n1 - (p1 + 1)) = n1 := nat_add_sub_of_le_af h1
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          have h1' : n1 = p1 + (n1 - (p1 + 1) + 1) := by
            calc
              n1 = (p1 + 1) + (n1 - (p1 + 1)) := h1s.symm
              _ = p1 + (n1 - (p1 + 1) + 1) := by rw [Nat.add_assoc p1 1, Nat.add_comm 1]
          have h2' : p2 = n2 + (p2 - n2) := h2s.symm
          generalize ha : (n1 - (p1 + 1) + 1) = a
          generalize hb : (p2 - n2) = b
          rw [ha] at h1'
          rw [hb] at h2'
          rw [h1', h2']
          have hm := (nat_mul_cross_mixed p1 a n2 b).symm
          rw [Nat.add_comm (p1 * n2) ((p1 + a) * (n2 + b))] at hm
          rw [Nat.add_comm (p1 * (n2 + b)) ((p1 + a) * n2)]
          rw [Nat.add_comm (p1 * (n2 + b) + (p1 + a) * n2) (a * b)] at hm
          rw [Nat.add_comm (p1 * (n2 + b)) ((p1 + a) * n2)] at hm
          rw [Nat.add_comm ((p1 + a) * (n2 + b)) (p1 * n2)] at hm
          rw [Nat.add_comm (a * b) ((p1 + a) * n2 + p1 * (n2 + b))] at hm
          exact hm
  | inr h1 =>
      cases nat_lt_or_ge_af p2 n2 with
      | inl h2 =>
          rw [d_of_ge h1, d_of_lt h2]
          change -(Int.ofNat ((p1 - n1) * (n2 - (p2 + 1) + 1))) =
            D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [← d_zero_right, d_neg]
          apply d_eq_of_cross
          rw [Nat.zero_add]
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have h2s : (p2 + 1) + (n2 - (p2 + 1)) = n2 := nat_add_sub_of_le_af h2
          have h1' : p1 = n1 + (p1 - n1) := h1s.symm
          have h2' : n2 = p2 + (n2 - (p2 + 1) + 1) := by
            calc
              n2 = (p2 + 1) + (n2 - (p2 + 1)) := h2s.symm
              _ = p2 + (n2 - (p2 + 1) + 1) := by rw [Nat.add_assoc p2 1, Nat.add_comm 1]
          generalize ha : (p1 - n1) = a
          generalize hb : (n2 - (p2 + 1) + 1) = b
          rw [ha] at h1'
          rw [hb] at h2'
          rw [h1', h2']
          have hm := (nat_mul_cross_mixed n1 a p2 b).symm
          rw [Nat.mul_comm n1 p2, Nat.mul_comm (n1 + a) p2, Nat.mul_comm n1 (p2 + b)] at hm
          rw [Nat.mul_comm n1 p2, Nat.mul_comm (n1 + a) p2, Nat.mul_comm n1 (p2 + b)]
          rw [Nat.add_comm ((n1 + a) * (p2 + b)) (p2 * n1), Nat.add_comm (p2 * (n1 + a)) ((p2 + b) * n1)]
          exact hm
      | inr h2 =>
          rw [d_of_ge h1, d_of_ge h2]
          change Int.ofNat ((p1 - n1) * (p2 - n2)) = D (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2)
          rw [← d_zero_right]
          apply d_eq_of_cross
          rw [Nat.add_zero]
          have h1s : n1 + (p1 - n1) = p1 := nat_add_sub_of_le_af h1
          have h2s : n2 + (p2 - n2) = p2 := nat_add_sub_of_le_af h2
          have h1' : p1 = n1 + (p1 - n1) := h1s.symm
          have h2' : p2 = n2 + (p2 - n2) := h2s.symm
          generalize ha : (p1 - n1) = a
          generalize hb : (p2 - n2) = b
          rw [ha] at h1'
          rw [hb] at h2'
          rw [h1', h2']
          have hm := nat_mul_cross_both_pos n1 a n2 b
          rw [Nat.add_comm (n1 * n2) ((n1 + a) * (n2 + b))] at hm
          rw [Nat.add_comm (n1 * (n2 + b)) ((n1 + a) * n2)] at hm
          exact hm

theorem int_add_comm_af (a b : Int) : a + b = b + a := by
  rw [int_eq_d a, int_eq_d b, d_add_d, d_add_d, Nat.add_comm (posPart a), Nat.add_comm (negPart a)]

theorem int_add_assoc_af (a b c : Int) : (a + b) + c = a + (b + c) := by
  rw [int_eq_d a, int_eq_d b, int_eq_d c, d_add_d, d_add_d, d_add_d, d_add_d]
  rw [Nat.add_assoc, Nat.add_assoc]

theorem int_zero_add_af (a : Int) : 0 + a = a := by
  rw [int_eq_d a]
  have h0 : (0 : Int) = D 0 0 := (d_zero_right 0).symm
  rw [h0, d_add_d, Nat.zero_add, Nat.zero_add]

theorem int_add_zero_af (a : Int) : a + 0 = a := by
  rw [int_add_comm_af, int_zero_add_af]

theorem int_add_neg_self_af (a : Int) : a + (-a) = 0 := by
  rw [int_eq_d a, d_neg, d_add_d]
  have h0 : (0 : Int) = D 0 0 := (d_zero_right 0).symm
  rw [h0]
  apply d_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem int_mul_comm_af (a b : Int) : a * b = b * a := by
  rw [int_eq_d a, int_eq_d b, d_mul_d, d_mul_d]
  rw [Nat.mul_comm (posPart a) (posPart b), Nat.mul_comm (negPart a) (negPart b)]
  rw [Nat.mul_comm (posPart a) (negPart b), Nat.mul_comm (negPart a) (posPart b)]
  rw [Nat.add_comm (negPart b * posPart a) (posPart b * negPart a)]

theorem int_mul_assoc_af (a b c : Int) : (a * b) * c = a * (b * c) := by
  rw [int_eq_d a, int_eq_d b, int_eq_d c, d_mul_d, d_mul_d, d_mul_d, d_mul_d]
  apply d_eq_of_cross
  let p1 := posPart a; let n1 := negPart a
  let p2 := posPart b; let n2 := negPart b
  let p3 := posPart c; let n3 := negPart c
  have hL1 : (p1 * p2 + n1 * n2) * p3 + (p1 * n2 + n1 * p2) * n3 =
      (p1 * (p2 * p3) + p1 * (n2 * n3)) + (n1 * (p2 * n3) + n1 * (n2 * p3)) := by
    rw [nat_add_mul_af, nat_add_mul_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
    rw [nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3))]
    rw [Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3))]
  have hL2 : (p1 * p2 + n1 * n2) * n3 + (p1 * n2 + n1 * p2) * p3 =
      (p1 * (p2 * n3) + p1 * (n2 * p3)) + (n1 * (p2 * p3) + n1 * (n2 * n3)) := by
    rw [nat_add_mul_af, nat_add_mul_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
    rw [nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3))]
    rw [Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]
  have hR1 : p1 * (p2 * p3 + n2 * n3) + n1 * (p2 * n3 + n2 * p3) =
      (p1 * (p2 * p3) + p1 * (n2 * n3)) + (n1 * (p2 * n3) + n1 * (n2 * p3)) := by
    rw [Nat.mul_add, Nat.mul_add]
  have hR2 : p1 * (p2 * n3 + n2 * p3) + n1 * (p2 * p3 + n2 * n3) =
      (p1 * (p2 * n3) + p1 * (n2 * p3)) + (n1 * (p2 * p3) + n1 * (n2 * n3)) := by
    rw [Nat.mul_add, Nat.mul_add]
  rw [hL1, hL2, hR1, hR2]

theorem int_mul_add_af (a b c : Int) : a * (b + c) = a * b + a * c := by
  rw [int_eq_d a, int_eq_d b, int_eq_d c, d_add_d, d_mul_d, d_mul_d, d_mul_d, d_add_d]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add_four_swap (posPart a * posPart b) (posPart a * posPart c) (negPart a * negPart b) (negPart a * negPart c)]
  rw [nat_add_four_swap (posPart a * negPart b) (posPart a * negPart c) (negPart a * posPart b) (negPart a * posPart c)]

theorem int_add_mul_af (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [int_mul_comm_af (a + b) c, int_mul_add_af, int_mul_comm_af c a, int_mul_comm_af c b]

theorem int_zero_mul_af (a : Int) : 0 * a = 0 := by
  rw [int_eq_d a]
  have h0 : (0 : Int) = D 0 0 := (d_zero_right 0).symm
  rw [h0, d_mul_d, Nat.zero_mul, Nat.zero_mul]

theorem int_mul_zero_af (a : Int) : a * 0 = 0 := by
  rw [int_mul_comm_af, int_zero_mul_af]

theorem int_one_mul_af (a : Int) : 1 * a = a := by
  rw [int_eq_d a]
  have h1 : (1 : Int) = D 1 0 := (d_zero_right 1).symm
  rw [h1, d_mul_d, Nat.one_mul, Nat.one_mul, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]

theorem int_mul_one_af (a : Int) : a * 1 = a := by
  rw [int_mul_comm_af, int_one_mul_af]

theorem int_neg_eq_neg_one_mul_af (a : Int) : -a = (-1) * a := by
  rw [int_eq_d a, d_neg]
  have hn1 : (-1 : Int) = D 0 1 := rfl
  rw [hn1, d_mul_d, Nat.zero_mul, Nat.zero_mul, Nat.one_mul, Nat.one_mul, Nat.zero_add, Nat.zero_add]

theorem int_sub_eq_add_neg_one_mul_af (a b : Int) : a - b = a + (-1) * b := by
  rw [Int.sub_eq_add_neg, int_neg_eq_neg_one_mul_af]

/-! ### Axiom-Free `Int` Order Primitives -/

theorem d_nonneg_of_le {p n : Nat} (h : n ≤ p) : Int.NonNeg (D p n) := by
  rw [d_of_ge h]
  exact Int.NonNeg.mk (p - n)

theorem d_le_of_nonneg {p n : Nat} (h : Int.NonNeg (D p n)) : n ≤ p := by
  cases nat_lt_or_ge_af p n with
  | inl hlt =>
      rw [d_of_lt hlt] at h
      cases h
  | inr hge => exact hge

theorem d_le_iff {p1 n1 p2 n2 : Nat} : D p1 n1 ≤ D p2 n2 ↔ p1 + n2 ≤ p2 + n1 := by
  constructor
  · intro h
    change Int.NonNeg (D p2 n2 - D p1 n1) at h
    rw [d_sub_d] at h
    have hle := d_le_of_nonneg h
    rw [Nat.add_comm n2 p1, Nat.add_comm p2 n1] at hle
    rw [Nat.add_comm n1 p2] at hle
    exact hle
  · intro h
    change Int.NonNeg (D p2 n2 - D p1 n1)
    rw [d_sub_d]
    apply d_nonneg_of_le
    rw [Nat.add_comm n2 p1]
    exact h

theorem int_le_refl_af (a : Int) : a ≤ a := by
  rw [int_eq_d a]
  exact d_le_iff.mpr (Nat.le_refl _)

theorem int_le_trans_af {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [int_eq_d a, int_eq_d b] at h1
  rw [int_eq_d b, int_eq_d c] at h2
  rw [int_eq_d a, int_eq_d c]
  have k1 := d_le_iff.mp h1
  have k2 := d_le_iff.mp h2
  have k3 := Nat.add_le_add k1 k2
  rw [nat_add_four_swap (posPart a) (negPart b) (posPart b) (negPart c)] at k3
  rw [nat_add_four_swap (posPart b) (negPart a) (posPart c) (negPart b)] at k3
  rw [Nat.add_comm (posPart a) (posPart b), Nat.add_assoc (posPart b) (posPart a)] at k3
  rw [Nat.add_comm (negPart b) (negPart c), ← Nat.add_assoc (posPart a) (negPart c) (negPart b)] at k3
  rw [Nat.add_comm (posPart a + negPart c) (negPart b), ← Nat.add_assoc (posPart b) (negPart b)] at k3
  rw [Nat.add_assoc (posPart b) (posPart c), Nat.add_comm (negPart a) (negPart b)] at k3
  rw [← Nat.add_assoc (posPart c) (negPart b) (negPart a)] at k3
  rw [Nat.add_comm (posPart c) (negPart b)] at k3
  rw [Nat.add_assoc (negPart b) (posPart c) (negPart a)] at k3
  rw [← Nat.add_assoc (posPart b) (negPart b) (posPart c + negPart a)] at k3
  exact d_le_iff.mpr (nat_le_of_add_le_add_left_af k3)

theorem int_le_of_lt_af {a b : Int} (h : a < b) : a ≤ b := by
  have hstep : a ≤ a + 1 := by
    rw [int_eq_d a]
    have h1 : (1 : Int) = D 1 0 := (d_zero_right 1).symm
    rw [h1, d_add_d, Nat.add_zero]
    apply d_le_iff.mpr
    rw [Nat.add_comm (posPart a) 1, Nat.add_assoc 1 (posPart a)]
    exact nat_le_add_left_af (posPart a + negPart a) 1
  exact int_le_trans_af hstep h

theorem int_lt_trans_af {a b c : Int} (h1 : a < b) (h2 : b < c) : a < c :=
  int_le_trans_af h1 (int_le_of_lt_af h2)

theorem int_lt_of_le_of_lt_af {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h1' : a + 1 ≤ b + 1 := by
    rw [int_eq_d a, int_eq_d b] at h1 ⊢
    have hone : (1 : Int) = D 1 0 := (d_zero_right 1).symm
    rw [hone, d_add_d, d_add_d]
    apply d_le_iff.mpr
    have k := d_le_iff.mp h1
    rw [Nat.add_zero (negPart b), Nat.add_zero (negPart a)]
    rw [Nat.add_assoc (posPart a) 1, Nat.add_comm 1 (negPart b), ← Nat.add_assoc (posPart a) (negPart b) 1]
    rw [Nat.add_assoc (posPart b) 1, Nat.add_comm 1 (negPart a), ← Nat.add_assoc (posPart b) (negPart a) 1]
    exact Nat.add_le_add k (Nat.le_refl 1)
  exact int_le_trans_af h1' h2

theorem int_lt_of_lt_of_le_af {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  int_le_trans_af h1 h2

theorem int_add_le_add_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rw [int_eq_d a, int_eq_d b] at h1
  rw [int_eq_d c, int_eq_d d] at h2
  rw [int_eq_d a, int_eq_d b, int_eq_d c, int_eq_d d, d_add_d, d_add_d]
  apply d_le_iff.mpr
  rw [nat_add_four_swap (posPart a) (posPart c) (negPart b) (negPart d)]
  rw [nat_add_four_swap (posPart b) (posPart d) (negPart a) (negPart c)]
  exact Nat.add_le_add (d_le_iff.mp h1) (d_le_iff.mp h2)

theorem int_add_lt_add_left_af {a b c : Int} (h : a < b) : c + a < c + b := by
  have h1 : c + (a + 1) ≤ c + b := int_add_le_add_af (int_le_refl_af c) h
  rw [← int_add_assoc_af] at h1
  exact h1

theorem int_sub_nonneg_iff_af {a b : Int} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h2 := int_add_le_add_af (int_le_refl_af a) h
    rw [int_add_zero_af, Int.sub_eq_add_neg, int_add_comm_af b (-a), ← int_add_assoc_af, int_add_neg_self_af, int_zero_add_af] at h2
    exact h2
  · intro h
    have h2 := int_add_le_add_af h (int_le_refl_af (-a))
    rw [int_add_neg_self_af, ← Int.sub_eq_add_neg] at h2
    exact h2

theorem int_sub_pos_iff_af {a b : Int} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h2 := int_add_le_add_af (int_le_refl_af a) h
    rw [int_zero_add_af, Int.sub_eq_add_neg, int_add_comm_af b (-a), ← int_add_assoc_af, int_add_neg_self_af, int_zero_add_af] at h2
    exact h2
  · intro h
    have h2 := int_add_le_add_af h (int_le_refl_af (-a))
    rw [int_add_assoc_af, int_add_comm_af 1 (-a), ← int_add_assoc_af, int_add_neg_self_af, int_zero_add_af] at h2
    rw [← Int.sub_eq_add_neg] at h2
    exact h2

theorem int_not_lt_self_af (a : Int) (h : a < a) : False := by
  rw [int_eq_d a] at h
  have hone : (1 : Int) = D 1 0 := (d_zero_right 1).symm
  change D (posPart a) (negPart a) + 1 ≤ D (posPart a) (negPart a) at h
  rw [hone, d_add_d, Nat.add_zero] at h
  have k := d_le_iff.mp h
  rw [Nat.add_assoc (posPart a) 1, Nat.add_comm 1 (negPart a), ← Nat.add_assoc (posPart a) (negPart a) 1] at k
  exact nat_not_le_of_lt_af (Nat.le_refl _) k

theorem int_ne_of_lt_af {a b : Int} (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact int_not_lt_self_af b h

theorem int_ne_of_gt_af {a b : Int} (h : b < a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact int_not_lt_self_af b h

theorem int_nonneg_exists_nat {a : Int} (h : 0 ≤ a) : ∃ k : Nat, a = Int.ofNat k := by
  rw [int_eq_d a] at h ⊢
  have h0 : (0 : Int) = D 0 0 := (d_zero_right 0).symm
  rw [h0] at h
  have k := d_le_iff.mp h
  rw [Nat.zero_add, Nat.add_zero] at k
  exact ⟨posPart a - negPart a, d_of_ge k⟩

theorem int_pos_exists_succ {a : Int} (h : 0 < a) : ∃ k : Nat, a = Int.ofNat (k + 1) := by
  rw [int_eq_d a] at h ⊢
  have h1 : (0 + 1 : Int) = D 1 0 := (d_zero_right 1).symm
  change (0 + 1 : Int) ≤ D (posPart a) (negPart a) at h
  rw [h1] at h
  have k := d_le_iff.mp h
  rw [Nat.add_zero, Nat.add_comm 1 (negPart a)] at k
  have hsub := nat_sub_succ_eq_of_lt_af k
  have hge : negPart a ≤ posPart a := Nat.le_trans (nat_le_add_right_af (negPart a) 1) k
  rw [d_of_ge hge, hsub]
  exact ⟨posPart a - (negPart a + 1), rfl⟩

theorem int_mul_nonneg_af {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases int_nonneg_exists_nat ha with
  | intro m hm =>
      cases int_nonneg_exists_nat hb with
      | intro n hn =>
          rw [hm, hn]
          exact Int.NonNeg.mk (m * n)

theorem int_mul_pos_af {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases int_pos_exists_succ ha with
  | intro m hm =>
      cases int_pos_exists_succ hb with
      | intro n hn =>
          rw [hm, hn]
          change Int.ofNat 1 ≤ Int.ofNat ((m + 1) * (n + 1))
          rw [← d_zero_right 1, ← d_zero_right ((m + 1) * (n + 1))]
          apply d_le_iff.mpr
          rw [Nat.add_zero, Nat.add_zero, Nat.mul_succ, Nat.add_succ]
          exact Nat.succ_le_succ (Nat.zero_le _)

theorem int_lt_or_eq_or_gt_af (a b : Int) : a < b ∨ a = b ∨ b < a := by
  rw [int_eq_d a, int_eq_d b]
  have hone : (1 : Int) = D 1 0 := (d_zero_right 1).symm
  cases nat_lt_or_ge_af (posPart a + negPart b) (posPart b + negPart a) with
  | inl hlt =>
      apply Or.inl
      change D (posPart a) (negPart a) + 1 ≤ D (posPart b) (negPart b)
      rw [hone, d_add_d, Nat.add_zero]
      apply d_le_iff.mpr
      rw [Nat.add_assoc (posPart a) 1, Nat.add_comm 1 (negPart b), ← Nat.add_assoc (posPart a) (negPart b) 1]
      exact hlt
  | inr hge =>
      cases nat_lt_or_ge_af (posPart b + negPart a) (posPart a + negPart b) with
      | inl hgt =>
          apply Or.inr
          apply Or.inr
          change D (posPart b) (negPart b) + 1 ≤ D (posPart a) (negPart a)
          rw [hone, d_add_d, Nat.add_zero]
          apply d_le_iff.mpr
          rw [Nat.add_assoc (posPart b) 1, Nat.add_comm 1 (negPart a), ← Nat.add_assoc (posPart b) (negPart a) 1]
          exact hgt
      | inr hge2 =>
          exact Or.inr (Or.inl (d_eq_of_cross (nat_le_antisymm_af hge2 hge)))

theorem int_neg_pos_of_neg_af {a : Int} (h : a < 0) : 0 < -a := by
  have h1 := int_sub_pos_iff_af.mpr h
  rw [Int.sub_eq_add_neg, int_zero_add_af] at h1
  exact h1

theorem int_neg_mul_neg_af (a b : Int) : (-a) * (-b) = a * b := by
  rw [int_eq_d a, int_eq_d b, d_neg, d_neg, d_mul_d, d_mul_d]
  rw [Nat.add_comm (negPart a * negPart b) (posPart a * posPart b)]
  rw [Nat.add_comm (negPart a * posPart b) (posPart a * negPart b)]

theorem int_sq_nonneg_af (a : Int) : 0 ≤ a * a := by
  cases int_lt_or_eq_or_gt_af a 0 with
  | inl hlt =>
      rw [← int_neg_mul_neg_af a a]
      exact int_mul_nonneg_af (int_le_of_lt_af (int_neg_pos_of_neg_af hlt)) (int_le_of_lt_af (int_neg_pos_of_neg_af hlt))
  | inr h =>
      cases h with
      | inl heq =>
          rw [heq, int_zero_mul_af]
          exact int_le_refl_af 0
      | inr hgt => exact int_mul_nonneg_af (int_le_of_lt_af hgt) (int_le_of_lt_af hgt)

theorem int_sq_pos_of_ne_zero_af {a : Int} (hne : a ≠ 0) : 0 < a * a := by
  cases int_lt_or_eq_or_gt_af a 0 with
  | inl hlt =>
      rw [← int_neg_mul_neg_af a a]
      exact int_mul_pos_af (int_neg_pos_of_neg_af hlt) (int_neg_pos_of_neg_af hlt)
  | inr h =>
      cases h with
      | inl heq => exact False.elim (hne heq)
      | inr hgt => exact int_mul_pos_af hgt hgt

theorem int_mul_lt_mul_of_pos_left_af {c a b : Int} (hc : 0 < c) (hab : a < b) : c * a < c * b := by
  apply int_sub_pos_iff_af.mp
  have hsub : 0 < b - a := int_sub_pos_iff_af.mpr hab
  have hprod : 0 < c * (b - a) := int_mul_pos_af hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [int_sub_eq_add_neg_one_mul_af, int_mul_add_af, int_sub_eq_add_neg_one_mul_af]
    rw [← int_mul_assoc_af, int_mul_comm_af c (-1), int_mul_assoc_af]
  rw [← heq]
  exact hprod

theorem int_mul_lt_mul_of_pos_right_af {c a b : Int} (hc : 0 < c) (hab : a < b) : a * c < b * c := by
  rw [int_mul_comm_af a c, int_mul_comm_af b c]
  exact int_mul_lt_mul_of_pos_left_af hc hab

theorem int_mul_le_mul_of_nonneg_left_af {c a b : Int} (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  apply int_sub_nonneg_iff_af.mp
  have hsub : 0 ≤ b - a := int_sub_nonneg_iff_af.mpr hab
  have hprod : 0 ≤ c * (b - a) := int_mul_nonneg_af hc hsub
  have heq : c * (b - a) = c * b - c * a := by
    rw [int_sub_eq_add_neg_one_mul_af, int_mul_add_af, int_sub_eq_add_neg_one_mul_af]
    rw [← int_mul_assoc_af, int_mul_comm_af c (-1), int_mul_assoc_af]
  rw [← heq]
  exact hprod

theorem int_lt_of_mul_lt_mul_left_af {c a b : Int} (hc : 0 < c) (h : c * a < c * b) : a < b := by
  cases int_lt_or_eq_or_gt_af a b with
  | inl hlt => exact hlt
  | inr hrest =>
      cases hrest with
      | inl heq =>
          rw [heq] at h
          exact False.elim (int_not_lt_self_af (c * b) h)
      | inr hgt =>
          have hrev := int_mul_lt_mul_of_pos_left_af hc hgt
          exact False.elim (int_not_lt_self_af (c * a) (int_lt_trans_af h hrev))

theorem int_pos_of_mul_pos_left_af {c a : Int} (hc : 0 < c) (h : 0 < c * a) : 0 < a := by
  rw [← int_mul_zero_af c] at h
  exact int_lt_of_mul_lt_mul_left_af hc h

theorem int_le_of_mul_le_mul_left_af {c a b : Int} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  cases int_lt_or_eq_or_gt_af b a with
  | inl hlt =>
      have hrev := int_mul_lt_mul_of_pos_left_af hc hlt
      exact False.elim (int_not_lt_self_af (c * b) (int_lt_of_lt_of_le_af hrev h))
  | inr hrest =>
      cases hrest with
      | inl heq =>
          rw [heq]
          exact int_le_refl_af a
      | inr hgt => exact int_le_of_lt_af hgt

theorem int_eq_zero_of_mul_eq_zero_af {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases int_lt_or_eq_or_gt_af a 0 with
  | inl ha =>
      cases int_lt_or_eq_or_gt_af b 0 with
      | inl hb =>
          have hp : 0 < (-a) * (-b) := int_mul_pos_af (int_neg_pos_of_neg_af ha) (int_neg_pos_of_neg_af hb)
          rw [int_neg_mul_neg_af, h] at hp
          exact False.elim (int_not_lt_self_af 0 hp)
      | inr hbr =>
          cases hbr with
          | inl hb0 => exact Or.inr hb0
          | inr hb =>
              have hp : 0 < (-a) * b := int_mul_pos_af (int_neg_pos_of_neg_af ha) hb
              have heq : (-a) * b = -(a * b) := by
                rw [int_neg_eq_neg_one_mul_af a, int_mul_assoc_af, ← int_neg_eq_neg_one_mul_af]
              rw [heq, h] at hp
              exact False.elim (int_not_lt_self_af 0 hp)
  | inr har =>
      cases har with
      | inl ha0 => exact Or.inl ha0
      | inr ha =>
          cases int_lt_or_eq_or_gt_af b 0 with
          | inl hb =>
              have hp : 0 < a * (-b) := int_mul_pos_af ha (int_neg_pos_of_neg_af hb)
              have heq : a * (-b) = -(a * b) := by
                rw [int_neg_eq_neg_one_mul_af b, ← int_mul_assoc_af, int_mul_comm_af a (-1), int_mul_assoc_af, ← int_neg_eq_neg_one_mul_af]
              rw [heq, h] at hp
              exact False.elim (int_not_lt_self_af 0 hp)
          | inr hbr =>
              cases hbr with
              | inl hb0 => exact Or.inr hb0
              | inr hb =>
                  have hp : 0 < a * b := int_mul_pos_af ha hb
                  rw [h] at hp
                  exact False.elim (int_not_lt_self_af 0 hp)

/-! ### Axiom-Free Exhaustive Structural Reflective `Int` Polynomial Ring Kernel (`ZExpr`) -/

inductive ZExpr where
  | lit : Int → ZExpr
  | var : Nat → ZExpr
  | add : ZExpr → ZExpr → ZExpr
  | sub : ZExpr → ZExpr → ZExpr
  | neg : ZExpr → ZExpr
  | mul : ZExpr → ZExpr → ZExpr

def evalZ (env : Nat → Int) : ZExpr → Int
  | ZExpr.lit c => c
  | ZExpr.var i => env i
  | ZExpr.add a b => evalZ env a + evalZ env b
  | ZExpr.sub a b => evalZ env a - evalZ env b
  | ZExpr.neg a => -(evalZ env a)
  | ZExpr.mul a b => evalZ env a * evalZ env b

def natCmp : Nat → Nat → Ordering
  | 0, 0 => Ordering.eq
  | 0, _ + 1 => Ordering.lt
  | _ + 1, 0 => Ordering.gt
  | a + 1, b + 1 => natCmp a b

def monCmp : List Nat → List Nat → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | a :: as, b :: bs =>
      match natCmp a b with
      | Ordering.lt => Ordering.lt
      | Ordering.eq => monCmp as bs
      | Ordering.gt => Ordering.gt

theorem nat_eq_of_cmp_eq {a b : Nat} (h : natCmp a b = Ordering.eq) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem mon_eq_of_cmp_eq {m1 m2 : List Nat} (h : monCmp m1 m2 = Ordering.eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
      cases m2 with
      | nil => rfl
      | cons _ _ => cases h
  | cons a as ih =>
      cases m2 with
      | nil => cases h
      | cons b bs =>
          unfold monCmp at h
          cases hc : natCmp a b with
          | lt => rw [hc] at h; cases h
          | gt => rw [hc] at h; cases h
          | eq =>
              rw [hc] at h
              rw [nat_eq_of_cmp_eq hc, ih h]

def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem int_eq_zero_of_isZero {c : Int} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | negSucc _ => cases h

def insertVar (v : Nat) : List Nat → List Nat
  | [] => [v]
  | u :: us =>
      match natCmp v u with
      | Ordering.lt => v :: u :: us
      | Ordering.eq => v :: u :: us
      | Ordering.gt => u :: insertVar v us

def mergeMon : List Nat → List Nat → List Nat
  | [], m2 => m2
  | v :: vs, m2 => insertVar v (mergeMon vs m2)

def evalMon (env : Nat → Int) : List Nat → Int
  | [] => 1
  | v :: vs => env v * evalMon env vs

theorem evalMon_nil (env : Nat → Int) : evalMon env [] = 1 := rfl
theorem evalMon_cons (env : Nat → Int) (v : Nat) (vs : List Nat) :
    evalMon env (v :: vs) = env v * evalMon env vs := rfl

theorem evalMon_insertVar (env : Nat → Int) (v : Nat) (m : List Nat) :
    evalMon env (insertVar v m) = env v * evalMon env m := by
  induction m with
  | nil => rfl
  | cons u us ih =>
      unfold insertVar
      cases hc : natCmp v u with
      | lt => rfl
      | eq => rfl
      | gt =>
          rw [evalMon_cons, ih, evalMon_cons]
          rw [← int_mul_assoc_af, int_mul_comm_af (env u) (env v), int_mul_assoc_af]

theorem evalMon_mergeMon (env : Nat → Int) (m1 m2 : List Nat) :
    evalMon env (mergeMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  induction m1 with
  | nil =>
      change evalMon env m2 = 1 * evalMon env m2
      exact (int_one_mul_af _).symm
  | cons v vs ih =>
      change evalMon env (insertVar v (mergeMon vs m2)) = (env v * evalMon env vs) * evalMon env m2
      rw [evalMon_insertVar, ih, int_mul_assoc_af]

abbrev ZPoly := List (List Nat × Int)

def evalPoly (env : Nat → Int) : ZPoly → Int
  | [] => 0
  | (m, c) :: rest => c * evalMon env m + evalPoly env rest

theorem evalPoly_nil (env : Nat → Int) : evalPoly env [] = 0 := rfl
theorem evalPoly_cons (env : Nat → Int) (m : List Nat) (c : Int) (rest : ZPoly) :
    evalPoly env ((m, c) :: rest) = c * evalMon env m + evalPoly env rest := rfl

def insertNonZero (m : List Nat) (c : Int) : ZPoly → ZPoly
  | [] => [(m, c)]
  | (m', c') :: rest =>
      match monCmp m m' with
      | Ordering.lt => (m, c) :: (m', c') :: rest
      | Ordering.gt => (m', c') :: insertNonZero m c rest
      | Ordering.eq =>
          match intIsZero (c + c') with
          | true => rest
          | false => (m', c + c') :: rest

def insertTerm (m : List Nat) (c : Int) (p : ZPoly) : ZPoly :=
  match intIsZero c with
  | true => p
  | false => insertNonZero m c p

theorem evalPoly_insertNonZero (env : Nat → Int) (m : List Nat) (c : Int) (p : ZPoly) :
    evalPoly env (insertNonZero m c p) = c * evalMon env m + evalPoly env p := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
      cases hd with
      | mk m' c' =>
          unfold insertNonZero
          cases hcmp : monCmp m m' with
          | lt => rfl
          | gt =>
              rw [evalPoly_cons, evalPoly_cons, ih]
              rw [← int_add_assoc_af, int_add_comm_af (c' * evalMon env m') (c * evalMon env m), int_add_assoc_af]
          | eq =>
              have hmeq := mon_eq_of_cmp_eq hcmp
              cases hsz : intIsZero (c + c') with
              | true =>
                  have hs0 := int_eq_zero_of_isZero hsz
                  rw [evalPoly_cons, hmeq, ← int_add_assoc_af, ← int_add_mul_af, hs0, int_zero_mul_af, int_zero_add_af]
              | false =>
                  rw [evalPoly_cons, evalPoly_cons, hmeq, int_add_mul_af, int_add_assoc_af]

theorem evalPoly_insertTerm (env : Nat → Int) (m : List Nat) (c : Int) (p : ZPoly) :
    evalPoly env (insertTerm m c p) = c * evalMon env m + evalPoly env p := by
  unfold insertTerm
  cases hz : intIsZero c with
  | true =>
      have hc0 := int_eq_zero_of_isZero hz
      rw [hc0, int_zero_mul_af, int_zero_add_af]
  | false => exact evalPoly_insertNonZero env m c p

def addPoly : ZPoly → ZPoly → ZPoly
  | [], p2 => p2
  | (m, c) :: rest, p2 => insertTerm m c (addPoly rest p2)

theorem evalPoly_addPoly (env : Nat → Int) (p1 p2 : ZPoly) :
    evalPoly env (addPoly p1 p2) = evalPoly env p1 + evalPoly env p2 := by
  induction p1 with
  | nil =>
      change evalPoly env p2 = 0 + evalPoly env p2
      exact (int_zero_add_af _).symm
  | cons hd rest ih =>
      cases hd with
      | mk m c =>
          change evalPoly env (insertTerm m c (addPoly rest p2)) =
            (c * evalMon env m + evalPoly env rest) + evalPoly env p2
          rw [evalPoly_insertTerm, ih, int_add_assoc_af]

def scalePoly (m : List Nat) (c : Int) : ZPoly → ZPoly
  | [] => []
  | (m', c') :: rest => insertTerm (mergeMon m m') (c * c') (scalePoly m c rest)

theorem evalPoly_scalePoly (env : Nat → Int) (m : List Nat) (c : Int) (p : ZPoly) :
    evalPoly env (scalePoly m c p) = c * evalMon env m * evalPoly env p := by
  induction p with
  | nil =>
      change 0 = c * evalMon env m * 0
      exact (int_mul_zero_af _).symm
  | cons hd rest ih =>
      cases hd with
      | mk m' c' =>
          change evalPoly env (insertTerm (mergeMon m m') (c * c') (scalePoly m c rest)) =
            c * evalMon env m * (c' * evalMon env m' + evalPoly env rest)
          rw [evalPoly_insertTerm, ih, evalMon_mergeMon, int_mul_add_af]
          have hterm : (c * c') * (evalMon env m * evalMon env m') =
              (c * evalMon env m) * (c' * evalMon env m') := by
            rw [int_mul_assoc_af c c', ← int_mul_assoc_af c' (evalMon env m)]
            rw [int_mul_comm_af c' (evalMon env m), int_mul_assoc_af (evalMon env m) c']
            rw [← int_mul_assoc_af c (evalMon env m)]
          rw [hterm]

def mulPoly : ZPoly → ZPoly → ZPoly
  | [], _ => []
  | (m, c) :: rest, p2 => addPoly (scalePoly m c p2) (mulPoly rest p2)

theorem evalPoly_mulPoly (env : Nat → Int) (p1 p2 : ZPoly) :
    evalPoly env (mulPoly p1 p2) = evalPoly env p1 * evalPoly env p2 := by
  induction p1 with
  | nil =>
      change 0 = 0 * evalPoly env p2
      exact (int_zero_mul_af _).symm
  | cons hd rest ih =>
      cases hd with
      | mk m c =>
          change evalPoly env (addPoly (scalePoly m c p2) (mulPoly rest p2)) =
            (c * evalMon env m + evalPoly env rest) * evalPoly env p2
          rw [evalPoly_addPoly, evalPoly_scalePoly, ih, int_add_mul_af]

def negPoly (p : ZPoly) : ZPoly := scalePoly [] (-1) p

theorem evalPoly_negPoly (env : Nat → Int) (p : ZPoly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  unfold negPoly
  rw [evalPoly_scalePoly, evalMon_nil, int_mul_one_af, ← int_neg_eq_neg_one_mul_af]

def normZ : ZExpr → ZPoly
  | ZExpr.lit c => insertTerm [] c []
  | ZExpr.var i => [([i], 1)]
  | ZExpr.add a b => addPoly (normZ a) (normZ b)
  | ZExpr.sub a b => addPoly (normZ a) (negPoly (normZ b))
  | ZExpr.neg a => negPoly (normZ a)
  | ZExpr.mul a b => mulPoly (normZ a) (normZ b)

theorem evalPoly_normZ (env : Nat → Int) (e : ZExpr) :
    evalPoly env (normZ e) = evalZ env e := by
  induction e with
  | lit c =>
      change evalPoly env (insertTerm [] c []) = c
      rw [evalPoly_insertTerm, evalMon_nil, evalPoly_nil, int_mul_one_af, int_add_zero_af]
  | var i =>
      change 1 * (env i * 1) + 0 = env i
      rw [int_mul_one_af, int_one_mul_af, int_add_zero_af]
  | add a b iha ihb =>
      change evalPoly env (addPoly (normZ a) (normZ b)) = evalZ env a + evalZ env b
      rw [evalPoly_addPoly, iha, ihb]
  | sub a b iha ihb =>
      change evalPoly env (addPoly (normZ a) (negPoly (normZ b))) = evalZ env a - evalZ env b
      rw [evalPoly_addPoly, evalPoly_negPoly, iha, ihb, Int.sub_eq_add_neg]
  | neg a iha =>
      change evalPoly env (negPoly (normZ a)) = -(evalZ env a)
      rw [evalPoly_negPoly, iha]
  | mul a b iha ihb =>
      change evalPoly env (mulPoly (normZ a) (normZ b)) = evalZ env a * evalZ env b
      rw [evalPoly_mulPoly, iha, ihb]

theorem zring (env : Nat → Int) (e1 e2 : ZExpr) (h : normZ e1 = normZ e2) :
    evalZ env e1 = evalZ env e2 := by
  rw [← evalPoly_normZ env e1, h, evalPoly_normZ env e2]

def env1 (x0 : Int) : Nat → Int
  | 0 => x0
  | _ + 1 => 0

def env2 (x0 x1 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | _ + 2 => 0

def env3 (x0 x1 x2 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ + 3 => 0

def env4 (x0 x1 x2 x3 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ + 4 => 0

def env5 (x0 x1 x2 x3 x4 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | _ + 5 => 0

def env6 (x0 x1 x2 x3 x4 x5 : Int) : Nat → Int
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4
  | 5 => x5
  | _ + 6 => 0

def v0 : ZExpr := ZExpr.var 0
def v1 : ZExpr := ZExpr.var 1
def v2 : ZExpr := ZExpr.var 2
def v3 : ZExpr := ZExpr.var 3
def v4 : ZExpr := ZExpr.var 4
def v5 : ZExpr := ZExpr.var 5

/-! ## Section 1 (V1): Watt-Maxwell 3rd-Order Routh-Hurwitz Stability & Steady-State Droop (26 Theorems) -/

def routhMargin (a0 a1 a2 a3 : Int) : Int := a1 * a2 - a0 * a3

def routhStable (a0 a1 a2 a3 : Int) : Prop :=
  0 < a0 ∧ 0 < a1 ∧ 0 < a2 ∧ 0 < a3 ∧ 0 < routhMargin a0 a1 a2 a3

def cubicPoly (a0 a1 a2 a3 s : Int) : Int :=
  a0 * s * s * s + a1 * s * s + a2 * s + a3

def plantA3 (k : Int) : Int := 6 * (1 + k)

def droopRel (k d e : Int) : Prop := (1 + k) * e = d

theorem routh_margin_def (a0 a1 a2 a3 : Int) :
    routhMargin a0 a1 a2 a3 = a1 * a2 - a0 * a3 := rfl

theorem routh_margin_pos_iff (a0 a1 a2 a3 : Int) :
    0 < routhMargin a0 a1 a2 a3 ↔ a0 * a3 < a1 * a2 :=
  int_sub_pos_iff_af

theorem routh_margin_nonpos_iff (a0 a1 a2 a3 : Int) :
    routhMargin a0 a1 a2 a3 ≤ 0 ↔ a1 * a2 ≤ a0 * a3 := by
  constructor
  · intro h
    have h2 : 0 ≤ -(routhMargin a0 a1 a2 a3) := by
      have k := int_sub_nonneg_iff_af.mpr h
      rw [Int.sub_eq_add_neg, int_zero_add_af] at k
      exact k
    have hneg : -(routhMargin a0 a1 a2 a3) = a0 * a3 - a1 * a2 :=
      zring (env4 a0 a1 a2 a3)
        (ZExpr.neg (ZExpr.sub (ZExpr.mul v1 v2) (ZExpr.mul v0 v3)))
        (ZExpr.sub (ZExpr.mul v0 v3) (ZExpr.mul v1 v2)) rfl
    rw [hneg] at h2
    exact int_sub_nonneg_iff_af.mp h2
  · intro h
    have h2 : 0 ≤ a0 * a3 - a1 * a2 := int_sub_nonneg_iff_af.mpr h
    have hneg : a0 * a3 - a1 * a2 = 0 - routhMargin a0 a1 a2 a3 :=
      zring (env4 a0 a1 a2 a3)
        (ZExpr.sub (ZExpr.mul v0 v3) (ZExpr.mul v1 v2))
        (ZExpr.sub (ZExpr.lit 0) (ZExpr.sub (ZExpr.mul v1 v2) (ZExpr.mul v0 v3))) rfl
    rw [hneg] at h2
    exact int_sub_nonneg_iff_af.mp h2

theorem routh_margin_scale_quad (c a0 a1 a2 a3 : Int) :
    routhMargin (c * a0) (c * a1) (c * a2) (c * a3) = (c * c) * routhMargin a0 a1 a2 a3 :=
  zring (env5 c a0 a1 a2 a3)
    (ZExpr.sub (ZExpr.mul (ZExpr.mul v0 v2) (ZExpr.mul v0 v3))
               (ZExpr.mul (ZExpr.mul v0 v1) (ZExpr.mul v0 v4)))
    (ZExpr.mul (ZExpr.mul v0 v0) (ZExpr.sub (ZExpr.mul v2 v3) (ZExpr.mul v1 v4))) rfl

theorem routh_stable_scale_pos {c a0 a1 a2 a3 : Int} (hc : 0 < c)
    (h : routhStable a0 a1 a2 a3) :
    routhStable (c * a0) (c * a1) (c * a2) (c * a3) := by
  rcases h with ⟨h0, h1, h2, h3, hm⟩
  refine ⟨int_mul_pos_af hc h0, int_mul_pos_af hc h1, int_mul_pos_af hc h2, int_mul_pos_af hc h3, ?_⟩
  rw [routh_margin_scale_quad]
  exact int_mul_pos_af (int_mul_pos_af hc hc) hm

theorem routh_margin_damping_monotone {a0 a1 a1' a2 a3 : Int}
    (ha2 : 0 < a2) (h : a1 < a1') :
    routhMargin a0 a1 a2 a3 < routhMargin a0 a1' a2 a3 := by
  apply int_sub_pos_iff_af.mp
  have hdiff : routhMargin a0 a1' a2 a3 - routhMargin a0 a1 a2 a3 = (a1' - a1) * a2 :=
    zring (env5 a0 a1 a1' a2 a3)
      (ZExpr.sub (ZExpr.sub (ZExpr.mul v2 v3) (ZExpr.mul v0 v4))
                 (ZExpr.sub (ZExpr.mul v1 v3) (ZExpr.mul v0 v4)))
      (ZExpr.mul (ZExpr.sub v2 v1) v3) rfl
  rw [hdiff]
  exact int_mul_pos_af (int_sub_pos_iff_af.mpr h) ha2

theorem routh_margin_gain_antitone {a0 a1 a2 a3 a3' : Int}
    (ha0 : 0 < a0) (h : a3 < a3') :
    routhMargin a0 a1 a2 a3' < routhMargin a0 a1 a2 a3 := by
  apply int_sub_pos_iff_af.mp
  have hdiff : routhMargin a0 a1 a2 a3 - routhMargin a0 a1 a2 a3' = a0 * (a3' - a3) :=
    zring (env5 a0 a1 a2 a3 a3')
      (ZExpr.sub (ZExpr.sub (ZExpr.mul v1 v2) (ZExpr.mul v0 v3))
                 (ZExpr.sub (ZExpr.mul v1 v2) (ZExpr.mul v0 v4)))
      (ZExpr.mul v0 (ZExpr.sub v4 v3)) rfl
  rw [hdiff]
  exact int_mul_pos_af ha0 (int_sub_pos_iff_af.mpr h)

theorem routh_stable_of_smaller_gain {a0 a1 a2 a3Lo a3Hi : Int}
    (hHi : routhStable a0 a1 a2 a3Hi) (hLoPos : 0 < a3Lo) (hLe : a3Lo ≤ a3Hi) :
    routhStable a0 a1 a2 a3Lo := by
  rcases hHi with ⟨h0, h1, h2, _, hm⟩
  refine ⟨h0, h1, h2, hLoPos, ?_⟩
  have hdiff : 0 ≤ routhMargin a0 a1 a2 a3Lo - routhMargin a0 a1 a2 a3Hi := by
    have heq : routhMargin a0 a1 a2 a3Lo - routhMargin a0 a1 a2 a3Hi = a0 * (a3Hi - a3Lo) :=
      zring (env5 a0 a1 a2 a3Lo a3Hi)
        (ZExpr.sub (ZExpr.sub (ZExpr.mul v1 v2) (ZExpr.mul v0 v3))
                   (ZExpr.sub (ZExpr.mul v1 v2) (ZExpr.mul v0 v4)))
        (ZExpr.mul v0 (ZExpr.sub v4 v3)) rfl
    rw [heq]
    exact int_mul_nonneg_af (int_le_of_lt_af h0) (int_sub_nonneg_iff_af.mpr hLe)
  exact int_lt_of_lt_of_le_af hm (int_sub_nonneg_iff_af.mp hdiff)

theorem routh_zero_damping_obstruction {a0 a2 a3 : Int} (h0 : 0 < a0) (h3 : 0 < a3) :
    routhMargin a0 0 a2 a3 < 0 := by
  apply int_sub_pos_iff_af.mp
  have heq : 0 - routhMargin a0 0 a2 a3 = a0 * a3 :=
    zring (env3 a0 a2 a3)
      (ZExpr.sub (ZExpr.lit 0) (ZExpr.sub (ZExpr.mul (ZExpr.lit 0) v1) (ZExpr.mul v0 v2)))
      (ZExpr.mul v0 v2) rfl
  rw [heq]
  exact int_mul_pos_af h0 h3

theorem routh_zero_damping_not_stable (a0 a2 a3 : Int) :
    ¬ routhStable a0 0 a2 a3 := by
  intro h
  rcases h with ⟨_, h1, _, _, _⟩
  exact int_not_lt_self_af 0 h1

theorem routh_critical_factorization {a0 a1 a2 a3 : Int}
    (hcrit : a0 * a3 = a1 * a2) (s : Int) :
    a0 * cubicPoly a0 a1 a2 a3 s = (a0 * s + a1) * (a0 * s * s + a2) := by
  have hid : a0 * cubicPoly a0 a1 a2 a3 s - (a0 * s + a1) * (a0 * s * s + a2) =
      a0 * a3 - a1 * a2 :=
    zring (env5 a0 a1 a2 a3 s)
      (ZExpr.sub
        (ZExpr.mul v0
          (ZExpr.add (ZExpr.add (ZExpr.add (ZExpr.mul (ZExpr.mul (ZExpr.mul v0 v4) v4) v4)
                                           (ZExpr.mul (ZExpr.mul v1 v4) v4))
                                (ZExpr.mul v2 v4))
                     v3))
        (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v4) v1)
                   (ZExpr.add (ZExpr.mul (ZExpr.mul v0 v4) v4) v2)))
      (ZExpr.sub (ZExpr.mul v0 v3) (ZExpr.mul v1 v2)) rfl
  rw [hcrit] at hid
  have hzero : a1 * a2 - a1 * a2 = 0 := by
    rw [Int.sub_eq_add_neg, int_add_neg_self_af]
  rw [hzero] at hid
  have hsum := congrArg (fun z => z + (a0 * s + a1) * (a0 * s * s + a2)) hid
  have hL : a0 * cubicPoly a0 a1 a2 a3 s - (a0 * s + a1) * (a0 * s * s + a2) +
      (a0 * s + a1) * (a0 * s * s + a2) = a0 * cubicPoly a0 a1 a2 a3 s :=
    zring (env2 (a0 * cubicPoly a0 a1 a2 a3 s) ((a0 * s + a1) * (a0 * s * s + a2)))
      (ZExpr.add (ZExpr.sub v0 v1) v1) v0 rfl
  rw [hL, int_zero_add_af] at hsum
  exact hsum

theorem routh_critical_real_root (a1 a2 : Int) :
    cubicPoly 1 a1 a2 (a1 * a2) (-a1) = 0 :=
  zring (env2 a1 a2)
    (ZExpr.add (ZExpr.add (ZExpr.add
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 1) (ZExpr.neg v0)) (ZExpr.neg v0)) (ZExpr.neg v0))
      (ZExpr.mul (ZExpr.mul v0 (ZExpr.neg v0)) (ZExpr.neg v0)))
      (ZExpr.mul v1 (ZExpr.neg v0)))
      (ZExpr.mul v0 v1))
    (ZExpr.lit 0) rfl

theorem routh_critical_oscillation_annihilator (a1 a2 : Int) :
    1 * (-a2) + a2 = 0 ∧ routhMargin 1 a1 a2 (a1 * a2) = 0 := by
  constructor
  · exact zring (env1 a2) (ZExpr.add (ZExpr.mul (ZExpr.lit 1) (ZExpr.neg v0)) v0) (ZExpr.lit 0) rfl
  · exact zring (env2 a1 a2)
      (ZExpr.sub (ZExpr.mul v0 v1) (ZExpr.mul (ZExpr.lit 1) (ZExpr.mul v0 v1))) (ZExpr.lit 0) rfl

theorem routh_hunting_witness_equal :
    routhMargin 1 6 11 66 = 0 ∧ ¬ routhStable 1 6 11 66 := by
  constructor
  · rfl
  · intro h
    rcases h with ⟨_, _, _, _, hm⟩
    exact int_not_lt_self_af 0 hm

theorem routh_hunting_witness_supercritical :
    routhMargin 1 6 11 72 < 0 ∧ ¬ routhStable 1 6 11 72 := by
  constructor
  · exact Int.NonNeg.mk 5
  · intro h
    rcases h with ⟨_, _, _, _, hm⟩
    have hneg : routhMargin 1 6 11 72 < 0 := Int.NonNeg.mk 5
    exact int_not_lt_self_af 0 (int_lt_trans_af hm hneg)

theorem plant_p1_routh_margin_formula (k : Int) :
    routhMargin 1 6 11 (plantA3 k) = 6 * (10 - k) :=
  zring (env1 k)
    (ZExpr.sub (ZExpr.mul (ZExpr.lit 6) (ZExpr.lit 11))
               (ZExpr.mul (ZExpr.lit 1) (ZExpr.mul (ZExpr.lit 6) (ZExpr.add (ZExpr.lit 1) v0))))
    (ZExpr.mul (ZExpr.lit 6) (ZExpr.sub (ZExpr.lit 10) v0)) rfl

theorem plant_p1_stable_iff {k : Int} (hk : 0 ≤ k) :
    routhStable 1 6 11 (plantA3 k) ↔ k < 10 := by
  constructor
  · intro h
    rcases h with ⟨_, _, _, _, hm⟩
    rw [plant_p1_routh_margin_formula] at hm
    have hpos : 0 < 10 - k := int_pos_of_mul_pos_left_af (Int.NonNeg.mk 5) hm
    exact int_sub_pos_iff_af.mp hpos
  · intro hlt
    have h6pos : (0 : Int) < 6 := Int.NonNeg.mk 5
    have h1pos : (0 : Int) < 1 := Int.NonNeg.mk 0
    have h11pos : (0 : Int) < 11 := Int.NonNeg.mk 10
    have h1k : 0 < 1 + k := by
      have h0 := int_add_le_add_af (int_le_refl_af 1) hk
      rw [int_add_zero_af] at h0
      exact int_lt_of_lt_of_le_af h1pos h0
    refine ⟨h1pos, h6pos, h11pos, int_mul_pos_af h6pos h1k, ?_⟩
    rw [plant_p1_routh_margin_formula]
    exact int_mul_pos_af h6pos (int_sub_pos_iff_af.mpr hlt)

theorem plant_p1_critical_at_10 :
    routhMargin 1 6 11 (plantA3 10) = 0 := rfl

theorem plant_p1_damped_witness_k8 :
    routhStable 1 6 11 (plantA3 8) :=
  (plant_p1_stable_iff (Int.NonNeg.mk 8)).mpr (Int.NonNeg.mk 1)

theorem plant_p1_hunting_witness_k12 :
    ¬ routhStable 1 6 11 (plantA3 12) := by
  intro h
  have hlt := (plant_p1_stable_iff (Int.NonNeg.mk 12)).mp h
  have hgt : (10 : Int) < 12 := Int.NonNeg.mk 1
  exact int_not_lt_self_af 10 (int_lt_trans_af hgt hlt)

theorem droop_exact_positive_obstruction {k d e : Int}
    (hk : 0 ≤ k) (hd : 0 < d) (hr : droopRel k d e) : 0 < e := by
  have h1k : 0 < 1 + k := by
    have h1 : (0 : Int) < 1 := Int.NonNeg.mk 0
    have h2 := int_add_le_add_af (int_le_refl_af 1) hk
    rw [int_add_zero_af] at h2
    exact int_lt_of_lt_of_le_af h1 h2
  rw [← hr] at hd
  exact int_pos_of_mul_pos_left_af h1k hd

theorem droop_strictly_less_than_disturbance {k d e : Int}
    (hk : 0 < k) (hd : 0 < d) (hr : droopRel k d e) : e < d := by
  have he : 0 < e := droop_exact_positive_obstruction (int_le_of_lt_af hk) hd hr
  apply int_sub_pos_iff_af.mp
  have hdiff : d - e = k * e := by
    rw [← hr]
    exact zring (env2 k e)
      (ZExpr.sub (ZExpr.mul (ZExpr.add (ZExpr.lit 1) v0) v1) v1)
      (ZExpr.mul v0 v1) rfl
  rw [hdiff]
  exact int_mul_pos_af hk he

theorem droop_monotone_in_gain {k1 k2 d e1 e2 : Int}
    (hk1 : 0 ≤ k1) (hlt : k1 < k2) (hd : 0 < d)
    (hr1 : droopRel k1 d e1) (hr2 : droopRel k2 d e2) : e2 < e1 := by
  have h1k1 : 0 < 1 + k1 := by
    have h1 : (0 : Int) < 1 := Int.NonNeg.mk 0
    have h2 := int_add_le_add_af (int_le_refl_af 1) hk1
    rw [int_add_zero_af] at h2
    exact int_lt_of_lt_of_le_af h1 h2
  have hk2 : 0 ≤ k2 := int_le_of_lt_af (int_lt_of_le_of_lt_af hk1 hlt)
  have he2 : 0 < e2 := droop_exact_positive_obstruction hk2 hd hr2
  have hmul : (1 + k1) * e2 < (1 + k1) * e1 := by
    rw [hr1]
    apply int_sub_pos_iff_af.mp
    rw [← hr2]
    have hdiff : (1 + k2) * e2 - (1 + k1) * e2 = (k2 - k1) * e2 :=
      zring (env3 k1 k2 e2)
        (ZExpr.sub (ZExpr.mul (ZExpr.add (ZExpr.lit 1) v1) v2)
                   (ZExpr.mul (ZExpr.add (ZExpr.lit 1) v0) v2))
        (ZExpr.mul (ZExpr.sub v1 v0) v2) rfl
    rw [hdiff]
    exact int_mul_pos_af (int_sub_pos_iff_af.mpr hlt) he2
  exact int_lt_of_mul_lt_mul_left_af h1k1 hmul

theorem droop_zero_gain_identity {d e : Int} (hr : droopRel 0 d e) : e = d := by
  unfold droopRel at hr
  rw [int_add_zero_af, int_one_mul_af] at hr
  exact hr

theorem droop_scaling_homogeneity {k d e : Int} (c : Int) (hr : droopRel k d e) :
    droopRel k (c * d) (c * e) := by
  unfold droopRel at hr ⊢
  rw [← int_mul_assoc_af, int_mul_comm_af (1 + k) c, int_mul_assoc_af, hr]

theorem watt_maxwell_tradeoff_window :
    routhStable 1 6 11 (plantA3 5) ∧ droopRel 5 6 1 ∧ 2 * (1 : Int) ≤ 6 ∧ (0 : Int) < 1 :=
  ⟨(plant_p1_stable_iff (Int.NonNeg.mk 5)).mpr (Int.NonNeg.mk 4), rfl, Int.NonNeg.mk 4, Int.NonNeg.mk 0⟩

/-! ## Section 2 (V2): ICE Inline-6 Mirror Balance vs Inline-4 & Lanchester 2x (26 Theorems) -/

def ph0 : Int × Int := (2, 0)
def ph120 : Int × Int := (-1, 1)
def ph240 : Int × Int := (-1, -1)
def ph180 : Int × Int := (-2, 0)

def phNormSq (p : Int × Int) : Int := p.1 * p.1 + 3 * p.2 * p.2

def phAdd (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)

def phScale (z : Int) (p : Int × Int) : Int × Int := (z * p.1, z * p.2)

def phRotReal (c s : Int) (p : Int × Int) : Int × Int := (c * p.1, -(s * p.2))

def phRotImag (c s : Int) (p : Int × Int) : Int × Int := (s * p.1, c * p.2)

def sumPhasors : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | p :: ps => phAdd p (sumPhasors ps)

def sumMoments : List (Int × (Int × Int)) → Int × Int
  | [] => (0, 0)
  | (z, p) :: rest => phAdd (phScale z p) (sumMoments rest)

def sumRotReal (c s : Int) : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | p :: ps => phAdd (phRotReal c s p) (sumRotReal c s ps)

def sumRotImag (c s : Int) : List (Int × Int) → Int × Int
  | [] => (0, 0)
  | p :: ps => phAdd (phRotImag c s p) (sumRotImag c s ps)

def i6Primary : List (Int × Int) := [ph0, ph240, ph120, ph120, ph240, ph0]
def i6Secondary : List (Int × Int) := [ph0, ph120, ph240, ph240, ph120, ph0]
def i6Tertiary : List (Int × Int) := [ph0, ph0, ph0, ph0, ph0, ph0]

def i4Primary : List (Int × Int) := [ph0, ph180, ph180, ph0]
def i4Secondary : List (Int × Int) := [ph0, ph0, ph0, ph0]

def i6CyclicNonMirror : List (Int × Int) := [ph0, ph120, ph240, ph0, ph120, ph240]
def i6CyclicNonMirrorK2 : List (Int × Int) := [ph0, ph240, ph120, ph0, ph240, ph120]

def mirror6Moments (z1 z2 z3 : Int) (p1 p2 p3 : Int × Int) : Int × Int :=
  sumMoments [(-z3, p3), (-z2, p2), (-z1, p1), (z1, p1), (z2, p2), (z3, p3)]

def mirror4Moments (z1 z2 : Int) (p1 p2 : Int × Int) : Int × Int :=
  sumMoments [(-z2, p2), (-z1, p1), (z1, p1), (z2, p2)]

def lanchesterVertical (c2 : Int) : Int := (-4) * c2 + (-4) * c2
def lanchesterLateral (s2 : Int) : Int := (-4) * s2 + 4 * s2

theorem eisenstein_unit_norms :
    phNormSq ph0 = 4 ∧ phNormSq ph120 = 4 ∧ phNormSq ph240 = 4 ∧ phNormSq ph180 = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem three_phase_sum_zero :
    sumPhasors [ph0, ph120, ph240] = (0, 0) := rfl

theorem two_phase_antipodal_sum_zero :
    sumPhasors [ph0, ph180] = (0, 0) := rfl

theorem rot_real_linear_sum (c s : Int) (ps : List (Int × Int)) :
    sumRotReal c s ps = phRotReal c s (sumPhasors ps) := by
  induction ps with
  | nil =>
      unfold sumRotReal sumPhasors phRotReal
      rw [int_mul_zero_af, int_mul_zero_af]
      rfl
  | cons p ps ih =>
      unfold sumRotReal sumPhasors
      rw [ih]
      unfold phAdd phRotReal
      apply Prod.ext
      · exact (int_mul_add_af c p.1 (sumPhasors ps).1).symm
      · exact zring (env3 s p.2 (sumPhasors ps).2)
          (ZExpr.add (ZExpr.neg (ZExpr.mul v0 v1)) (ZExpr.neg (ZExpr.mul v0 v2)))
          (ZExpr.neg (ZExpr.mul v0 (ZExpr.add v1 v2))) rfl

theorem rot_imag_linear_sum (c s : Int) (ps : List (Int × Int)) :
    sumRotImag c s ps = phRotImag c s (sumPhasors ps) := by
  induction ps with
  | nil =>
      unfold sumRotImag sumPhasors phRotImag
      rw [int_mul_zero_af, int_mul_zero_af]
  | cons p ps ih =>
      unfold sumRotImag sumPhasors
      rw [ih]
      unfold phAdd phRotImag
      apply Prod.ext
      · exact (int_mul_add_af s p.1 (sumPhasors ps).1).symm
      · exact (int_mul_add_af c p.2 (sumPhasors ps).2).symm

theorem inline6_primary_force_zero :
    sumPhasors i6Primary = (0, 0) := rfl

theorem inline6_secondary_force_zero :
    sumPhasors i6Secondary = (0, 0) := rfl

theorem inline6_primary_rot_real_zero (c s : Int) :
    sumRotReal c s i6Primary = (0, 0) := by
  rw [rot_real_linear_sum, inline6_primary_force_zero]
  unfold phRotReal
  rw [int_mul_zero_af, int_mul_zero_af]
  rfl

theorem inline6_primary_rot_imag_zero (c s : Int) :
    sumRotImag c s i6Primary = (0, 0) := by
  rw [rot_imag_linear_sum, inline6_primary_force_zero]
  unfold phRotImag
  rw [int_mul_zero_af, int_mul_zero_af]

theorem inline6_secondary_rot_real_zero (c s : Int) :
    sumRotReal c s i6Secondary = (0, 0) := by
  rw [rot_real_linear_sum, inline6_secondary_force_zero]
  unfold phRotReal
  rw [int_mul_zero_af, int_mul_zero_af]
  rfl

theorem inline6_secondary_rot_imag_zero (c s : Int) :
    sumRotImag c s i6Secondary = (0, 0) := by
  rw [rot_imag_linear_sum, inline6_secondary_force_zero]
  unfold phRotImag
  rw [int_mul_zero_af, int_mul_zero_af]

theorem mirror6_rocking_moment_zero_general (z1 z2 z3 : Int) (p1 p2 p3 : Int × Int) :
    mirror6Moments z1 z2 z3 p1 p2 p3 = (0, 0) := by
  unfold mirror6Moments sumMoments phAdd phScale
  apply Prod.ext
  · exact zring (env6 z1 z2 z3 p1.1 p2.1 p3.1)
      (ZExpr.add (ZExpr.mul (ZExpr.neg v2) v5)
        (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v4)
          (ZExpr.add (ZExpr.mul (ZExpr.neg v0) v3)
            (ZExpr.add (ZExpr.mul v0 v3)
              (ZExpr.add (ZExpr.mul v1 v4)
                (ZExpr.add (ZExpr.mul v2 v5) (ZExpr.lit 0)))))))
      (ZExpr.lit 0) rfl
  · exact zring (env6 z1 z2 z3 p1.2 p2.2 p3.2)
      (ZExpr.add (ZExpr.mul (ZExpr.neg v2) v5)
        (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v4)
          (ZExpr.add (ZExpr.mul (ZExpr.neg v0) v3)
            (ZExpr.add (ZExpr.mul v0 v3)
              (ZExpr.add (ZExpr.mul v1 v4)
                (ZExpr.add (ZExpr.mul v2 v5) (ZExpr.lit 0)))))))
      (ZExpr.lit 0) rfl

theorem inline6_primary_rocking_moment_zero (z1 z2 z3 : Int) :
    mirror6Moments z1 z2 z3 ph120 ph240 ph0 = (0, 0) :=
  mirror6_rocking_moment_zero_general z1 z2 z3 ph120 ph240 ph0

theorem inline6_secondary_rocking_moment_zero (z1 z2 z3 : Int) :
    mirror6Moments z1 z2 z3 ph240 ph120 ph0 = (0, 0) :=
  mirror6_rocking_moment_zero_general z1 z2 z3 ph240 ph120 ph0

theorem inline6_joint_balance_theorem (z1 z2 z3 c1 s1 c2 s2 : Int) :
    sumRotReal c1 s1 i6Primary = (0, 0) ∧
    sumRotReal c2 s2 i6Secondary = (0, 0) ∧
    mirror6Moments z1 z2 z3 ph120 ph240 ph0 = (0, 0) ∧
    mirror6Moments z1 z2 z3 ph240 ph120 ph0 = (0, 0) :=
  ⟨inline6_primary_rot_real_zero c1 s1, inline6_secondary_rot_real_zero c2 s2,
   inline6_primary_rocking_moment_zero z1 z2 z3, inline6_secondary_rocking_moment_zero z1 z2 z3⟩

theorem inline6_tertiary_k3_resonance_obstruction :
    sumPhasors i6Tertiary = (12, 0) ∧ sumPhasors i6Tertiary ≠ (0, 0) := by
  refine ⟨rfl, ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  cases h1

theorem inline6_tertiary_rocking_moment_zero (z1 z2 z3 : Int) :
    mirror6Moments z1 z2 z3 ph0 ph0 ph0 = (0, 0) :=
  mirror6_rocking_moment_zero_general z1 z2 z3 ph0 ph0 ph0

theorem inline4_primary_force_zero :
    sumPhasors i4Primary = (0, 0) := rfl

theorem inline4_primary_rot_real_zero (c s : Int) :
    sumRotReal c s i4Primary = (0, 0) := by
  rw [rot_real_linear_sum, inline4_primary_force_zero]
  unfold phRotReal
  rw [int_mul_zero_af, int_mul_zero_af]
  rfl

theorem mirror4_rocking_moment_zero_general (z1 z2 : Int) (p1 p2 : Int × Int) :
    mirror4Moments z1 z2 p1 p2 = (0, 0) := by
  unfold mirror4Moments sumMoments phAdd phScale
  apply Prod.ext
  · exact zring (env4 z1 z2 p1.1 p2.1)
      (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v3)
        (ZExpr.add (ZExpr.mul (ZExpr.neg v0) v2)
          (ZExpr.add (ZExpr.mul v0 v2)
            (ZExpr.add (ZExpr.mul v1 v3) (ZExpr.lit 0)))))
      (ZExpr.lit 0) rfl
  · exact zring (env4 z1 z2 p1.2 p2.2)
      (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v3)
        (ZExpr.add (ZExpr.mul (ZExpr.neg v0) v2)
          (ZExpr.add (ZExpr.mul v0 v2)
            (ZExpr.add (ZExpr.mul v1 v3) (ZExpr.lit 0)))))
      (ZExpr.lit 0) rfl

theorem inline4_primary_and_secondary_moments_zero (z1 z2 : Int) :
    mirror4Moments z1 z2 ph180 ph0 = (0, 0) ∧ mirror4Moments z1 z2 ph0 ph0 = (0, 0) :=
  ⟨mirror4_rocking_moment_zero_general z1 z2 ph180 ph0,
   mirror4_rocking_moment_zero_general z1 z2 ph0 ph0⟩

theorem inline4_secondary_k2_obstruction :
    sumPhasors i4Secondary = (8, 0) ∧ sumPhasors i4Secondary ≠ (0, 0) := by
  refine ⟨rfl, ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  cases h1

theorem inline4_secondary_rot_nonzero {c2 : Int} (hc : c2 ≠ 0) (s2 : Int) :
    (sumRotReal c2 s2 i4Secondary).1 ≠ 0 := by
  rw [rot_real_linear_sum, inline4_secondary_k2_obstruction.1]
  unfold phRotReal
  intro h
  cases int_eq_zero_of_mul_eq_zero_af h with
  | inl hc0 => exact hc hc0
  | inr h8 => cases h8

theorem nonmirror_cyclic6_forces_zero_but_rocking_obstruction :
    sumPhasors i6CyclicNonMirror = (0, 0) ∧
    sumPhasors i6CyclicNonMirrorK2 = (0, 0) ∧
    sumMoments [(-5, ph0), (-3, ph120), (-1, ph240), (1, ph0), (3, ph120), (5, ph240)] = (-12, -4) ∧
    sumMoments [(-5, ph0), (-3, ph120), (-1, ph240), (1, ph0), (3, ph120), (5, ph240)] ≠ (0, 0) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  have h1 := congrArg Prod.fst h
  cases h1

theorem lanchester_2x_cancels_inline4_k2_vertical_and_lateral (c2 s2 : Int) :
    (sumRotReal c2 s2 i4Secondary).1 + lanchesterVertical c2 = 0 ∧
    lanchesterLateral s2 = 0 := by
  rw [rot_real_linear_sum, inline4_secondary_k2_obstruction.1]
  unfold phRotReal lanchesterVertical lanchesterLateral
  constructor
  · exact zring (env1 c2)
      (ZExpr.add (ZExpr.mul v0 (ZExpr.lit 8))
                 (ZExpr.add (ZExpr.mul (ZExpr.lit (-4)) v0) (ZExpr.mul (ZExpr.lit (-4)) v0)))
      (ZExpr.lit 0) rfl
  · exact zring (env1 s2)
      (ZExpr.add (ZExpr.mul (ZExpr.lit (-4)) v0) (ZExpr.mul (ZExpr.lit 4) v0))
      (ZExpr.lit 0) rfl

theorem single_shaft_balancer_lateral_obstruction {s2 : Int} (hs : s2 ≠ 0) :
    (-8) * s2 ≠ 0 := by
  intro h
  cases int_eq_zero_of_mul_eq_zero_af h with
  | inl h8 => cases h8
  | inr hs0 => exact hs hs0

/-! ## Section 3 (V3): Froude-Rankine High-Bypass, Cauchy-Schwarz & Exact Betz 16/27 (26 Theorems) -/

def twiceKE (m dv : Int) : Int := m * dv * dv

def betzNum (n d : Int) : Int := 108 * n * (d - n) * (d - n)

def betzCeil (d : Int) : Int := 16 * d * d * d

def betzGap (n d : Int) : Int := betzCeil d - betzNum n d

theorem froude_energy_product_identity {m dv t : Int} (h : m * dv = t) :
    m * twiceKE m dv = t * t := by
  rw [← h]
  exact zring (env2 m dv)
    (ZExpr.mul v0 (ZExpr.mul (ZExpr.mul v0 v1) v1))
    (ZExpr.mul (ZExpr.mul v0 v1) (ZExpr.mul v0 v1)) rfl

theorem froude_energy_comparison_identity {m1 dv1 m2 dv2 t : Int}
    (h1 : m1 * dv1 = t) (h2 : m2 * dv2 = t) :
    m2 * twiceKE m2 dv2 = m1 * twiceKE m1 dv1 := by
  rw [froude_energy_product_identity h2, froude_energy_product_identity h1]

theorem froude_higher_mass_lower_dv {m1 m2 dv1 dv2 t : Int}
    (hm1 : 0 < m1) (hlt : m1 < m2) (ht : 0 < t)
    (h1 : m1 * dv1 = t) (h2 : m2 * dv2 = t) : dv2 < dv1 := by
  have hm2 : 0 < m2 := int_lt_trans_af hm1 hlt
  have hdv2 : 0 < dv2 := int_pos_of_mul_pos_left_af hm2 (by rw [h2]; exact ht)
  have hmul : m1 * dv2 < m1 * dv1 := by
    rw [h1, ← h2]
    exact int_mul_lt_mul_of_pos_right_af hdv2 hlt
  exact int_lt_of_mul_lt_mul_left_af hm1 hmul

theorem froude_high_bypass_strict_energy_drop {m1 m2 dv1 dv2 t : Int}
    (hm1 : 0 < m1) (hlt : m1 < m2) (ht : 0 < t)
    (h1 : m1 * dv1 = t) (h2 : m2 * dv2 = t) :
    twiceKE m2 dv2 < twiceKE m1 dv1 := by
  have hm2 : 0 < m2 := int_lt_trans_af hm1 hlt
  have hdv2 : 0 < dv2 := int_pos_of_mul_pos_left_af hm2 (by rw [h2]; exact ht)
  have hke2 : 0 < twiceKE m2 dv2 := int_mul_pos_af (int_mul_pos_af hm2 hdv2) hdv2
  have hmul : m1 * twiceKE m2 dv2 < m1 * twiceKE m1 dv1 := by
    rw [← froude_energy_comparison_identity h1 h2]
    exact int_mul_lt_mul_of_pos_right_af hke2 hlt
  exact int_lt_of_mul_lt_mul_left_af hm1 hmul

theorem froude_efficiency_monotone_cleared {v0val dv1 dv2 : Int}
    (hv : 0 < v0val) (h : dv2 < dv1) :
    2 * v0val * (2 * v0val + dv2) < 2 * v0val * (2 * v0val + dv1) := by
  have h2v : 0 < 2 * v0val := int_mul_pos_af (Int.NonNeg.mk 1) hv
  exact int_mul_lt_mul_of_pos_left_af h2v (int_add_lt_add_left_af h)

theorem froude_high_bypass_efficiency_gain {v0val m1 m2 dv1 dv2 t : Int}
    (hv : 0 < v0val) (hm1 : 0 < m1) (hlt : m1 < m2) (ht : 0 < t)
    (h1 : m1 * dv1 = t) (h2 : m2 * dv2 = t) :
    2 * v0val * (2 * v0val + dv2) < 2 * v0val * (2 * v0val + dv1) :=
  froude_efficiency_monotone_cleared hv (froude_higher_mass_lower_dv hm1 hlt ht h1 h2)

theorem froude_efficiency_strictly_below_one {v0val dv : Int} (hdv : 0 < dv) :
    2 * v0val < 2 * v0val + dv := by
  have h := int_add_lt_add_left_af (c := 2 * v0val) hdv
  rw [int_add_zero_af] at h
  exact h

theorem froude_exact_ratio_doubling {m1 dv1 dv2 t : Int}
    (hm1 : 0 < m1) (h1 : m1 * dv1 = t) (h2 : (2 * m1) * dv2 = t) :
    2 * twiceKE (2 * m1) dv2 = twiceKE m1 dv1 := by
  have hcmp := froude_energy_comparison_identity h1 h2
  have hre : m1 * (2 * twiceKE (2 * m1) dv2) = m1 * twiceKE m1 dv1 := by
    rw [← int_mul_assoc_af, int_mul_comm_af m1 2]
    exact hcmp
  have hdiff : m1 * (2 * twiceKE (2 * m1) dv2 - twiceKE m1 dv1) = 0 := by
    rw [int_sub_eq_add_neg_one_mul_af, int_mul_add_af]
    have hneg : m1 * ((-1) * twiceKE m1 dv1) = -(m1 * twiceKE m1 dv1) := by
      rw [← int_mul_assoc_af, int_mul_comm_af m1 (-1), int_mul_assoc_af, ← int_neg_eq_neg_one_mul_af]
    rw [hneg, hre, int_add_neg_self_af]
  cases int_eq_zero_of_mul_eq_zero_af hdiff with
  | inl hm0 => exact False.elim (int_ne_of_gt_af hm1 hm0)
  | inr hd0 =>
      have hsum := congrArg (fun z => z + twiceKE m1 dv1) hd0
      have hL : 2 * twiceKE (2 * m1) dv2 - twiceKE m1 dv1 + twiceKE m1 dv1 = 2 * twiceKE (2 * m1) dv2 :=
        zring (env2 (2 * twiceKE (2 * m1) dv2) (twiceKE m1 dv1))
          (ZExpr.add (ZExpr.sub v0 v1) v1) v0 rfl
      rw [hL, int_zero_add_af] at hsum
      exact hsum

theorem cauchy_schwarz_2d_gap (x1 x2 : Int) :
    2 * (x1 * x1 + x2 * x2) - (x1 + x2) * (x1 + x2) = (x1 - x2) * (x1 - x2) :=
  zring (env2 x1 x2)
    (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)))
               (ZExpr.mul (ZExpr.add v0 v1) (ZExpr.add v0 v1)))
    (ZExpr.mul (ZExpr.sub v0 v1) (ZExpr.sub v0 v1)) rfl

theorem cauchy_schwarz_2d_le (x1 x2 : Int) :
    (x1 + x2) * (x1 + x2) ≤ 2 * (x1 * x1 + x2 * x2) := by
  apply int_sub_nonneg_iff_af.mp
  rw [cauchy_schwarz_2d_gap]
  exact int_sq_nonneg_af (x1 - x2)

theorem cauchy_schwarz_2d_strict_skew {x1 x2 : Int} (hne : x1 ≠ x2) :
    (x1 + x2) * (x1 + x2) < 2 * (x1 * x1 + x2 * x2) := by
  apply int_sub_pos_iff_af.mp
  rw [cauchy_schwarz_2d_gap]
  have hdne : x1 - x2 ≠ 0 := by
    intro h0
    have hs := congrArg (fun z => z + x2) h0
    have hL : x1 - x2 + x2 = x1 := zring (env2 x1 x2) (ZExpr.add (ZExpr.sub v0 v1) v1) v0 rfl
    rw [hL, int_zero_add_af] at hs
    exact hne hs
  exact int_sq_pos_of_ne_zero_af hdne

theorem cauchy_schwarz_4d_gap (x1 x2 x3 x4 : Int) :
    4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) -
    (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) =
    (x1 - x2) * (x1 - x2) + (x1 - x3) * (x1 - x3) + (x1 - x4) * (x1 - x4) +
    (x2 - x3) * (x2 - x3) + (x2 - x4) * (x2 - x4) + (x3 - x4) * (x3 - x4) :=
  zring (env4 x1 x2 x3 x4)
    (ZExpr.sub
      (ZExpr.mul (ZExpr.lit 4)
        (ZExpr.add (ZExpr.add (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) (ZExpr.mul v2 v2)) (ZExpr.mul v3 v3)))
      (ZExpr.mul (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3)
                 (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3)))
    (ZExpr.add (ZExpr.add (ZExpr.add (ZExpr.add (ZExpr.add
      (ZExpr.mul (ZExpr.sub v0 v1) (ZExpr.sub v0 v1))
      (ZExpr.mul (ZExpr.sub v0 v2) (ZExpr.sub v0 v2)))
      (ZExpr.mul (ZExpr.sub v0 v3) (ZExpr.sub v0 v3)))
      (ZExpr.mul (ZExpr.sub v1 v2) (ZExpr.sub v1 v2)))
      (ZExpr.mul (ZExpr.sub v1 v3) (ZExpr.sub v1 v3)))
      (ZExpr.mul (ZExpr.sub v2 v3) (ZExpr.sub v2 v3))) rfl

theorem cauchy_schwarz_4d_le (x1 x2 x3 x4 : Int) :
    (x1 + x2 + x3 + x4) * (x1 + x2 + x3 + x4) ≤
    4 * (x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4) := by
  apply int_sub_nonneg_iff_af.mp
  rw [cauchy_schwarz_4d_gap]
  have s1 := int_sq_nonneg_af (x1 - x2)
  have s2 := int_sq_nonneg_af (x1 - x3)
  have s3 := int_sq_nonneg_af (x1 - x4)
  have s4 := int_sq_nonneg_af (x2 - x3)
  have s5 := int_sq_nonneg_af (x2 - x4)
  have s6 := int_sq_nonneg_af (x3 - x4)
  have h12 := int_add_le_add_af s1 s2
  have h123 := int_add_le_add_af h12 s3
  have h1234 := int_add_le_add_af h123 s4
  have h12345 := int_add_le_add_af h1234 s5
  have h123456 := int_add_le_add_af h12345 s6
  exact h123456

theorem cauchy_schwarz_4d_uniform_equality (u : Int) :
    4 * (u * u + u * u + u * u + u * u) = (u + u + u + u) * (u + u + u + u) :=
  zring (env1 u)
    (ZExpr.mul (ZExpr.lit 4) (ZExpr.add (ZExpr.add (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v0 v0)) (ZExpr.mul v0 v0)) (ZExpr.mul v0 v0)))
    (ZExpr.mul (ZExpr.add (ZExpr.add (ZExpr.add v0 v0) v0) v0) (ZExpr.add (ZExpr.add (ZExpr.add v0 v0) v0) v0)) rfl

theorem cauchy_schwarz_inductive_step {n s1 s2 : Int} (x : Int)
    (hn : 0 < n) (hcs : s1 * s1 ≤ n * s2) :
    (s1 + x) * (s1 + x) ≤ (n + 1) * (s2 + x * x) := by
  have hid : n * ((n + 1) * (s2 + x * x) - (s1 + x) * (s1 + x)) =
      (n + 1) * (n * s2 - s1 * s1) + (n * x - s1) * (n * x - s1) :=
    zring (env4 n s1 s2 x)
      (ZExpr.mul v0 (ZExpr.sub (ZExpr.mul (ZExpr.add v0 (ZExpr.lit 1)) (ZExpr.add v2 (ZExpr.mul v3 v3)))
                               (ZExpr.mul (ZExpr.add v1 v3) (ZExpr.add v1 v3))))
      (ZExpr.add (ZExpr.mul (ZExpr.add v0 (ZExpr.lit 1)) (ZExpr.sub (ZExpr.mul v0 v2) (ZExpr.mul v1 v1)))
                 (ZExpr.mul (ZExpr.sub (ZExpr.mul v0 v3) v1) (ZExpr.sub (ZExpr.mul v0 v3) v1))) rfl
  have hn1 : 0 ≤ n + 1 := int_le_of_lt_af (int_lt_trans_af hn (by
    have h01 : (0 : Int) < 1 := Int.NonNeg.mk 0
    have h := int_add_lt_add_left_af (c := n) h01
    rw [int_add_zero_af] at h
    exact h))
  have hrhs : 0 ≤ (n + 1) * (n * s2 - s1 * s1) + (n * x - s1) * (n * x - s1) :=
    int_add_le_add_af (int_mul_nonneg_af hn1 (int_sub_nonneg_iff_af.mpr hcs)) (int_sq_nonneg_af (n * x - s1))
  rw [← hid, ← int_mul_zero_af n] at hrhs
  exact int_sub_nonneg_iff_af.mp (int_le_of_mul_le_mul_left_af hn hrhs)

theorem cauchy_schwarz_wide_vs_narrow_witness :
    (1 + 1 + 1 + 1 : Int) = 4 + 0 + 0 + 0 ∧
    (1 * 1 + 1 * 1 + 1 * 1 + 1 * 1 : Int) < 4 * 4 + 0 * 0 + 0 * 0 + 0 * 0 :=
  ⟨rfl, Int.NonNeg.mk 11⟩

theorem betz_exact_polynomial_factorization (n d : Int) :
    betzGap n d = 4 * (3 * n - d) * (3 * n - d) * (4 * d - 3 * n) :=
  zring (env2 n d)
    (ZExpr.sub
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 16) v1) v1) v1)
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 108) v0) (ZExpr.sub v1 v0)) (ZExpr.sub v1 v0)))
    (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 4) (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1))
                          (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1))
               (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v1) (ZExpr.mul (ZExpr.lit 3) v0))) rfl

theorem betz_ceiling_extended_domain {n d : Int} (hdom : 3 * n ≤ 4 * d) :
    betzNum n d ≤ betzCeil d := by
  apply int_sub_nonneg_iff_af.mp
  change 0 ≤ betzGap n d
  rw [betz_exact_polynomial_factorization]
  have hsq : 0 ≤ (3 * n - d) * (3 * n - d) := int_sq_nonneg_af (3 * n - d)
  have h4sq : 0 ≤ 4 * ((3 * n - d) * (3 * n - d)) := int_mul_nonneg_af (Int.NonNeg.mk 4) hsq
  have hre : 4 * (3 * n - d) * (3 * n - d) * (4 * d - 3 * n) =
      (4 * ((3 * n - d) * (3 * n - d))) * (4 * d - 3 * n) :=
    zring (env2 n d)
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 4) (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1))
                            (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1))
                 (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v1) (ZExpr.mul (ZExpr.lit 3) v0)))
      (ZExpr.mul (ZExpr.mul (ZExpr.lit 4)
                            (ZExpr.mul (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1)
                                       (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1)))
                 (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v1) (ZExpr.mul (ZExpr.lit 3) v0))) rfl
  rw [hre]
  exact int_mul_nonneg_af h4sq (int_sub_nonneg_iff_af.mpr hdom)

theorem betz_ceiling_physical_domain {n d : Int} (hd : 0 < d) (hle : n ≤ d) :
    betzNum n d ≤ betzCeil d := by
  apply betz_ceiling_extended_domain
  have h3 : 3 * n ≤ 3 * d := int_mul_le_mul_of_nonneg_left_af (Int.NonNeg.mk 3) hle
  have h34 : 3 * d ≤ 4 * d := by
    apply int_sub_nonneg_iff_af.mp
    have heq : 4 * d - 3 * d = d :=
      zring (env1 d) (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v0) (ZExpr.mul (ZExpr.lit 3) v0)) v0 rfl
    rw [heq]
    exact int_le_of_lt_af hd
  exact int_le_trans_af h3 h34

theorem betz_equality_at_one_third {n d : Int} (h : 3 * n = d) :
    betzNum n d = betzCeil d := by
  have hg : betzGap n d = 0 := by
    rw [betz_exact_polynomial_factorization, ← h]
    exact zring (env1 n)
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 4) (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) (ZExpr.mul (ZExpr.lit 3) v0)))
                            (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) (ZExpr.mul (ZExpr.lit 3) v0)))
                 (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) (ZExpr.mul (ZExpr.lit 3) v0)) (ZExpr.mul (ZExpr.lit 3) v0)))
      (ZExpr.lit 0) rfl
  have hs := congrArg (fun z => z + betzNum n d) hg
  have hL : betzCeil d - betzNum n d + betzNum n d = betzCeil d :=
    zring (env2 (betzCeil d) (betzNum n d)) (ZExpr.add (ZExpr.sub v0 v1) v1) v0 rfl
  unfold betzGap at hs
  rw [hL, int_zero_add_af] at hs
  exact hs.symm

theorem betz_concrete_one_third :
    betzNum 1 3 = betzCeil 3 ∧ betzCeil 3 = 432 := ⟨rfl, rfl⟩

theorem betz_strict_suboptimal_away_from_one_third {n d : Int}
    (hd : 0 < d) (hle : n ≤ d) (hne : 3 * n ≠ d) :
    betzNum n d < betzCeil d := by
  apply int_sub_pos_iff_af.mp
  change 0 < betzGap n d
  rw [betz_exact_polynomial_factorization]
  have hdne : 3 * n - d ≠ 0 := by
    intro h0
    have hs := congrArg (fun z => z + d) h0
    have hL : 3 * n - d + d = 3 * n := zring (env2 (3 * n) d) (ZExpr.add (ZExpr.sub v0 v1) v1) v0 rfl
    rw [hL, int_zero_add_af] at hs
    exact hne hs
  have hsq : 0 < (3 * n - d) * (3 * n - d) := int_sq_pos_of_ne_zero_af hdne
  have h4sq : 0 < 4 * ((3 * n - d) * (3 * n - d)) := int_mul_pos_af (Int.NonNeg.mk 3) hsq
  have hdom : 0 < 4 * d - 3 * n := by
    have h3 : 3 * n ≤ 3 * d := int_mul_le_mul_of_nonneg_left_af (Int.NonNeg.mk 3) hle
    have h34 : 3 * d < 4 * d := by
      apply int_sub_pos_iff_af.mp
      have heq : 4 * d - 3 * d = d :=
        zring (env1 d) (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v0) (ZExpr.mul (ZExpr.lit 3) v0)) v0 rfl
      rw [heq]
      exact hd
    exact int_sub_pos_iff_af.mpr (int_lt_of_le_of_lt_af h3 h34)
  have hre : 4 * (3 * n - d) * (3 * n - d) * (4 * d - 3 * n) =
      (4 * ((3 * n - d) * (3 * n - d))) * (4 * d - 3 * n) :=
    zring (env2 n d)
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 4) (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1))
                            (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1))
                 (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v1) (ZExpr.mul (ZExpr.lit 3) v0)))
      (ZExpr.mul (ZExpr.mul (ZExpr.lit 4)
                            (ZExpr.mul (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1)
                                       (ZExpr.sub (ZExpr.mul (ZExpr.lit 3) v0) v1)))
                 (ZExpr.sub (ZExpr.mul (ZExpr.lit 4) v1) (ZExpr.mul (ZExpr.lit 3) v0))) rfl
  rw [hre]
  exact int_mul_pos_af h4sq hdom

theorem betz_unique_maximum_iff {n d : Int} (hd : 0 < d) (hle : n ≤ d) :
    betzNum n d = betzCeil d ↔ 3 * n = d := by
  constructor
  · intro heq
    cases int_lt_or_eq_or_gt_af (3 * n) d with
    | inl hlt =>
        have hstrict := betz_strict_suboptimal_away_from_one_third hd hle (int_ne_of_lt_af hlt)
        rw [heq] at hstrict
        exact False.elim (int_not_lt_self_af (betzCeil d) hstrict)
    | inr hrest =>
        cases hrest with
        | inl h3 => exact h3
        | inr hgt =>
            have hstrict := betz_strict_suboptimal_away_from_one_third hd hle (int_ne_of_gt_af hgt)
            rw [heq] at hstrict
            exact False.elim (int_not_lt_self_af (betzCeil d) hstrict)
  · exact betz_equality_at_one_third

theorem betz_zero_at_boundaries (d : Int) :
    betzNum 0 d = 0 ∧ betzNum d d = 0 := by
  constructor
  · exact zring (env1 d)
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 108) (ZExpr.lit 0)) (ZExpr.sub v0 (ZExpr.lit 0))) (ZExpr.sub v0 (ZExpr.lit 0)))
      (ZExpr.lit 0) rfl
  · exact zring (env1 d)
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 108) v0) (ZExpr.sub v0 v0)) (ZExpr.sub v0 v0))
      (ZExpr.lit 0) rfl

theorem betz_overextraction_choking_two_thirds :
    2 * betzNum 2 3 = betzCeil 3 ∧ betzNum 2 3 < betzCeil 3 :=
  ⟨rfl, Int.NonNeg.mk 215⟩

theorem betz_unphysical_domain_obstruction :
    betzGap 2 1 < 0 ∧ betzCeil 1 < betzNum 2 1 :=
  ⟨Int.NonNeg.mk 199, Int.NonNeg.mk 199⟩

/-! ## Section 4 (V4): EV Clarke-Park Orthogonal Decoupling & Regenerative Conservation (26 Theorems) -/

def clarkeZero (ia ib ic : Int) : Int := ia + ib + ic
def clarkeAlpha6 (ia ib ic : Int) : Int := 2 * ia - ib - ic
def clarkeBeta2 (ib ic : Int) : Int := ib - ic

def parkD (c s a b : Int) : Int := c * a + s * b
def parkQ (c s a b : Int) : Int := (-s) * a + c * b
def invParkA (c s d q : Int) : Int := c * d - s * q
def invParkB (c s d q : Int) : Int := s * d + c * q
def isPyth (c s r : Int) : Prop := c * c + s * s = r * r

theorem clarke_zero_seq_balanced {ia ib ic : Int} (h : ia + ib + ic = 0) :
    clarkeZero ia ib ic = 0 := h

theorem clarke_zero_seq_common_mode_shift (ia ib ic k : Int) :
    clarkeZero (ia + k) (ib + k) (ic + k) = clarkeZero ia ib ic + 3 * k :=
  zring (env4 ia ib ic k)
    (ZExpr.add (ZExpr.add (ZExpr.add v0 v3) (ZExpr.add v1 v3)) (ZExpr.add v2 v3))
    (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) (ZExpr.mul (ZExpr.lit 3) v3)) rfl

theorem clarke_alpha_common_mode_invariant (ia ib ic k : Int) :
    clarkeAlpha6 (ia + k) (ib + k) (ic + k) = clarkeAlpha6 ia ib ic :=
  zring (env4 ia ib ic k)
    (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.add v0 v3)) (ZExpr.add v1 v3)) (ZExpr.add v2 v3))
    (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2) rfl

theorem clarke_beta_common_mode_invariant (ib ic k : Int) :
    clarkeBeta2 (ib + k) (ic + k) = clarkeBeta2 ib ic :=
  zring (env3 ib ic k)
    (ZExpr.sub (ZExpr.add v0 v2) (ZExpr.add v1 v2))
    (ZExpr.sub v0 v1) rfl

theorem clarke_balanced_alpha_simplifies {ia ib ic : Int} (h : ia + ib + ic = 0) :
    clarkeAlpha6 ia ib ic = 3 * ia := by
  have hid : clarkeAlpha6 ia ib ic + (ia + ib + ic) = 3 * ia :=
    zring (env3 ia ib ic)
      (ZExpr.add (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2)
                 (ZExpr.add (ZExpr.add v0 v1) v2))
      (ZExpr.mul (ZExpr.lit 3) v0) rfl
  rw [h, int_add_zero_af] at hid
  exact hid

theorem clarke_parseval_exact_identity (ia ib ic : Int) :
    6 * (ia * ia + ib * ib + ic * ic) =
    2 * (clarkeZero ia ib ic * clarkeZero ia ib ic) +
    clarkeAlpha6 ia ib ic * clarkeAlpha6 ia ib ic +
    3 * (clarkeBeta2 ib ic * clarkeBeta2 ib ic) :=
  zring (env3 ia ib ic)
    (ZExpr.mul (ZExpr.lit 6) (ZExpr.add (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) (ZExpr.mul v2 v2)))
    (ZExpr.add
      (ZExpr.add
        (ZExpr.mul (ZExpr.lit 2) (ZExpr.mul (ZExpr.add (ZExpr.add v0 v1) v2) (ZExpr.add (ZExpr.add v0 v1) v2)))
        (ZExpr.mul (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2)
                   (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2)))
      (ZExpr.mul (ZExpr.lit 3) (ZExpr.mul (ZExpr.sub v1 v2) (ZExpr.sub v1 v2)))) rfl

theorem clarke_balanced_parseval {ia ib ic : Int} (h : ia + ib + ic = 0) :
    6 * (ia * ia + ib * ib + ic * ic) =
    clarkeAlpha6 ia ib ic * clarkeAlpha6 ia ib ic +
    3 * (clarkeBeta2 ib ic * clarkeBeta2 ib ic) := by
  have hp := clarke_parseval_exact_identity ia ib ic
  rw [clarke_zero_seq_balanced h, int_zero_mul_af, int_mul_zero_af, int_zero_add_af] at hp
  exact hp

theorem clarke_basis_orthogonality_zero_alpha :
    (1 : Int) * 2 + 1 * (-1) + 1 * (-1) = 0 := rfl

theorem clarke_basis_orthogonality_zero_beta :
    (1 : Int) * 0 + 1 * 1 + 1 * (-1) = 0 := rfl

theorem clarke_basis_orthogonality_alpha_beta :
    (2 : Int) * 0 + (-1) * 1 + (-1) * (-1) = 0 := rfl

theorem clarke_reconstruction_ia (ia ib ic : Int) :
    3 * ia = clarkeZero ia ib ic + clarkeAlpha6 ia ib ic :=
  zring (env3 ia ib ic)
    (ZExpr.mul (ZExpr.lit 3) v0)
    (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2)
               (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2)) rfl

theorem clarke_reconstruction_ib_ic (ia ib ic : Int) :
    6 * ib = 2 * clarkeZero ia ib ic - clarkeAlpha6 ia ib ic + 3 * clarkeBeta2 ib ic ∧
    6 * ic = 2 * clarkeZero ia ib ic - clarkeAlpha6 ia ib ic - 3 * clarkeBeta2 ib ic := by
  constructor
  · exact zring (env3 ia ib ic)
      (ZExpr.mul (ZExpr.lit 6) v1)
      (ZExpr.add
        (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.add (ZExpr.add v0 v1) v2))
                   (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2))
        (ZExpr.mul (ZExpr.lit 3) (ZExpr.sub v1 v2))) rfl
  · exact zring (env3 ia ib ic)
      (ZExpr.mul (ZExpr.lit 6) v2)
      (ZExpr.sub
        (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.add (ZExpr.add v0 v1) v2))
                   (ZExpr.sub (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) v0) v1) v2))
        (ZExpr.mul (ZExpr.lit 3) (ZExpr.sub v1 v2))) rfl

theorem park_norm_identity (c s a b : Int) :
    parkD c s a b * parkD c s a b + parkQ c s a b * parkQ c s a b =
    (c * c + s * s) * (a * a + b * b) :=
  zring (env4 c s a b)
    (ZExpr.add
      (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v2) (ZExpr.mul v1 v3))
                 (ZExpr.add (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)))
      (ZExpr.mul (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v2) (ZExpr.mul v0 v3))
                 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v2) (ZExpr.mul v0 v3))))
    (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1))
               (ZExpr.add (ZExpr.mul v2 v2) (ZExpr.mul v3 v3))) rfl

theorem park_pyth_norm_invariance {c s r : Int} (h : isPyth c s r) (a b : Int) :
    parkD c s a b * parkD c s a b + parkQ c s a b * parkQ c s a b =
    r * r * (a * a + b * b) := by
  rw [park_norm_identity, h]

theorem park_axes_orthogonal (c s : Int) :
    parkD c s 1 0 * parkD c s 0 1 + parkQ c s 1 0 * parkQ c s 0 1 = 0 :=
  zring (env2 c s)
    (ZExpr.add
      (ZExpr.mul (ZExpr.add (ZExpr.mul v0 (ZExpr.lit 1)) (ZExpr.mul v1 (ZExpr.lit 0)))
                 (ZExpr.add (ZExpr.mul v0 (ZExpr.lit 0)) (ZExpr.mul v1 (ZExpr.lit 1))))
      (ZExpr.mul (ZExpr.add (ZExpr.mul (ZExpr.neg v1) (ZExpr.lit 1)) (ZExpr.mul v0 (ZExpr.lit 0)))
                 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) (ZExpr.lit 0)) (ZExpr.mul v0 (ZExpr.lit 1)))))
    (ZExpr.lit 0) rfl

theorem park_inner_product_invariance (c s a1 b1 a2 b2 : Int) :
    parkD c s a1 b1 * parkD c s a2 b2 + parkQ c s a1 b1 * parkQ c s a2 b2 =
    (c * c + s * s) * (a1 * a2 + b1 * b2) :=
  zring (env6 c s a1 b1 a2 b2)
    (ZExpr.add
      (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v2) (ZExpr.mul v1 v3))
                 (ZExpr.add (ZExpr.mul v0 v4) (ZExpr.mul v1 v5)))
      (ZExpr.mul (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v2) (ZExpr.mul v0 v3))
                 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v4) (ZExpr.mul v0 v5))))
    (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1))
               (ZExpr.add (ZExpr.mul v2 v4) (ZExpr.mul v3 v5))) rfl

theorem park_orthogonal_vectors_stay_orthogonal {a1 b1 a2 b2 : Int}
    (horth : a1 * a2 + b1 * b2 = 0) (c s : Int) :
    parkD c s a1 b1 * parkD c s a2 b2 + parkQ c s a1 b1 * parkQ c s a2 b2 = 0 := by
  rw [park_inner_product_invariance, horth, int_mul_zero_af]

theorem park_synchronous_decoupling_d (c s id0 iq0 : Int) :
    parkD c s (invParkA c s id0 iq0) (invParkB c s id0 iq0) = (c * c + s * s) * id0 :=
  zring (env4 c s id0 iq0)
    (ZExpr.add
      (ZExpr.mul v0 (ZExpr.sub (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)))
      (ZExpr.mul v1 (ZExpr.add (ZExpr.mul v1 v2) (ZExpr.mul v0 v3))))
    (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) v2) rfl

theorem park_synchronous_decoupling_q (c s id0 iq0 : Int) :
    parkQ c s (invParkA c s id0 iq0) (invParkB c s id0 iq0) = (c * c + s * s) * iq0 :=
  zring (env4 c s id0 iq0)
    (ZExpr.add
      (ZExpr.mul (ZExpr.neg v1) (ZExpr.sub (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)))
      (ZExpr.mul v0 (ZExpr.add (ZExpr.mul v1 v2) (ZExpr.mul v0 v3))))
    (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) v3) rfl

theorem park_inverse_left_id (c s a b : Int) :
    invParkA c s (parkD c s a b) (parkQ c s a b) = (c * c + s * s) * a ∧
    invParkB c s (parkD c s a b) (parkQ c s a b) = (c * c + s * s) * b := by
  constructor
  · exact zring (env4 c s a b)
      (ZExpr.sub
        (ZExpr.mul v0 (ZExpr.add (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)))
        (ZExpr.mul v1 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v2) (ZExpr.mul v0 v3))))
      (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) v2) rfl
  · exact zring (env4 c s a b)
      (ZExpr.add
        (ZExpr.mul v1 (ZExpr.add (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)))
        (ZExpr.mul v0 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v2) (ZExpr.mul v0 v3))))
      (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) v3) rfl

theorem park_composition_group_law (c1 s1 c2 s2 a b : Int) :
    parkD c2 s2 (parkD c1 s1 a b) (parkQ c1 s1 a b) =
      parkD (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) a b ∧
    parkQ c2 s2 (parkD c1 s1 a b) (parkQ c1 s1 a b) =
      parkQ (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) a b := by
  constructor
  · exact zring (env6 c1 s1 c2 s2 a b)
      (ZExpr.add
        (ZExpr.mul v2 (ZExpr.add (ZExpr.mul v0 v4) (ZExpr.mul v1 v5)))
        (ZExpr.mul v3 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v4) (ZExpr.mul v0 v5))))
      (ZExpr.add
        (ZExpr.mul (ZExpr.sub (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)) v4)
        (ZExpr.mul (ZExpr.add (ZExpr.mul v1 v2) (ZExpr.mul v0 v3)) v5)) rfl
  · exact zring (env6 c1 s1 c2 s2 a b)
      (ZExpr.add
        (ZExpr.mul (ZExpr.neg v3) (ZExpr.add (ZExpr.mul v0 v4) (ZExpr.mul v1 v5)))
        (ZExpr.mul v2 (ZExpr.add (ZExpr.mul (ZExpr.neg v1) v4) (ZExpr.mul v0 v5))))
      (ZExpr.add
        (ZExpr.mul (ZExpr.neg (ZExpr.add (ZExpr.mul v1 v2) (ZExpr.mul v0 v3))) v4)
        (ZExpr.mul (ZExpr.sub (ZExpr.mul v0 v2) (ZExpr.mul v1 v3)) v5)) rfl

theorem park_cayley_pythagorean (p q : Int) :
    isPyth (p * p - q * q) (2 * p * q) (p * p + q * q) :=
  zring (env2 p q)
    (ZExpr.add
      (ZExpr.mul (ZExpr.sub (ZExpr.mul v0 v0) (ZExpr.mul v1 v1))
                 (ZExpr.sub (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)))
      (ZExpr.mul (ZExpr.mul (ZExpr.mul (ZExpr.lit 2) v0) v1)
                 (ZExpr.mul (ZExpr.mul (ZExpr.lit 2) v0) v1)))
    (ZExpr.mul (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1))
               (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1))) rfl

theorem park_desync_leakage_witness :
    isPyth 3 4 5 ∧
    parkQ 3 4 (invParkA 3 4 1 0) (invParkB 3 4 1 0) = 0 ∧
    parkQ 5 0 (invParkA 3 4 1 0) (invParkB 3 4 1 0) = 20 ∧
    parkQ 5 0 (invParkA 3 4 1 0) (invParkB 3 4 1 0) ≠ 0 := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  cases h

theorem regen_roundtrip_strictly_below_one {p1 q1 p2 q2 : Int}
    (hp1 : 0 < p1) (h1 : p1 < q1) (hp2 : 0 < p2) (h2 : p2 < q2) :
    p1 * p2 < q1 * q2 := by
  have hq2 : 0 < q2 := int_lt_trans_af hp2 h2
  have s1 : p1 * p2 < p1 * q2 := int_mul_lt_mul_of_pos_left_af hp1 h2
  have s2 : p1 * q2 < q1 * q2 := int_mul_lt_mul_of_pos_right_af hq2 h1
  exact int_lt_trans_af s1 s2

theorem regen_roundtrip_strictly_below_both_stages {p1 q1 p2 q2 : Int}
    (hp1 : 0 < p1) (h1 : p1 < q1) (hp2 : 0 < p2) (h2 : p2 < q2) :
    (p1 * p2) * q1 < p1 * (q1 * q2) ∧ (p1 * p2) * q2 < p2 * (q1 * q2) := by
  have hq1 : 0 < q1 := int_lt_trans_af hp1 h1
  have hq2 : 0 < q2 := int_lt_trans_af hp2 h2
  constructor
  · have hre1 : (p1 * p2) * q1 = (p1 * q1) * p2 :=
      zring (env3 p1 p2 q1) (ZExpr.mul (ZExpr.mul v0 v1) v2) (ZExpr.mul (ZExpr.mul v0 v2) v1) rfl
    have hre2 : p1 * (q1 * q2) = (p1 * q1) * q2 :=
      zring (env3 p1 q1 q2) (ZExpr.mul v0 (ZExpr.mul v1 v2)) (ZExpr.mul (ZExpr.mul v0 v1) v2) rfl
    rw [hre1, hre2]
    exact int_mul_lt_mul_of_pos_left_af (int_mul_pos_af hp1 hq1) h2
  · have hre1 : (p1 * p2) * q2 = (p2 * q2) * p1 :=
      zring (env3 p1 p2 q2) (ZExpr.mul (ZExpr.mul v0 v1) v2) (ZExpr.mul (ZExpr.mul v1 v2) v0) rfl
    have hre2 : p2 * (q1 * q2) = (p2 * q2) * q1 :=
      zring (env3 p2 q1 q2) (ZExpr.mul v0 (ZExpr.mul v1 v2)) (ZExpr.mul (ZExpr.mul v0 v2) v1) rfl
    rw [hre1, hre2]
    exact int_mul_lt_mul_of_pos_left_af (int_mul_pos_af hp2 hq2) h1

theorem regen_lossless_obstruction {p1 q1 p2 q2 : Int}
    (hp1 : 0 < p1) (h1 : p1 < q1) (hp2 : 0 < p2) (h2 : p2 ≤ q2) :
    p1 * p2 ≠ q1 * q2 := by
  have hq2 : 0 < q2 := int_lt_of_lt_of_le_af hp2 h2
  have s1 : p1 * p2 ≤ p1 * q2 := int_mul_le_mul_of_nonneg_left_af (int_le_of_lt_af hp1) h2
  have s2 : p1 * q2 < q1 * q2 := int_mul_lt_mul_of_pos_right_af hq2 h1
  exact int_ne_of_lt_af (int_lt_of_le_of_lt_af s1 s2)

/-! ## Section 5 (V5+V6): Naval Coaxial Torque, Cavitation Floor, Submarine Metacentric Stability & Synthesis (26 Theorems) -/

def netTorque (t1 t2 : Int) : Int := t1 + t2

def cavMargin (pInf pV rho vSq sigmaC : Int) : Int :=
  2 * (pInf - pV) - sigmaC * rho * vSq

def h2 (x0 x1 : Int) : Int × Int := (x0 + x1, x0 - x1)

def h4 (x0 x1 x2 x3 : Int) : Int × Int × Int × Int :=
  (x0 + x1 + x2 + x3, x0 - x1 + x2 - x3, x0 + x1 - x2 - x3, x0 - x1 - x2 + x3)

def buoyNet (rho g vol weight : Int) : Int := rho * g * vol - weight

def metacentricGM (bm bg : Int) : Int := bm - bg

def rightingStiffness (weight bm bg : Int) : Int := weight * metacentricGM bm bg

theorem coaxial_counter_rotating_zero_torque (t : Int) :
    netTorque t (-t) = 0 := int_add_neg_self_af t

theorem coaxial_balanced_iff (t1 t2 : Int) :
    netTorque t1 t2 = 0 ↔ t2 = -t1 := by
  constructor
  · intro h
    have hs := congrArg (fun z => (-t1) + z) h
    have hL : (-t1) + (t1 + t2) = t2 :=
      zring (env2 t1 t2) (ZExpr.add (ZExpr.neg v0) (ZExpr.add v0 v1)) v1 rfl
    unfold netTorque at hs
    rw [hL, int_add_zero_af] at hs
    exact hs
  · intro h
    rw [h]
    exact coaxial_counter_rotating_zero_torque t1

theorem coaxial_corotating_doubles_swirl {t : Int} (ht : 0 < t) :
    netTorque t t = 2 * t ∧ 0 < netTorque t t := by
  have heq : netTorque t t = 2 * t :=
    zring (env1 t) (ZExpr.add v0 v0) (ZExpr.mul (ZExpr.lit 2) v0) rfl
  refine ⟨heq, ?_⟩
  rw [heq]
  exact int_mul_pos_af (Int.NonNeg.mk 1) ht

theorem coaxial_power_additive_under_zero_net_torque (t w : Int) :
    netTorque t (-t) = 0 ∧ t * w + (-t) * (-w) = 2 * (t * w) := by
  refine ⟨coaxial_counter_rotating_zero_torque t, ?_⟩
  exact zring (env2 t w)
    (ZExpr.add (ZExpr.mul v0 v1) (ZExpr.mul (ZExpr.neg v0) (ZExpr.neg v1)))
    (ZExpr.mul (ZExpr.lit 2) (ZExpr.mul v0 v1)) rfl

theorem cavitation_safe_iff (pInf pV rho vSq sigmaC : Int) :
    0 ≤ cavMargin pInf pV rho vSq sigmaC ↔ sigmaC * rho * vSq ≤ 2 * (pInf - pV) :=
  int_sub_nonneg_iff_af

theorem cavitation_inception_iff (pInf pV rho vSq sigmaC : Int) :
    cavMargin pInf pV rho vSq sigmaC < 0 ↔ 2 * (pInf - pV) < sigmaC * rho * vSq := by
  constructor
  · intro h
    have hneg := int_neg_pos_of_neg_af h
    have heq : -(cavMargin pInf pV rho vSq sigmaC) = sigmaC * rho * vSq - 2 * (pInf - pV) :=
      zring (env5 pInf pV rho vSq sigmaC)
        (ZExpr.neg (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v1))
                              (ZExpr.mul (ZExpr.mul v4 v2) v3)))
        (ZExpr.sub (ZExpr.mul (ZExpr.mul v4 v2) v3)
                   (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v1))) rfl
    rw [heq] at hneg
    exact int_sub_pos_iff_af.mp hneg
  · intro h
    have hpos := int_sub_pos_iff_af.mpr h
    have heq : sigmaC * rho * vSq - 2 * (pInf - pV) = 0 - cavMargin pInf pV rho vSq sigmaC :=
      zring (env5 pInf pV rho vSq sigmaC)
        (ZExpr.sub (ZExpr.mul (ZExpr.mul v4 v2) v3)
                   (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v1)))
        (ZExpr.sub (ZExpr.lit 0)
                   (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v1))
                              (ZExpr.mul (ZExpr.mul v4 v2) v3))) rfl
    rw [heq] at hpos
    exact int_sub_pos_iff_af.mp hpos

theorem cavitation_monotone_in_ambient_pressure {p1 p2 pV rho vSq sigmaC : Int}
    (h : p1 < p2) :
    cavMargin p1 pV rho vSq sigmaC < cavMargin p2 pV rho vSq sigmaC := by
  apply int_sub_pos_iff_af.mp
  have hdiff : cavMargin p2 pV rho vSq sigmaC - cavMargin p1 pV rho vSq sigmaC = 2 * (p2 - p1) :=
    zring (env6 p1 p2 pV rho vSq sigmaC)
      (ZExpr.sub
        (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v1 v2)) (ZExpr.mul (ZExpr.mul v5 v3) v4))
        (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v2)) (ZExpr.mul (ZExpr.mul v5 v3) v4)))
      (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v1 v0)) rfl
  rw [hdiff]
  exact int_mul_pos_af (Int.NonNeg.mk 1) (int_sub_pos_iff_af.mpr h)

theorem cavitation_antitone_in_peak_velocity_sq {pInf pV rho vSq1 vSq2 sigmaC : Int}
    (hrho : 0 < rho) (hsig : 0 < sigmaC) (hv : vSq2 < vSq1) :
    cavMargin pInf pV rho vSq1 sigmaC < cavMargin pInf pV rho vSq2 sigmaC := by
  apply int_sub_pos_iff_af.mp
  have hdiff : cavMargin pInf pV rho vSq2 sigmaC - cavMargin pInf pV rho vSq1 sigmaC =
      (sigmaC * rho) * (vSq1 - vSq2) :=
    zring (env6 pInf pV rho vSq1 vSq2 sigmaC)
      (ZExpr.sub
        (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v1)) (ZExpr.mul (ZExpr.mul v5 v2) v4))
        (ZExpr.sub (ZExpr.mul (ZExpr.lit 2) (ZExpr.sub v0 v1)) (ZExpr.mul (ZExpr.mul v5 v2) v3)))
      (ZExpr.mul (ZExpr.mul v5 v2) (ZExpr.sub v3 v4)) rfl
  rw [hdiff]
  exact int_mul_pos_af (int_mul_pos_af hsig hrho) (int_sub_pos_iff_af.mpr hv)

theorem cavitation_inception_witness :
    cavMargin 10 2 1 20 1 = -4 ∧ cavMargin 10 2 1 20 1 < 0 :=
  ⟨rfl, Int.NonNeg.mk 3⟩

theorem hadamard2_norm_conservation (x0 x1 : Int) :
    (h2 x0 x1).1 * (h2 x0 x1).1 + (h2 x0 x1).2 * (h2 x0 x1).2 =
    2 * (x0 * x0 + x1 * x1) :=
  zring (env2 x0 x1)
    (ZExpr.add (ZExpr.mul (ZExpr.add v0 v1) (ZExpr.add v0 v1))
               (ZExpr.mul (ZExpr.sub v0 v1) (ZExpr.sub v0 v1)))
    (ZExpr.mul (ZExpr.lit 2) (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1))) rfl

theorem hadamard4_norm_conservation (x0 x1 x2 x3 : Int) :
    (h4 x0 x1 x2 x3).1 * (h4 x0 x1 x2 x3).1 +
    (h4 x0 x1 x2 x3).2.1 * (h4 x0 x1 x2 x3).2.1 +
    (h4 x0 x1 x2 x3).2.2.1 * (h4 x0 x1 x2 x3).2.2.1 +
    (h4 x0 x1 x2 x3).2.2.2 * (h4 x0 x1 x2 x3).2.2.2 =
    4 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) :=
  zring (env4 x0 x1 x2 x3)
    (ZExpr.add (ZExpr.add (ZExpr.add
      (ZExpr.mul (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3) (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3))
      (ZExpr.mul (ZExpr.sub (ZExpr.add (ZExpr.sub v0 v1) v2) v3) (ZExpr.sub (ZExpr.add (ZExpr.sub v0 v1) v2) v3)))
      (ZExpr.mul (ZExpr.sub (ZExpr.sub (ZExpr.add v0 v1) v2) v3) (ZExpr.sub (ZExpr.sub (ZExpr.add v0 v1) v2) v3)))
      (ZExpr.mul (ZExpr.add (ZExpr.sub (ZExpr.sub v0 v1) v2) v3) (ZExpr.add (ZExpr.sub (ZExpr.sub v0 v1) v2) v3)))
    (ZExpr.mul (ZExpr.lit 4)
      (ZExpr.add (ZExpr.add (ZExpr.add (ZExpr.mul v0 v0) (ZExpr.mul v1 v1)) (ZExpr.mul v2 v2)) (ZExpr.mul v3 v3))) rfl

theorem hadamard4_single_spike_equalization (a : Int) :
    h4 a 0 0 0 = (a, a, a, a) := by
  unfold h4
  have h1 : a + 0 + 0 + 0 = a :=
    zring (env1 a) (ZExpr.add (ZExpr.add (ZExpr.add v0 (ZExpr.lit 0)) (ZExpr.lit 0)) (ZExpr.lit 0)) v0 rfl
  have h2e : a - 0 + 0 - 0 = a :=
    zring (env1 a) (ZExpr.sub (ZExpr.add (ZExpr.sub v0 (ZExpr.lit 0)) (ZExpr.lit 0)) (ZExpr.lit 0)) v0 rfl
  have h3 : a + 0 - 0 - 0 = a :=
    zring (env1 a) (ZExpr.sub (ZExpr.sub (ZExpr.add v0 (ZExpr.lit 0)) (ZExpr.lit 0)) (ZExpr.lit 0)) v0 rfl
  have h4e : a - 0 - 0 + 0 = a :=
    zring (env1 a) (ZExpr.add (ZExpr.sub (ZExpr.sub v0 (ZExpr.lit 0)) (ZExpr.lit 0)) (ZExpr.lit 0)) v0 rfl
  rw [h1, h2e, h3, h4e]

theorem hadamard4_shroud_cures_cavitation :
    cavMargin 9 2 1 16 1 < 0 ∧ 0 < cavMargin 9 2 1 4 1 :=
  ⟨Int.NonNeg.mk 1, Int.NonNeg.mk 9⟩

theorem hadamard4_involution (x0 x1 x2 x3 : Int) :
    h4 (h4 x0 x1 x2 x3).1 (h4 x0 x1 x2 x3).2.1 (h4 x0 x1 x2 x3).2.2.1 (h4 x0 x1 x2 x3).2.2.2 =
    (4 * x0, 4 * x1, 4 * x2, 4 * x3) := by
  unfold h4
  have e0 : (x0 + x1 + x2 + x3) + (x0 - x1 + x2 - x3) + (x0 + x1 - x2 - x3) + (x0 - x1 - x2 + x3) = 4 * x0 :=
    zring (env4 x0 x1 x2 x3)
      (ZExpr.add (ZExpr.add (ZExpr.add
        (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3)
        (ZExpr.sub (ZExpr.add (ZExpr.sub v0 v1) v2) v3))
        (ZExpr.sub (ZExpr.sub (ZExpr.add v0 v1) v2) v3))
        (ZExpr.add (ZExpr.sub (ZExpr.sub v0 v1) v2) v3))
      (ZExpr.mul (ZExpr.lit 4) v0) rfl
  have e1 : (x0 + x1 + x2 + x3) - (x0 - x1 + x2 - x3) + (x0 + x1 - x2 - x3) - (x0 - x1 - x2 + x3) = 4 * x1 :=
    zring (env4 x0 x1 x2 x3)
      (ZExpr.sub (ZExpr.add (ZExpr.sub
        (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3)
        (ZExpr.sub (ZExpr.add (ZExpr.sub v0 v1) v2) v3))
        (ZExpr.sub (ZExpr.sub (ZExpr.add v0 v1) v2) v3))
        (ZExpr.add (ZExpr.sub (ZExpr.sub v0 v1) v2) v3))
      (ZExpr.mul (ZExpr.lit 4) v1) rfl
  have e2 : (x0 + x1 + x2 + x3) + (x0 - x1 + x2 - x3) - (x0 + x1 - x2 - x3) - (x0 - x1 - x2 + x3) = 4 * x2 :=
    zring (env4 x0 x1 x2 x3)
      (ZExpr.sub (ZExpr.sub (ZExpr.add
        (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3)
        (ZExpr.sub (ZExpr.add (ZExpr.sub v0 v1) v2) v3))
        (ZExpr.sub (ZExpr.sub (ZExpr.add v0 v1) v2) v3))
        (ZExpr.add (ZExpr.sub (ZExpr.sub v0 v1) v2) v3))
      (ZExpr.mul (ZExpr.lit 4) v2) rfl
  have e3 : (x0 + x1 + x2 + x3) - (x0 - x1 + x2 - x3) - (x0 + x1 - x2 - x3) + (x0 - x1 - x2 + x3) = 4 * x3 :=
    zring (env4 x0 x1 x2 x3)
      (ZExpr.add (ZExpr.sub (ZExpr.sub
        (ZExpr.add (ZExpr.add (ZExpr.add v0 v1) v2) v3)
        (ZExpr.sub (ZExpr.add (ZExpr.sub v0 v1) v2) v3))
        (ZExpr.sub (ZExpr.sub (ZExpr.add v0 v1) v2) v3))
        (ZExpr.add (ZExpr.sub (ZExpr.sub v0 v1) v2) v3))
      (ZExpr.mul (ZExpr.lit 4) v3) rfl
  rw [e0, e1, e2, e3]

theorem neutral_buoyancy_iff (rho g vol weight : Int) :
    buoyNet rho g vol weight = 0 ↔ rho * g * vol = weight := by
  constructor
  · intro h
    have hs := congrArg (fun z => z + weight) h
    have hL : rho * g * vol - weight + weight = rho * g * vol :=
      zring (env2 (rho * g * vol) weight) (ZExpr.add (ZExpr.sub v0 v1) v1) v0 rfl
    unfold buoyNet at hs
    rw [hL, int_zero_add_af] at hs
    exact hs
  · intro h
    unfold buoyNet
    rw [h, Int.sub_eq_add_neg, int_add_neg_self_af]

theorem buoyancy_positive_ascent {rho g vol weight : Int}
    (h : weight < rho * g * vol) : 0 < buoyNet rho g vol weight :=
  int_sub_pos_iff_af.mpr h

theorem buoyancy_negative_descent {rho g vol weight : Int}
    (h : rho * g * vol < weight) : buoyNet rho g vol weight < 0 := by
  apply int_sub_pos_iff_af.mp
  have heq : 0 - buoyNet rho g vol weight = weight - rho * g * vol :=
    zring (env2 (rho * g * vol) weight)
      (ZExpr.sub (ZExpr.lit 0) (ZExpr.sub v0 v1))
      (ZExpr.sub v1 v0) rfl
  rw [heq]
  exact int_sub_pos_iff_af.mpr h

theorem metacentric_gm_pos_iff (bm bg : Int) :
    0 < metacentricGM bm bg ↔ bg < bm :=
  int_sub_pos_iff_af

theorem metacentric_restoring_stiffness_pos {weight bm bg : Int}
    (hw : 0 < weight) (hgm : bg < bm) :
    0 < rightingStiffness weight bm bg :=
  int_mul_pos_af hw (int_sub_pos_iff_af.mpr hgm)

theorem metacentric_lyapunov_potential_pos {weight bm bg theta : Int}
    (hw : 0 < weight) (hgm : bg < bm) (hth : theta ≠ 0) :
    0 < rightingStiffness weight bm bg * (theta * theta) :=
  int_mul_pos_af (metacentric_restoring_stiffness_pos hw hgm) (int_sq_pos_of_ne_zero_af hth)

theorem metacentric_lowering_cg_improves_stability {weight bm bg1 bg2 : Int}
    (hw : 0 < weight) (hlow : bg2 < bg1) :
    metacentricGM bm bg1 < metacentricGM bm bg2 ∧
    rightingStiffness weight bm bg1 < rightingStiffness weight bm bg2 := by
  have hgm : metacentricGM bm bg1 < metacentricGM bm bg2 := by
    apply int_sub_pos_iff_af.mp
    have heq : metacentricGM bm bg2 - metacentricGM bm bg1 = bg1 - bg2 :=
      zring (env3 bm bg1 bg2)
        (ZExpr.sub (ZExpr.sub v0 v2) (ZExpr.sub v0 v1))
        (ZExpr.sub v1 v2) rfl
    rw [heq]
    exact int_sub_pos_iff_af.mpr hlow
  exact ⟨hgm, int_mul_lt_mul_of_pos_left_af hw hgm⟩

theorem metacentric_waterplane_monotone {bm1 bm2 bg : Int} (h : bm1 < bm2) :
    metacentricGM bm1 bg < metacentricGM bm2 bg := by
  apply int_sub_pos_iff_af.mp
  have heq : metacentricGM bm2 bg - metacentricGM bm1 bg = bm2 - bm1 :=
    zring (env3 bm1 bm2 bg)
      (ZExpr.sub (ZExpr.sub v1 v2) (ZExpr.sub v0 v2))
      (ZExpr.sub v1 v0) rfl
  rw [heq]
  exact int_sub_pos_iff_af.mpr h

theorem metacentric_neutral_roll_boundary (weight bm : Int) :
    rightingStiffness weight bm bm = 0 :=
  zring (env2 weight bm)
    (ZExpr.mul v0 (ZExpr.sub v1 v1)) (ZExpr.lit 0) rfl

theorem metacentric_top_heavy_capsizing_obstruction {weight bm bg : Int}
    (hw : 0 < weight) (htop : bm < bg) :
    rightingStiffness weight bm bg < 0 := by
  apply int_sub_pos_iff_af.mp
  have heq : 0 - rightingStiffness weight bm bg = weight * (bg - bm) :=
    zring (env3 weight bm bg)
      (ZExpr.sub (ZExpr.lit 0) (ZExpr.mul v0 (ZExpr.sub v1 v2)))
      (ZExpr.mul v0 (ZExpr.sub v2 v1)) rfl
  rw [heq]
  exact int_mul_pos_af hw (int_sub_pos_iff_af.mpr htop)

theorem metacentric_capsizing_concrete_witness :
    rightingStiffness 10 3 5 = -20 ∧
    rightingStiffness 10 3 5 < 0 ∧
    rightingStiffness 10 3 1 = 20 ∧
    0 < rightingStiffness 10 3 1 :=
  ⟨rfl, Int.NonNeg.mk 19, rfl, Int.NonNeg.mk 19⟩

theorem vehicle_propulsion_v1_to_v6_grand_synthesis :
    routhStable 1 6 11 (plantA3 8) ∧
    ¬ routhStable 1 6 11 (plantA3 12) ∧
    sumPhasors i6Primary = (0, 0) ∧
    sumPhasors i6Secondary = (0, 0) ∧
    sumPhasors i4Secondary ≠ (0, 0) ∧
    betzNum 1 3 = betzCeil 3 ∧
    isPyth 3 4 5 ∧
    netTorque 7 (-7) = 0 ∧
    cavMargin 9 2 1 16 1 < 0 ∧
    0 < cavMargin 9 2 1 4 1 ∧
    rightingStiffness 10 3 5 < 0 ∧
    0 < rightingStiffness 10 3 1 :=
  ⟨plant_p1_damped_witness_k8, plant_p1_hunting_witness_k12,
   inline6_primary_force_zero, inline6_secondary_force_zero,
   inline4_secondary_k2_obstruction.2, betz_concrete_one_third.1,
   rfl, coaxial_counter_rotating_zero_torque 7,
   hadamard4_shroud_cures_cavitation.1, hadamard4_shroud_cures_cavitation.2,
   metacentric_capsizing_concrete_witness.2.1, metacentric_capsizing_concrete_witness.2.2.2⟩

end VehicleOperators
