/-
SPDX-License-Identifier: Apache-2.0
Ground0ParaOptic: Clean-room Pure-Init Lean 4.36.0 formalization of
parameterized optics / lenses Para(Optic), exact-step gradient-descent lenses
gd_alpha, multi-agent selection relations with Nash laxator (S_M boxtimes),
and the PC-WSC benign-nullspace ParaLens invariance bridge.

Mathematical definitions formalized from first principles (Capucci, Gavranovic,
Hedges, Rischel, arXiv:2105.06332; zero external dependencies, zero axioms).
-/

namespace Ground0ParaOptic

/-! ## Section 1: Pure-Init Exact Arithmetic (Nat, Int via ZDiff, Exact QPair) -/

theorem nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_right_cancel {a b c : Nat} (h : a + c = b + c) : a = b := by
  induction c with
  | zero =>
      rw [Nat.add_zero, Nat.add_zero] at h
      exact h
  | succ c ih =>
      rw [Nat.add_succ, Nat.add_succ] at h
      exact ih (Nat.succ.inj h)

theorem nat_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact nat_add_right_cancel h

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  induction c with
  | zero =>
      rw [Nat.add_zero, Nat.add_zero] at h
      exact h
  | succ c ih =>
      rw [Nat.add_succ, Nat.add_succ] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_le_add_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_mul_le_mul_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

theorem nat_add_mid_swap (a b c : Nat) : a + (b + c) = b + (a + c) := by
  rw [← Nat.add_assoc a b c, Nat.add_comm a b, Nat.add_assoc b a c]

theorem nat_add_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), nat_add_mid_swap b c d, ← Nat.add_assoc a c (b + d)]

theorem nat_lt_or_ge (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.zero_lt_succ b)
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_lt_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_mul_eq_zero_elim {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
      cases b with
      | zero => exact Or.inr rfl
      | succ b =>
          rw [Nat.mul_succ, Nat.add_succ] at h
          exact False.elim (Nat.noConfusion h)

theorem nat_mul_pos_right_cancel {a b c : Nat} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_mul] at h
      cases nat_mul_eq_zero_elim h.symm with
      | inl hb => exact hb.symm
      | inr hc0 =>
          rw [hc0] at hc
          exact False.elim (Nat.not_lt_zero 0 hc)
  | succ a ih =>
      cases b with
      | zero =>
          rw [Nat.zero_mul] at h
          cases nat_mul_eq_zero_elim h with
          | inl ha => exact False.elim (Nat.noConfusion ha)
          | inr hc0 =>
              rw [hc0] at hc
              exact False.elim (Nat.not_lt_zero 0 hc)
      | succ b =>
          rw [Nat.succ_mul, Nat.succ_mul] at h
          exact congrArg Nat.succ (ih (nat_add_right_cancel h))

/-- Difference-pair representation `p - n` for axiom-free `Int` ring and order proofs. -/
def ZDiff (p n : Nat) : Int := Int.subNatNat p n

theorem zdiff_zero_right (p : Nat) : ZDiff p 0 = Int.ofNat p := by
  unfold ZDiff Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem zdiff_zero_left_succ (n : Nat) : ZDiff 0 (n + 1) = Int.negSucc n := by
  unfold ZDiff Int.subNatNat
  rw [Nat.sub_zero]

theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  unfold ZDiff Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem zdiff_cancel_right (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
      rw [Nat.add_succ, Nat.add_succ, zdiff_succ_succ]
      exact ih

theorem zdiff_add_nat_right (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  have h := zdiff_cancel_right k 0 n
  rw [Nat.zero_add, Nat.add_comm k n] at h
  rw [h, zdiff_zero_right]

theorem zdiff_add_nat_left (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  have h := zdiff_cancel_right 0 (k + 1) p
  rw [Nat.zero_add, Nat.add_comm (k + 1) p] at h
  rw [h, zdiff_zero_left_succ]

theorem zdiff_split (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ ZDiff p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ ZDiff p n = Int.negSucc k) := by
  cases nat_lt_or_ge p n with
  | inl hlt =>
      refine Or.inr ⟨n - (p + 1), ?_, ?_⟩
      · have h := nat_add_sub_of_le hlt
        rw [Nat.add_assoc p 1 (n - (p + 1)), Nat.add_comm 1 (n - (p + 1))] at h
        exact h.symm
      · have h := nat_add_sub_of_le hlt
        rw [Nat.add_assoc p 1 (n - (p + 1)), Nat.add_comm 1 (n - (p + 1))] at h
        have h2 := zdiff_add_nat_left p (n - (p + 1))
        rw [h] at h2
        exact h2
  | inr hge =>
      refine Or.inl ⟨p - n, (nat_add_sub_of_le hge).symm, ?_⟩
      have h := nat_add_sub_of_le hge
      have h2 := zdiff_add_nat_right (p - n) n
      rw [h] at h2
      exact h2

theorem zdiff_repr (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_zero_right p).symm⟩
  | negSucc n => exact ⟨0, n + 1, (zdiff_zero_left_succ n).symm⟩

theorem zdiff_eq_of_cross {p1 n1 p2 n2 : Nat} (h : p1 + n2 = p2 + n1) :
    ZDiff p1 n1 = ZDiff p2 n2 := by
  cases zdiff_split p1 n1 with
  | inl s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2]
          rw [hs1.1, hs2.1] at h
          have he : k1 = k2 := by
            apply nat_add_left_cancel (c := n1 + n2)
            rw [Nat.add_assoc n1 n2 k1, Nat.add_comm n2 k1, ← Nat.add_assoc n1 k1 n2,
                Nat.add_assoc n1 n2 k2, Nat.add_comm n1 (n2 + k2)]
            exact h
          rw [he]
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.1, hs2.1] at h
          have h0 : (n1 + p2) + (k1 + k2 + 1) = (n1 + p2) + 0 := by
            rw [Nat.add_zero]
            have hl : (n1 + k1) + (p2 + (k2 + 1)) = (n1 + p2) + (k1 + k2 + 1) := by
              rw [nat_add_four_swap n1 k1 p2 (k2 + 1), ← Nat.add_assoc k1 k2 1]
            rw [← hl, Nat.add_comm n1 p2]
            exact h
          have hz := nat_add_left_cancel h0
          exact False.elim (Nat.noConfusion hz)
  | inr s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.1, hs2.1] at h
          have h0 : (p1 + n2) + 0 = (p1 + n2) + (k2 + k1 + 1) := by
            rw [Nat.add_zero]
            have hr : (n2 + k2) + (p1 + (k1 + 1)) = (p1 + n2) + (k2 + k1 + 1) := by
              rw [nat_add_four_swap n2 k2 p1 (k1 + 1), Nat.add_comm n2 p1, ← Nat.add_assoc k2 k1 1]
            rw [← hr]
            exact h
          have hz := nat_add_left_cancel h0
          exact False.elim (Nat.noConfusion hz)
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2]
          rw [hs1.1, hs2.1] at h
          have he : k2 = k1 := by
            apply nat_add_left_cancel (c := p1 + p2)
            have hl : p1 + (p2 + (k2 + 1)) = (p1 + p2) + k2 + 1 := by
              rw [← Nat.add_assoc p1 p2 (k2 + 1), ← Nat.add_assoc (p1 + p2) k2 1]
            have hr : p2 + (p1 + (k1 + 1)) = (p1 + p2) + k1 + 1 := by
              rw [← Nat.add_assoc p2 p1 (k1 + 1), Nat.add_comm p2 p1, ← Nat.add_assoc (p1 + p2) k1 1]
            rw [hl, hr] at h
            exact Nat.succ.inj h
          rw [he]

theorem zdiff_cross_of_eq {p1 n1 p2 n2 : Nat} (h : ZDiff p1 n1 = ZDiff p2 n2) :
    p1 + n2 = p2 + n1 := by
  cases zdiff_split p1 n1 with
  | inl s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2] at h
          have hk := Int.ofNat.inj h
          rw [hs1.1, hs2.1, hk, Nat.add_assoc n1 k2 n2, Nat.add_comm k2 n2,
              ← Nat.add_assoc n1 n2 k2, Nat.add_comm n1 n2, Nat.add_assoc n2 n1 k2,
              Nat.add_comm n1 k2, ← Nat.add_assoc n2 k2 n1]
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2] at h
          exact False.elim (Int.noConfusion h)
  | inr s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2] at h
          exact False.elim (Int.noConfusion h)
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2] at h
          have hk := Int.negSucc.inj h
          rw [hs1.1, hs2.1, hk, ← Nat.add_assoc p1 p2 (k2 + 1),
              ← Nat.add_assoc p2 p1 (k2 + 1), Nat.add_comm p1 p2]

theorem int_negOfNat_eq_zdiff (k : Nat) : Int.negOfNat k = ZDiff 0 k := by
  cases k with
  | zero =>
      rw [zdiff_zero_right]
      rfl
  | succ k =>
      rw [zdiff_zero_left_succ]
      rfl

theorem zdiff_neg (p n : Nat) : -(ZDiff p n) = ZDiff n p := by
  cases zdiff_split p n with
  | inl s =>
      cases s with | intro k hs =>
      rw [hs.2, hs.1]
      change Int.negOfNat k = ZDiff n (n + k)
      rw [int_negOfNat_eq_zdiff]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, Nat.add_comm n k]
  | inr s =>
      cases s with | intro k hs =>
      rw [hs.2, hs.1]
      change Int.ofNat (k + 1) = ZDiff (p + (k + 1)) p
      rw [zdiff_add_nat_right]

theorem zdiff_add (p1 n1 p2 n2 : Nat) :
    ZDiff p1 n1 + ZDiff p2 n2 = ZDiff (p1 + p2) (n1 + n2) := by
  cases zdiff_split p1 n1 with
  | inl s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change Int.ofNat (k1 + k2) = ZDiff ((n1 + k1) + (n2 + k2)) (n1 + n2)
          rw [nat_add_four_swap n1 k1 n2 k2, zdiff_add_nat_right]
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change ZDiff k1 (k2 + 1) = ZDiff ((n1 + k1) + p2) (n1 + (p2 + (k2 + 1)))
          apply zdiff_eq_of_cross
          rw [Nat.add_comm k1 (n1 + (p2 + (k2 + 1))), ← Nat.add_assoc n1 p2 (k2 + 1),
              Nat.add_assoc (n1 + p2) (k2 + 1) k1, Nat.add_comm (k2 + 1) k1,
              ← Nat.add_assoc (n1 + p2) k1 (k2 + 1),
              Nat.add_assoc n1 p2 k1, Nat.add_comm p2 k1, ← Nat.add_assoc n1 k1 p2]
  | inr s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change ZDiff k2 (k1 + 1) = ZDiff (p1 + (n2 + k2)) ((p1 + (k1 + 1)) + n2)
          apply zdiff_eq_of_cross
          rw [Nat.add_comm k2 ((p1 + (k1 + 1)) + n2), Nat.add_assoc p1 (k1 + 1) n2,
              Nat.add_comm (k1 + 1) n2, ← Nat.add_assoc p1 n2 (k1 + 1),
              Nat.add_assoc (p1 + n2) (k1 + 1) k2, Nat.add_comm (k1 + 1) k2,
              ← Nat.add_assoc (p1 + n2) k2 (k1 + 1), Nat.add_assoc p1 n2 k2]
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change Int.negSucc (k1 + k2 + 1) = ZDiff (p1 + p2) ((p1 + (k1 + 1)) + (p2 + (k2 + 1)))
          rw [nat_add_four_swap p1 (k1 + 1) p2 (k2 + 1)]
          have hk : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
            rw [Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1), ← Nat.add_assoc k1 (k2 + 1) 1,
                ← Nat.add_assoc k1 k2 1]
          rw [hk, zdiff_add_nat_left]

theorem zdiff_sub (p1 n1 p2 n2 : Nat) :
    ZDiff p1 n1 - ZDiff p2 n2 = ZDiff (p1 + n2) (n1 + p2) := by
  rw [Int.sub_eq_add_neg, zdiff_neg, zdiff_add]

theorem zdiff_mul_nat_pos_pos (n1 k1 n2 k2 : Nat) :
    k1 * k2 + ((n1 + k1) * n2 + n1 * (n2 + k2)) =
      ((n1 + k1) * (n2 + k2) + n1 * n2) + 0 := by
  rw [Nat.add_zero, nat_add_mul n1 k1 n2, Nat.mul_add n1 n2 k2,
      nat_add_mul n1 k1 (n2 + k2), Nat.mul_add n1 n2 k2, Nat.mul_add k1 n2 k2]
  have hl : k1 * k2 + ((n1 * n2 + k1 * n2) + (n1 * n2 + n1 * k2)) =
      (n1 * n2 + n1 * n2) + (n1 * k2 + (k1 * n2 + k1 * k2)) := by
    rw [nat_add_four_swap (n1 * n2) (k1 * n2) (n1 * n2) (n1 * k2),
        Nat.add_comm (k1 * k2), Nat.add_assoc (n1 * n2 + n1 * n2),
        Nat.add_assoc (k1 * n2) (n1 * k2) (k1 * k2),
        Nat.add_comm (k1 * n2) (n1 * k2 + k1 * k2),
        Nat.add_assoc (n1 * k2) (k1 * k2) (k1 * n2),
        Nat.add_comm (k1 * k2) (k1 * n2)]
  have hr : ((n1 * n2 + n1 * k2) + (k1 * n2 + k1 * k2)) + n1 * n2 =
      (n1 * n2 + n1 * n2) + (n1 * k2 + (k1 * n2 + k1 * k2)) := by
    rw [Nat.add_assoc (n1 * n2 + n1 * k2), Nat.add_comm (k1 * n2 + k1 * k2) (n1 * n2),
        ← Nat.add_assoc (n1 * n2 + n1 * k2) (n1 * n2),
        Nat.add_assoc (n1 * n2) (n1 * k2) (n1 * n2), Nat.add_comm (n1 * k2) (n1 * n2),
        ← Nat.add_assoc (n1 * n2) (n1 * n2) (n1 * k2),
        Nat.add_assoc (n1 * n2 + n1 * n2) (n1 * k2) (k1 * n2 + k1 * k2)]
  rw [hl, hr]

theorem zdiff_mul_nat_pos_neg (n1 k1 p2 k2 : Nat) :
    0 + ((n1 + k1) * (p2 + k2) + n1 * p2) =
      ((n1 + k1) * p2 + n1 * (p2 + k2)) + k1 * k2 := by
  rw [Nat.zero_add, nat_add_mul n1 k1 (p2 + k2), Nat.mul_add n1 p2 k2, Nat.mul_add k1 p2 k2,
      nat_add_mul n1 k1 p2]
  have hl : ((n1 * p2 + n1 * k2) + (k1 * p2 + k1 * k2)) + n1 * p2 =
      (n1 * p2 + n1 * p2) + (n1 * k2 + (k1 * p2 + k1 * k2)) := by
    rw [Nat.add_assoc (n1 * p2 + n1 * k2), Nat.add_comm (k1 * p2 + k1 * k2) (n1 * p2),
        ← Nat.add_assoc (n1 * p2 + n1 * k2) (n1 * p2),
        Nat.add_assoc (n1 * p2) (n1 * k2) (n1 * p2), Nat.add_comm (n1 * k2) (n1 * p2),
        ← Nat.add_assoc (n1 * p2) (n1 * p2) (n1 * k2),
        Nat.add_assoc (n1 * p2 + n1 * p2) (n1 * k2) (k1 * p2 + k1 * k2)]
  have hr : ((n1 * p2 + k1 * p2) + (n1 * p2 + n1 * k2)) + k1 * k2 =
      (n1 * p2 + n1 * p2) + (n1 * k2 + (k1 * p2 + k1 * k2)) := by
    rw [nat_add_four_swap (n1 * p2) (k1 * p2) (n1 * p2) (n1 * k2),
        Nat.add_assoc (n1 * p2 + n1 * p2), Nat.add_assoc (k1 * p2) (n1 * k2) (k1 * k2),
        Nat.add_comm (k1 * p2) (n1 * k2 + k1 * k2),
        Nat.add_assoc (n1 * k2) (k1 * k2) (k1 * p2),
        Nat.add_comm (k1 * k2) (k1 * p2)]
  rw [hl, hr]

theorem zdiff_mul (p1 n1 p2 n2 : Nat) :
    ZDiff p1 n1 * ZDiff p2 n2 = ZDiff (p1 * p2 + n1 * n2) (p1 * n2 + n1 * p2) := by
  cases zdiff_split p1 n1 with
  | inl s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change Int.ofNat (k1 * k2) =
            ZDiff ((n1 + k1) * (n2 + k2) + n1 * n2) ((n1 + k1) * n2 + n1 * (n2 + k2))
          rw [← zdiff_zero_right]
          exact zdiff_eq_of_cross (zdiff_mul_nat_pos_pos n1 k1 n2 k2)
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change Int.negOfNat (k1 * (k2 + 1)) =
            ZDiff ((n1 + k1) * p2 + n1 * (p2 + (k2 + 1))) ((n1 + k1) * (p2 + (k2 + 1)) + n1 * p2)
          rw [int_negOfNat_eq_zdiff]
          exact zdiff_eq_of_cross (zdiff_mul_nat_pos_neg n1 k1 p2 (k2 + 1))
  | inr s1 =>
      cases s1 with | intro k1 hs1 =>
      cases zdiff_split p2 n2 with
      | inl s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change Int.negOfNat ((k1 + 1) * k2) =
            ZDiff (p1 * (n2 + k2) + (p1 + (k1 + 1)) * n2) (p1 * n2 + (p1 + (k1 + 1)) * (n2 + k2))
          rw [int_negOfNat_eq_zdiff, Nat.mul_comm (k1 + 1) k2]
          have h := zdiff_mul_nat_pos_neg n2 k2 p1 (k1 + 1)
          rw [Nat.mul_comm (n2 + k2) (p1 + (k1 + 1)), Nat.mul_comm n2 p1,
              Nat.mul_comm (n2 + k2) p1, Nat.mul_comm n2 (p1 + (k1 + 1)),
              Nat.add_comm ((p1 + (k1 + 1)) * (n2 + k2)) (p1 * n2),
              Nat.add_comm (p1 * (n2 + k2)) ((p1 + (k1 + 1)) * n2)] at h
          rw [Nat.add_comm (p1 * (n2 + k2)) ((p1 + (k1 + 1)) * n2)]
          exact zdiff_eq_of_cross h
      | inr s2 =>
          cases s2 with | intro k2 hs2 =>
          rw [hs1.2, hs2.2, hs1.1, hs2.1]
          change Int.ofNat ((k1 + 1) * (k2 + 1)) =
            ZDiff (p1 * p2 + (p1 + (k1 + 1)) * (p2 + (k2 + 1)))
              (p1 * (p2 + (k2 + 1)) + (p1 + (k1 + 1)) * p2)
          rw [← zdiff_zero_right]
          have h := zdiff_mul_nat_pos_pos p1 (k1 + 1) p2 (k2 + 1)
          rw [Nat.add_comm ((p1 + (k1 + 1)) * p2) (p1 * (p2 + (k2 + 1))),
              Nat.add_comm ((p1 + (k1 + 1)) * (p2 + (k2 + 1))) (p1 * p2)] at h
          exact zdiff_eq_of_cross h

theorem zdiff_nonneg_iff (p n : Nat) : (ZDiff p n).NonNeg ↔ n ≤ p := by
  constructor
  · intro h
    cases zdiff_split p n with
    | inl s =>
        cases s with | intro k hs =>
        rw [hs.1]
        exact Nat.le_add_right n k
    | inr s =>
        cases s with | intro k hs =>
        rw [hs.2] at h
        cases h
  · intro h
    cases zdiff_split p n with
    | inl s =>
        cases s with | intro k hs =>
        rw [hs.2]
        exact Int.NonNeg.mk k
    | inr s =>
        cases s with | intro k hs =>
        rw [hs.1] at h
        have hlt : p < p + (k + 1) := by
          rw [Nat.add_succ]
          exact Nat.succ_le_succ (Nat.le_add_right p k)
        exact False.elim (Nat.not_lt_of_ge h hlt)

theorem zdiff_le_iff (p1 n1 p2 n2 : Nat) :
    ZDiff p1 n1 ≤ ZDiff p2 n2 ↔ p1 + n2 ≤ p2 + n1 := by
  constructor
  · intro h
    change (ZDiff p2 n2 - ZDiff p1 n1).NonNeg at h
    rw [zdiff_sub] at h
    have hle := (zdiff_nonneg_iff (p2 + n1) (n2 + p1)).mp h
    rw [Nat.add_comm n2 p1] at hle
    exact hle
  · intro h
    change (ZDiff p2 n2 - ZDiff p1 n1).NonNeg
    rw [zdiff_sub]
    apply (zdiff_nonneg_iff (p2 + n1) (n2 + p1)).mpr
    rw [Nat.add_comm n2 p1]
    exact h

/-! ### Core Axiom-Free Int Ring and Order Lemmas -/

theorem zadd_comm (a b : Int) : a + b = b + a := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  rw [e1, e2, zdiff_add, zdiff_add, Nat.add_comm p1 p2, Nat.add_comm n1 n2]

theorem zadd_assoc (a b c : Int) : (a + b) + c = a + (b + c) := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  cases zdiff_repr c with | intro p3 h3 => cases h3 with | intro n3 e3 =>
  rw [e1, e2, e3, zdiff_add, zdiff_add, zdiff_add, zdiff_add,
      Nat.add_assoc p1 p2 p3, Nat.add_assoc n1 n2 n3]

theorem zadd_zero (a : Int) : a + 0 = a := by
  cases zdiff_repr a with | intro p h => cases h with | intro n e =>
  have hz : (0 : Int) = ZDiff 0 0 := (zdiff_zero_right 0).symm
  rw [e, hz, zdiff_add, Nat.add_zero, Nat.add_zero]

theorem zzero_add (a : Int) : 0 + a = a := by
  rw [zadd_comm, zadd_zero]

theorem zadd_neg_cancel (a : Int) : a + (-a) = 0 := by
  cases zdiff_repr a with | intro p h => cases h with | intro n e =>
  have hz : (0 : Int) = ZDiff 0 0 := (zdiff_zero_right 0).symm
  rw [e, zdiff_neg, zdiff_add, hz]
  apply zdiff_eq_of_cross
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem zsub_self (a : Int) : a - a = 0 := by
  rw [Int.sub_eq_add_neg, zadd_neg_cancel]

theorem zsub_zero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]
  change a + 0 = a
  exact zadd_zero a

theorem zneg_add (a b : Int) : -(a + b) = -a + -b := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  rw [e1, e2, zdiff_add, zdiff_neg, zdiff_neg, zdiff_neg, zdiff_add]

theorem zneg_neg (a : Int) : -(-a) = a := by
  cases zdiff_repr a with | intro p h => cases h with | intro n e =>
  rw [e, zdiff_neg, zdiff_neg]

theorem zmul_comm (a b : Int) : a * b = b * a := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  rw [e1, e2, zdiff_mul, zdiff_mul, Nat.mul_comm p1 p2, Nat.mul_comm n1 n2,
      Nat.mul_comm p1 n2, Nat.mul_comm n1 p2, Nat.add_comm (n2 * p1) (p2 * n1)]

theorem zmul_zero (a : Int) : a * 0 = 0 := by
  cases zdiff_repr a with | intro p h => cases h with | intro n e =>
  have hz : (0 : Int) = ZDiff 0 0 := (zdiff_zero_right 0).symm
  rw [e, hz, zdiff_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem zzero_mul (a : Int) : 0 * a = 0 := by
  rw [zmul_comm, zmul_zero]

theorem zmul_one (a : Int) : a * 1 = a := by
  cases zdiff_repr a with | intro p h => cases h with | intro n e =>
  have ho : (1 : Int) = ZDiff 1 0 := (zdiff_zero_right 1).symm
  rw [e, ho, zdiff_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero, Nat.zero_add]

theorem zone_mul (a : Int) : 1 * a = a := by
  rw [zmul_comm, zmul_one]

theorem zsub_eq (a b : Int) : a - b = a + -b := Int.sub_eq_add_neg

theorem zmul_add (a b c : Int) : a * (b + c) = a * b + a * c := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  cases zdiff_repr c with | intro p3 h3 => cases h3 with | intro n3 e3 =>
  rw [e1, e2, e3, zdiff_add, zdiff_mul, zdiff_mul, zdiff_mul, zdiff_add,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_add_four_swap (p1 * p2) (p1 * p3) (n1 * n2) (n1 * n3),
      nat_add_four_swap (p1 * n2) (p1 * n3) (n1 * p2) (n1 * p3)]

theorem zadd_mul (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [zmul_comm, zmul_add, zmul_comm c a, zmul_comm c b]

theorem zmul_neg (a b : Int) : a * (-b) = -(a * b) := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  rw [e1, e2, zdiff_neg, zdiff_mul, zdiff_mul, zdiff_neg]

theorem zneg_mul (a b : Int) : (-a) * b = -(a * b) := by
  rw [zmul_comm, zmul_neg, zmul_comm]

theorem zmul_sub (a b c : Int) : a * (b - c) = a * b - a * c := by
  rw [Int.sub_eq_add_neg, zmul_add, zmul_neg, ← Int.sub_eq_add_neg]

theorem zsub_mul (a b c : Int) : (a - b) * c = a * c - b * c := by
  rw [zmul_comm, zmul_sub, zmul_comm c a, zmul_comm c b]

theorem zmul_assoc (a b c : Int) : (a * b) * c = a * (b * c) := by
  cases zdiff_repr a with | intro p1 h1 => cases h1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 h2 => cases h2 with | intro n2 e2 =>
  cases zdiff_repr c with | intro p3 h3 => cases h3 with | intro n3 e3 =>
  rw [e1, e2, e3, zdiff_mul, zdiff_mul, zdiff_mul, zdiff_mul]
  rw [nat_add_mul, nat_add_mul, nat_add_mul, nat_add_mul,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc p1 p2 p3, nat_mul_assoc n1 n2 p3, nat_mul_assoc p1 n2 n3, nat_mul_assoc n1 p2 n3,
      nat_mul_assoc p1 p2 n3, nat_mul_assoc n1 n2 n3, nat_mul_assoc p1 n2 p3, nat_mul_assoc n1 p2 p3]
  rw [nat_add_four_swap (p1 * (p2 * p3)) (n1 * (n2 * p3)) (p1 * (n2 * n3)) (n1 * (p2 * n3)),
      Nat.add_comm (n1 * (n2 * p3)) (n1 * (p2 * n3))]
  rw [nat_add_four_swap (p1 * (p2 * n3)) (n1 * (n2 * n3)) (p1 * (n2 * p3)) (n1 * (p2 * p3)),
      Nat.add_comm (n1 * (n2 * n3)) (n1 * (p2 * p3))]

theorem zle_refl (a : Int) : a ≤ a := by
  change (a - a).NonNeg
  rw [zsub_self]
  exact Int.NonNeg.mk 0

theorem zle_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases zdiff_repr a with | intro p1 e1 => cases e1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 e2 => cases e2 with | intro n2 e2 =>
  cases zdiff_repr c with | intro p3 e3 => cases e3 with | intro n3 e3 =>
  rw [e1, e2] at h1
  rw [e2, e3] at h2
  rw [e1, e3]
  apply (zdiff_le_iff p1 n1 p3 n3).mpr
  have l1 : p1 + n2 ≤ p2 + n1 := (zdiff_le_iff p1 n1 p2 n2).mp h1
  have l2 : p2 + n3 ≤ p3 + n2 := (zdiff_le_iff p2 n2 p3 n3).mp h2
  have lsum : (p1 + n2) + (p2 + n3) ≤ (p2 + n1) + (p3 + n2) := nat_le_add_both l1 l2
  apply nat_le_of_add_le_add_right (c := p2 + n2)
  have lhs : (p1 + n3) + (p2 + n2) = (p1 + n2) + (p2 + n3) := by
    rw [nat_add_four_swap p1 n3 p2 n2, nat_add_four_swap p1 n2 p2 n3, Nat.add_comm n3 n2]
  have rhs : (p3 + n1) + (p2 + n2) = (p2 + n1) + (p3 + n2) := by
    rw [nat_add_four_swap p3 n1 p2 n2, nat_add_four_swap p2 n1 p3 n2, Nat.add_comm p3 p2]
  rw [lhs, rhs]
  exact lsum

theorem zle_add_right {a b : Int} (c : Int) (h : a ≤ b) : a + c ≤ b + c := by
  cases zdiff_repr a with | intro p1 e1 => cases e1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 e2 => cases e2 with | intro n2 e2 =>
  cases zdiff_repr c with | intro p3 e3 => cases e3 with | intro n3 e3 =>
  rw [e1, e2] at h
  rw [e1, e2, e3, zdiff_add, zdiff_add]
  apply (zdiff_le_iff (p1 + p3) (n1 + n3) (p2 + p3) (n2 + n3)).mpr
  have l1 : p1 + n2 ≤ p2 + n1 := (zdiff_le_iff p1 n1 p2 n2).mp h
  rw [nat_add_four_swap p1 p3 n2 n3, nat_add_four_swap p2 p3 n1 n3]
  exact Nat.add_le_add_right l1 (p3 + n3)

theorem zle_of_add_le_add_right {a b c : Int} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := zle_add_right (-c) h
  rw [zadd_assoc, zadd_assoc, zadd_neg_cancel, zadd_zero, zadd_zero] at h1
  exact h1

theorem znonneg_exists_ofNat {x : Int} (h : x.NonNeg) : ∃ k : Nat, x = Int.ofNat k := by
  cases x with
  | ofNat k => exact ⟨k, rfl⟩
  | negSucc _ => cases h

theorem zmul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  change (c - 0).NonNeg at hc
  rw [zsub_zero] at hc
  cases znonneg_exists_ofNat hc with | intro k hk =>
  change (b - a).NonNeg at h
  cases znonneg_exists_ofNat h with | intro d hd =>
  change (c * b - c * a).NonNeg
  rw [← zmul_sub, hk, hd]
  exact Int.NonNeg.mk (k * d)

theorem zsq_nonneg (a : Int) : 0 ≤ a * a := by
  cases a with
  | ofNat k =>
      change (Int.ofNat (k * k) - 0).NonNeg
      rw [zsub_zero]
      exact Int.NonNeg.mk (k * k)
  | negSucc k =>
      change (Int.ofNat ((k + 1) * (k + 1)) - 0).NonNeg
      rw [zsub_zero]
      exact Int.NonNeg.mk ((k + 1) * (k + 1))

theorem zsq_pos_of_ne_zero {a : Int} (h : a ≠ 0) : 1 ≤ a * a := by
  cases a with
  | ofNat k =>
      cases k with
      | zero => exact False.elim (h rfl)
      | succ k =>
          change (Int.ofNat ((k + 1) * (k + 1)) - Int.ofNat 1).NonNeg
          have h1 : Int.ofNat ((k + 1) * (k + 1)) - Int.ofNat 1 =
              ZDiff ((k + 1) * (k + 1)) 1 := by
            rw [← zdiff_zero_right, ← zdiff_zero_right, zdiff_sub, Nat.add_zero, Nat.zero_add]
          rw [h1]
          apply (zdiff_nonneg_iff ((k + 1) * (k + 1)) 1).mpr
          rw [Nat.mul_succ, Nat.add_succ]
          exact Nat.succ_le_succ (Nat.zero_le _)
  | negSucc k =>
      change (Int.ofNat ((k + 1) * (k + 1)) - Int.ofNat 1).NonNeg
      have h1 : Int.ofNat ((k + 1) * (k + 1)) - Int.ofNat 1 =
          ZDiff ((k + 1) * (k + 1)) 1 := by
        rw [← zdiff_zero_right, ← zdiff_zero_right, zdiff_sub, Nat.add_zero, Nat.zero_add]
      rw [h1]
      apply (zdiff_nonneg_iff ((k + 1) * (k + 1)) 1).mpr
      rw [Nat.mul_succ, Nat.add_succ]
      exact Nat.succ_le_succ (Nat.zero_le _)

theorem zmul_ne_zero {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  cases a with
  | ofNat k =>
      cases k with
      | zero => exact False.elim (ha rfl)
      | succ k =>
          cases b with
          | ofNat m =>
              cases m with
              | zero => exact False.elim (hb rfl)
              | succ m =>
                  intro h
                  have hm := Int.ofNat.inj h
                  rw [Nat.mul_succ, Nat.add_succ] at hm
                  exact Nat.noConfusion hm
          | negSucc m =>
              intro h
              have hm : Int.negOfNat ((k + 1) * (m + 1)) = Int.ofNat 0 := h
              rw [Nat.mul_succ, Nat.add_succ] at hm
              exact Int.noConfusion hm
  | negSucc k =>
      cases b with
      | ofNat m =>
          cases m with
          | zero => exact False.elim (hb rfl)
          | succ m =>
              intro h
              have hm : Int.negOfNat ((k + 1) * (m + 1)) = Int.ofNat 0 := h
              rw [Nat.mul_succ, Nat.add_succ] at hm
              exact Int.noConfusion hm
      | negSucc m =>
          intro h
          have hm := Int.ofNat.inj h
          rw [Nat.mul_succ, Nat.add_succ] at hm
          exact Nat.noConfusion hm

/-- Exact rational numbers `num / den` with positive natural denominator `den > 0`. -/
structure QPair where
  num : Int
  den : Nat
  hden : 0 < den

def qEq (a b : QPair) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

def qAdd (a b : QPair) : QPair :=
  { num := a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
    den := a.den * b.den
    hden := Nat.mul_pos a.hden b.hden }

def qNeg (a : QPair) : QPair :=
  { num := -a.num, den := a.den, hden := a.hden }

def qSub (a b : QPair) : QPair := qAdd a (qNeg b)

def qMul (a b : QPair) : QPair :=
  { num := a.num * b.num
    den := a.den * b.den
    hden := Nat.mul_pos a.hden b.hden }

def qZero : QPair := { num := 0, den := 1, hden := Nat.zero_lt_succ 0 }

def qOne : QPair := { num := 1, den := 1, hden := Nat.zero_lt_succ 0 }

theorem qEq_refl (a : QPair) : qEq a a := rfl

theorem qEq_symm {a b : QPair} (h : qEq a b) : qEq b a := h.symm

theorem int_ofNat_mul (m n : Nat) :
    Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem zmul_pos_right_cancel {a b : Int} {c : Nat} (hc : 0 < c)
    (h : a * Int.ofNat c = b * Int.ofNat c) : a = b := by
  cases zdiff_repr a with | intro p1 e1 => cases e1 with | intro n1 e1 =>
  cases zdiff_repr b with | intro p2 e2 => cases e2 with | intro n2 e2 =>
  have hc' : Int.ofNat c = ZDiff c 0 := (zdiff_zero_right c).symm
  rw [e1, e2, hc', zdiff_mul, zdiff_mul, Nat.mul_zero, Nat.mul_zero,
      Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.add_zero,
      Nat.zero_add, Nat.zero_add] at h
  have hcr := zdiff_cross_of_eq h
  rw [← nat_add_mul p1 n2 c, ← nat_add_mul p2 n1 c] at hcr
  have heq := nat_mul_pos_right_cancel hc hcr
  rw [e1, e2]
  exact zdiff_eq_of_cross heq

theorem qEq_trans {a b c : QPair} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at h1 h2 ⊢
  apply zmul_pos_right_cancel (c := b.den) b.hden
  rw [zmul_assoc, zmul_comm (Int.ofNat c.den) (Int.ofNat b.den), ← zmul_assoc,
      h1, zmul_assoc, zmul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← zmul_assoc,
      h2, zmul_assoc, zmul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← zmul_assoc]

theorem qAdd_comm (a b : QPair) : qEq (qAdd a b) (qAdd b a) := by
  change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
    (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
  rw [zadd_comm (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den), Nat.mul_comm b.den a.den]

theorem qMul_comm (a b : QPair) : qEq (qMul a b) (qMul b a) := by
  change (a.num * b.num) * Int.ofNat (b.den * a.den) =
    (b.num * a.num) * Int.ofNat (a.den * b.den)
  rw [zmul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem qAdd_zero_right (a : QPair) : qEq (qAdd a qZero) a := by
  change (a.num * 1 + 0 * Int.ofNat a.den) * Int.ofNat a.den =
    a.num * Int.ofNat (a.den * 1)
  rw [zmul_one, zzero_mul, zadd_zero, Nat.mul_one]

theorem qMul_zero_right (a : QPair) : qEq (qMul a qZero) qZero := by
  change (a.num * 0) * Int.ofNat 1 = 0 * Int.ofNat (a.den * 1)
  rw [zmul_zero, zzero_mul, zzero_mul]

theorem qMul_one_right (a : QPair) : qEq (qMul a qOne) a := by
  change (a.num * 1) * Int.ofNat a.den = a.num * Int.ofNat (a.den * 1)
  rw [zmul_one, Nat.mul_one]

/-! ## Section 2: Exact Integer Vectors, Matrices, Hadamard Mask, and Nullspace Projector -/

abbrev Vec (n : Nat) := Fin n → Int

abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def vZero (n : Nat) : Vec n := fun _ => 0

def vAdd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i

def vNeg {n : Nat} (u : Vec n) : Vec n := fun i => -(u i)

def vSub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i

def vScale {n : Nat} (c : Int) (u : Vec n) : Vec n := fun i => c * u i

def vHadamard {n : Nat} (u v : Vec n) : Vec n := fun i => u i * v i

def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def vDot {n : Nat} (u v : Vec n) : Int := finSum n (fun i => u i * v i)

def vNormSq {n : Nat} (u : Vec n) : Int := vDot u u

def matAdd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j

def matSub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j

def matScale {m n : Nat} (c : Int) (A : Mat m n) : Mat m n := fun i j => c * A i j

def matHadamard {m n : Nat} (M Δ : Mat m n) : Mat m n := fun i j => M i j * Δ i j

def matZero (m n : Nat) : Mat m n := fun _ _ => 0

def matVec {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m := fun i => vDot (A i) x

def matVecT {m n : Nat} (A : Mat m n) (y : Vec m) : Vec n :=
  fun j => vDot (fun i => A i j) y

def outerProd {m n : Nat} (y : Vec m) (x : Vec n) : Mat m n := fun i j => y i * x j

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold finSum
      rw [ih, zadd_zero]

theorem finSum_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold finSum
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc),
          h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold finSum
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rw [zadd_assoc (finSum n (fun i => f i.castSucc)),
          ← zadd_assoc (finSum n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
          zadd_comm (finSum n (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
          zadd_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← zadd_assoc]

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold finSum
      rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
      change (finSum n (fun i => f i.castSucc) - finSum n (fun i => g i.castSucc)) +
        (f ⟨n, Nat.lt_succ_self n⟩ - g ⟨n, Nat.lt_succ_self n⟩) =
        (finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩) -
        (finSum n (fun i => g i.castSucc) + g ⟨n, Nat.lt_succ_self n⟩)
      rw [zsub_eq, zsub_eq, zsub_eq, zneg_add]
      rw [zadd_assoc (finSum n (fun i => f i.castSucc)),
          ← zadd_assoc (-(finSum n (fun i => g i.castSucc))) (f ⟨n, Nat.lt_succ_self n⟩),
          zadd_comm (-(finSum n (fun i => g i.castSucc))) (f ⟨n, Nat.lt_succ_self n⟩),
          zadd_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← zadd_assoc]

theorem finSum_scale {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
      unfold finSum
      rw [zmul_zero]
  | succ n ih =>
      unfold finSum
      rw [ih (fun i => f i.castSucc), zmul_add]

theorem finSum_nonneg {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact zle_refl 0
  | succ n ih =>
      unfold finSum
      have h1 : 0 ≤ finSum n (fun i => f i.castSucc) :=
        ih (fun i => f i.castSucc) (fun i => h i.castSucc)
      have h2 : 0 ≤ f ⟨n, Nat.lt_succ_self n⟩ := h ⟨n, Nat.lt_succ_self n⟩
      have hstep := zle_add_right (f ⟨n, Nat.lt_succ_self n⟩) h1
      rw [zzero_add] at hstep
      exact zle_trans h2 hstep

theorem vDot_comm {n : Nat} (u v : Vec n) : vDot u v = vDot v u := by
  unfold vDot
  exact finSum_congr _ _ (fun i => zmul_comm (u i) (v i))

theorem vDot_zero_left {n : Nat} (v : Vec n) : vDot (vZero n) v = 0 := by
  unfold vDot vZero
  rw [finSum_congr _ (fun _ => 0) (fun i => zzero_mul (v i)), finSum_zero]

theorem vDot_zero_right {n : Nat} (u : Vec n) : vDot u (vZero n) = 0 := by
  rw [vDot_comm, vDot_zero_left]

theorem vDot_add_left {n : Nat} (u v w : Vec n) :
    vDot (vAdd u v) w = vDot u w + vDot v w := by
  unfold vDot vAdd
  rw [finSum_congr _ (fun i => u i * w i + v i * w i) (fun i => zadd_mul (u i) (v i) (w i)),
      finSum_add]

theorem vDot_sub_left {n : Nat} (u v w : Vec n) :
    vDot (vSub u v) w = vDot u w - vDot v w := by
  unfold vDot vSub
  rw [finSum_congr _ (fun i => u i * w i - v i * w i) (fun i => zsub_mul (u i) (v i) (w i)),
      finSum_sub]

theorem vDot_scale_left {n : Nat} (c : Int) (u v : Vec n) :
    vDot (vScale c u) v = c * vDot u v := by
  unfold vDot vScale
  rw [finSum_congr _ (fun i => c * (u i * v i)) (fun i => zmul_assoc c (u i) (v i)),
      finSum_scale]

theorem vDot_scale_right {n : Nat} (c : Int) (u v : Vec n) :
    vDot u (vScale c v) = c * vDot u v := by
  rw [vDot_comm, vDot_scale_left, vDot_comm]

theorem vNormSq_nonneg {n : Nat} (u : Vec n) : 0 ≤ vNormSq u := by
  unfold vNormSq vDot
  exact finSum_nonneg _ (fun i => zsq_nonneg (u i))

theorem finSum_ge_term {n : Nat} (f : Fin n → Int) (h : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ finSum n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      unfold finSum
      cases nat_lt_or_ge j.val n with
      | inl hlt =>
          have hsub := ih (fun i => f i.castSucc) (fun i => h i.castSucc) ⟨j.val, hlt⟩
          have hcast : (⟨j.val, hlt⟩ : Fin n).castSucc = j := Fin.ext rfl
          rw [hcast] at hsub
          have hlast := h ⟨n, Nat.lt_succ_self n⟩
          have hadd := zle_add_right (f ⟨n, Nat.lt_succ_self n⟩) hsub
          have hadd0 := zle_add_right (f j) hlast
          rw [zzero_add, zadd_comm (f ⟨n, Nat.lt_succ_self n⟩) (f j)] at hadd0
          exact zle_trans hadd0 hadd
      | inr hge =>
          have hj : j = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ j.isLt) hge)
          rw [hj]
          have hpre := finSum_nonneg (fun i : Fin n => f i.castSucc) (fun i => h i.castSucc)
          have hadd := zle_add_right (f ⟨n, Nat.lt_succ_self n⟩) hpre
          rw [zzero_add] at hadd
          exact hadd

theorem vNormSq_pos_of_ne_zero {n : Nat} (u : Vec n) (j : Fin n) (hj : u j ≠ 0) :
    1 ≤ vNormSq u := by
  unfold vNormSq vDot
  exact zle_trans (zsq_pos_of_ne_zero hj)
    (finSum_ge_term (fun i => u i * u i) (fun i => zsq_nonneg (u i)) j)

theorem matVec_add {m n : Nat} (A B : Mat m n) (x : Vec n) (i : Fin m) :
    matVec (matAdd A B) x i = matVec A x i + matVec B x i := by
  unfold matVec matAdd
  exact vDot_add_left (A i) (B i) x

theorem matVec_zero {m n : Nat} (x : Vec n) (i : Fin m) :
    matVec (matZero m n) x i = 0 := by
  unfold matVec matZero
  exact vDot_zero_left x

/-- Exact integer orthogonal nullspace projector onto `g^⊥` without division:
`intNullProj g v = ||g||^2 * v - (v · g) * g`. -/
def intNullProj {n : Nat} (g v : Vec n) : Vec n :=
  vSub (vScale (vNormSq g) v) (vScale (vDot v g) g)

/-- Row-wise exact integer nullspace projector on matrices `Mat m n`. -/
def matNullProj {m n : Nat} (g : Vec n) (Δ : Mat m n) : Mat m n :=
  fun i => intNullProj g (Δ i)

theorem intNullProj_orth {n : Nat} (g v : Vec n) :
    vDot (intNullProj g v) g = 0 := by
  unfold intNullProj
  rw [vDot_sub_left, vDot_scale_left, vDot_scale_left]
  unfold vNormSq
  rw [zmul_comm (vDot g g) (vDot v g), zsub_self]

theorem intNullProj_preserves_orth {n : Nat} (g h v : Vec n) (hgh : vDot g h = 0)
    (hvh : vDot v h = 0) : vDot (intNullProj g v) h = 0 := by
  unfold intNullProj
  rw [vDot_sub_left, vDot_scale_left, vDot_scale_left, hvh, hgh, zmul_zero, zmul_zero, zsub_self]

theorem intNullProj_idempotent_scaled {n : Nat} (g v : Vec n) (j : Fin n) :
    intNullProj g (intNullProj g v) j = vNormSq g * intNullProj g v j := by
  change vNormSq g * intNullProj g v j - vDot (intNullProj g v) g * g j =
    vNormSq g * intNullProj g v j
  rw [intNullProj_orth g v, zzero_mul, zsub_zero]

theorem matNullProj_vec_zero {m n : Nat} (g : Vec n) (Δ : Mat m n) (i : Fin m) :
    matVec (matNullProj g Δ) g i = 0 := by
  unfold matVec matNullProj
  exact intNullProj_orth g (Δ i)

theorem matNullProj_add {m n : Nat} (g : Vec n) (A B : Mat m n) (i : Fin m) (j : Fin n) :
    matNullProj g (matAdd A B) i j = matNullProj g A i j + matNullProj g B i j := by
  change vNormSq g * (A i j + B i j) - vDot (vAdd (A i) (B i)) g * g j =
    (vNormSq g * A i j - vDot (A i) g * g j) + (vNormSq g * B i j - vDot (B i) g * g j)
  rw [vDot_add_left (A i) (B i) g, zmul_add, zadd_mul,
      Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, zneg_add]
  rw [zadd_assoc (vNormSq g * A i j),
      ← zadd_assoc (vNormSq g * B i j) (-(vDot (A i) g * g j)),
      zadd_comm (vNormSq g * B i j) (-(vDot (A i) g * g j)),
      zadd_assoc (-(vDot (A i) g * g j)), ← zadd_assoc]

theorem matNullProj_scale {m n : Nat} (g : Vec n) (c : Int) (A : Mat m n)
    (i : Fin m) (j : Fin n) :
    matNullProj g (matScale c A) i j = c * matNullProj g A i j := by
  change vNormSq g * (c * A i j) - vDot (vScale c (A i)) g * g j =
    c * (vNormSq g * A i j - vDot (A i) g * g j)
  rw [vDot_scale_left, zmul_sub, ← zmul_assoc (vNormSq g) c (A i j), zmul_comm (vNormSq g) c,
      zmul_assoc c (vNormSq g) (A i j), zmul_assoc c (vDot (A i) g) (g j)]

/-! ## Section 3: Concrete Optics and Parameterized Lenses Para(Optic) -/

/-- Concrete tambourine/coend representative of an optic with residual channel `M`. -/
structure Optic (M A A' B B' : Type) where
  fwd : A → M × B
  bwd : M × B' → A'

def Optic.id (A A' : Type) : Optic Unit A A' A A' where
  fwd := fun a => ((), a)
  bwd := fun (_, a') => a'

def Optic.comp {M1 M2 A A' B B' C C' : Type}
    (f : Optic M1 A A' B B') (g : Optic M2 B B' C C') :
    Optic (M1 × M2) A A' C C' where
  fwd := fun a =>
    let (m1, b) := f.fwd a
    let (m2, c) := g.fwd b
    ((m1, m2), c)
  bwd := fun ((m1, m2), c') =>
    f.bwd (m1, g.bwd (m2, c'))

/-- Residual-channel reparametrization (coend sliding relation in `Optic`). -/
def Optic.reparam {M N A A' B B' : Type} (r : M → N)
    (fwdM : A → M × B) (bwdN : N × B' → A') : Optic N A A' B B' where
  fwd := fun a => let (m, b) := fwdM a; (r m, b)
  bwd := bwdN

def Optic.coendSlide {M N A A' B B' : Type} (r : M → N)
    (fwdM : A → M × B) (bwdN : N × B' → A') : Optic M A A' B B' where
  fwd := fwdM
  bwd := fun (m, b') => bwdN (r m, b')

theorem optic_coend_slide_roundtrip {M N A A' B B' : Type} (r : M → N)
    (fwdM : A → M × B) (bwdN : N × B' → A') (a : A) (b' : B') :
    (Optic.reparam r fwdM bwdN).bwd ((Optic.reparam r fwdM bwdN).fwd a |>.1, b') =
      (Optic.coendSlide r fwdM bwdN).bwd ((Optic.coendSlide r fwdM bwdN).fwd a |>.1, b') :=
  rfl

theorem optic_comp_id_left_fwd {M A A' B B' : Type} (f : Optic M A A' B B') (a : A) :
    ((Optic.comp (Optic.id A A') f).fwd a).2 = (f.fwd a).2 := rfl

theorem optic_comp_id_left_bwd {M A A' B B' : Type} (f : Optic M A A' B B')
    (m : M) (b' : B') :
    (Optic.comp (Optic.id A A') f).bwd (((), m), b') = f.bwd (m, b') := rfl

theorem optic_comp_id_right_fwd {M A A' B B' : Type} (f : Optic M A A' B B') (a : A) :
    ((Optic.comp f (Optic.id B B')).fwd a).2 = (f.fwd a).2 := rfl

theorem optic_comp_id_right_bwd {M A A' B B' : Type} (f : Optic M A A' B B')
    (m : M) (b' : B') :
    (Optic.comp f (Optic.id B B')).bwd ((m, ()), b') = f.bwd (m, b') := rfl

theorem optic_comp_assoc_fwd {M1 M2 M3 A A' B B' C C' D D' : Type}
    (f : Optic M1 A A' B B') (g : Optic M2 B B' C C') (h : Optic M3 C C' D D') (a : A) :
    ((Optic.comp (Optic.comp f g) h).fwd a).2 =
      ((Optic.comp f (Optic.comp g h)).fwd a).2 := rfl

theorem optic_comp_assoc_bwd {M1 M2 M3 A A' B B' C C' D D' : Type}
    (f : Optic M1 A A' B B') (g : Optic M2 B B' C C') (h : Optic M3 C C' D D')
    (m1 : M1) (m2 : M2) (m3 : M3) (d' : D') :
    (Optic.comp (Optic.comp f g) h).bwd (((m1, m2), m3), d') =
      (Optic.comp f (Optic.comp g h)).bwd ((m1, (m2, m3)), d') := rfl

/-- Bimorphic lens used for parameter 2-cells and gradient-descent updates. -/
structure Lens (A A' B B' : Type) where
  get : A → B
  put : A → B' → A'

def Lens.id (A A' : Type) : Lens A A' A A' where
  get := fun a => a
  put := fun _ a' => a'

def Lens.comp {A A' B B' C C' : Type} (f : Lens A A' B B') (g : Lens B B' C C') :
    Lens A A' C C' where
  get := fun a => g.get (f.get a)
  put := fun a c' => f.put a (g.put (f.get a) c')

/-- Parameterized lens in `Para(Lens) ↪ Para(Optic)` with parameter channel `(P, P')`. -/
structure ParaLens (P P' A A' B B' : Type) where
  fwd : P → A → B
  bwd : P → A → B' → P' × A'

abbrev ParaLensMono (P A B : Type) := ParaLens P P A A B B

def ParaLens.id (A A' : Type) : ParaLens Unit Unit A A' A A' where
  fwd := fun _ a => a
  bwd := fun _ _ a' => ((), a')

def ParaLens.comp {P P' Q Q' A A' B B' C C' : Type}
    (f : ParaLens P P' A A' B B') (g : ParaLens Q Q' B B' C C') :
    ParaLens (P × Q) (P' × Q') A A' C C' where
  fwd := fun (p, q) a => g.fwd q (f.fwd p a)
  bwd := fun (p, q) a c' =>
    let (q', b') := g.bwd q (f.fwd p a) c'
    let (p', a') := f.bwd p a b'
    ((p', q'), a')

/-- 2-cell reparametrization in the bicategory `Para(Optic)` along a parameter lens `φ`. -/
def ParaLens.reparam {Q Q' P P' A A' B B' : Type}
    (φ : Lens Q Q' P P') (f : ParaLens P P' A A' B B') :
    ParaLens Q Q' A A' B B' where
  fwd := fun q a => f.fwd (φ.get q) a
  bwd := fun q a b' =>
    let (p', a') := f.bwd (φ.get q) a b'
    (φ.put q p', a')

/-- Parallel monoidal product `f ⊗ g` in `Para(Lens)`. -/
def ParaLens.tensor {P P' Q Q' A A' B B' C C' D D' : Type}
    (f : ParaLens P P' A A' B B') (g : ParaLens Q Q' C C' D D') :
    ParaLens (P × Q) (P' × Q') (A × C) (A' × C') (B × D) (B' × D') where
  fwd := fun (p, q) (a, c) => (f.fwd p a, g.fwd q c)
  bwd := fun (p, q) (a, c) (b', d') =>
    let (p', a') := f.bwd p a b'
    let (q', c') := g.bwd q c d'
    ((p', q'), (a', c'))

/-- Canonical embedding of `ParaLens` into `Optic` with residual `P × A`. -/
def ParaLens.toOptic {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B') :
    Optic (P × A) (P × A) (P' × A') B B' where
  fwd := fun (p, a) => ((p, a), f.fwd p a)
  bwd := fun ((p, a), b') => f.bwd p a b'

/-- Canonical parameter unitor and associator lenses (bicategory coherence 2-cells). -/
def leftUnitorLens (P P' : Type) : Lens P P' (Unit × P) (Unit × P') where
  get := fun p => ((), p)
  put := fun _ (_, p') => p'

def rightUnitorLens (P P' : Type) : Lens P P' (P × Unit) (P' × Unit) where
  get := fun p => (p, ())
  put := fun _ (p', _) => p'

def assocParamLens (P P' Q Q' R R' : Type) :
    Lens (P × (Q × R)) (P' × (Q' × R')) ((P × Q) × R) ((P' × Q') × R') where
  get := fun (p, (q, r)) => ((p, q), r)
  put := fun _ ((p', q'), r') => (p', (q', r'))

def swapMidParamLens (P1 P1' Q1 Q1' P2 P2' Q2 Q2' : Type) :
    Lens ((P1 × P2) × (Q1 × Q2)) ((P1' × P2') × (Q1' × Q2'))
      ((P1 × Q1) × (P2 × Q2)) ((P1' × Q1') × (P2' × Q2')) where
  get := fun ((p1, p2), (q1, q2)) => ((p1, q1), (p2, q2))
  put := fun _ ((p1', q1'), (p2', q2')) => ((p1', p2'), (q1', q2'))

theorem para_id_left_fwd {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B')
    (p : P) (a : A) :
    (ParaLens.reparam (leftUnitorLens P P') (ParaLens.comp (ParaLens.id A A') f)).fwd p a =
      f.fwd p a := rfl

theorem para_id_left_bwd {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B')
    (p : P) (a : A) (b' : B') :
    (ParaLens.reparam (leftUnitorLens P P') (ParaLens.comp (ParaLens.id A A') f)).bwd p a b' =
      f.bwd p a b' := rfl

theorem para_id_right_fwd {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B')
    (p : P) (a : A) :
    (ParaLens.reparam (rightUnitorLens P P') (ParaLens.comp f (ParaLens.id B B'))).fwd p a =
      f.fwd p a := rfl

theorem para_id_right_bwd {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B')
    (p : P) (a : A) (b' : B') :
    (ParaLens.reparam (rightUnitorLens P P') (ParaLens.comp f (ParaLens.id B B'))).bwd p a b' =
      f.bwd p a b' := rfl

theorem para_assoc_fwd {P P' Q Q' R R' A A' B B' C C' D D' : Type}
    (f : ParaLens P P' A A' B B') (g : ParaLens Q Q' B B' C C')
    (h : ParaLens R R' C C' D D') (p : P) (q : Q) (r : R) (a : A) :
    (ParaLens.reparam (assocParamLens P P' Q Q' R R')
      (ParaLens.comp (ParaLens.comp f g) h)).fwd (p, (q, r)) a =
      (ParaLens.comp f (ParaLens.comp g h)).fwd (p, (q, r)) a := rfl

theorem para_assoc_bwd {P P' Q Q' R R' A A' B B' C C' D D' : Type}
    (f : ParaLens P P' A A' B B') (g : ParaLens Q Q' B B' C C')
    (h : ParaLens R R' C C' D D') (p : P) (q : Q) (r : R) (a : A) (d' : D') :
    (ParaLens.reparam (assocParamLens P P' Q Q' R R')
      (ParaLens.comp (ParaLens.comp f g) h)).bwd (p, (q, r)) a d' =
      (ParaLens.comp f (ParaLens.comp g h)).bwd (p, (q, r)) a d' := rfl

theorem para_reparam_id_fwd {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B')
    (p : P) (a : A) :
    (ParaLens.reparam (Lens.id P P') f).fwd p a = f.fwd p a := rfl

theorem para_reparam_id_bwd {P P' A A' B B' : Type} (f : ParaLens P P' A A' B B')
    (p : P) (a : A) (b' : B') :
    (ParaLens.reparam (Lens.id P P') f).bwd p a b' = f.bwd p a b' := rfl

theorem para_reparam_comp_fwd {R R' Q Q' P P' A A' B B' : Type}
    (ψ : Lens R R' Q Q') (φ : Lens Q Q' P P') (f : ParaLens P P' A A' B B')
    (r : R) (a : A) :
    (ParaLens.reparam (Lens.comp ψ φ) f).fwd r a =
      (ParaLens.reparam ψ (ParaLens.reparam φ f)).fwd r a := rfl

theorem para_reparam_comp_bwd {R R' Q Q' P P' A A' B B' : Type}
    (ψ : Lens R R' Q Q') (φ : Lens Q Q' P P') (f : ParaLens P P' A A' B B')
    (r : R) (a : A) (b' : B') :
    (ParaLens.reparam (Lens.comp ψ φ) f).bwd r a b' =
      (ParaLens.reparam ψ (ParaLens.reparam φ f)).bwd r a b' := rfl

def prodLens {A A' B B' C C' D D' : Type}
    (φ : Lens A A' B B') (ψ : Lens C C' D D') :
    Lens (A × C) (A' × C') (B × D) (B' × D') where
  get := fun (a, c) => (φ.get a, ψ.get c)
  put := fun (a, c) (b', d') => (φ.put a b', ψ.put c d')

theorem para_horizontal_reparam_fwd {P1 P1' Q1 Q1' P2 P2' Q2 Q2' A A' B B' C C' : Type}
    (φ : Lens Q1 Q1' P1 P1') (ψ : Lens Q2 Q2' P2 P2')
    (f : ParaLens P1 P1' A A' B B') (g : ParaLens P2 P2' B B' C C')
    (q1 : Q1) (q2 : Q2) (a : A) :
    (ParaLens.comp (ParaLens.reparam φ f) (ParaLens.reparam ψ g)).fwd (q1, q2) a =
      (ParaLens.reparam (prodLens φ ψ) (ParaLens.comp f g)).fwd (q1, q2) a := rfl

theorem para_horizontal_reparam_bwd {P1 P1' Q1 Q1' P2 P2' Q2 Q2' A A' B B' C C' : Type}
    (φ : Lens Q1 Q1' P1 P1') (ψ : Lens Q2 Q2' P2 P2')
    (f : ParaLens P1 P1' A A' B B') (g : ParaLens P2 P2' B B' C C')
    (q1 : Q1) (q2 : Q2) (a : A) (c' : C') :
    (ParaLens.comp (ParaLens.reparam φ f) (ParaLens.reparam ψ g)).bwd (q1, q2) a c' =
      (ParaLens.reparam (prodLens φ ψ) (ParaLens.comp f g)).bwd (q1, q2) a c' := rfl

theorem para_tensor_interchange_fwd
    {P1 P1' P2 P2' Q1 Q1' Q2 Q2' A A' B B' C C' D D' E E' F F' : Type}
    (f1 : ParaLens P1 P1' A A' B B') (f2 : ParaLens P2 P2' B B' C C')
    (g1 : ParaLens Q1 Q1' D D' E E') (g2 : ParaLens Q2 Q2' E E' F F')
    (p1 : P1) (p2 : P2) (q1 : Q1) (q2 : Q2) (a : A) (d : D) :
    (ParaLens.reparam (swapMidParamLens P1 P1' Q1 Q1' P2 P2' Q2 Q2')
      (ParaLens.comp (ParaLens.tensor f1 g1) (ParaLens.tensor f2 g2))).fwd
      ((p1, p2), (q1, q2)) (a, d) =
      (ParaLens.tensor (ParaLens.comp f1 f2) (ParaLens.comp g1 g2)).fwd
      ((p1, p2), (q1, q2)) (a, d) := rfl

theorem para_tensor_interchange_bwd
    {P1 P1' P2 P2' Q1 Q1' Q2 Q2' A A' B B' C C' D D' E E' F F' : Type}
    (f1 : ParaLens P1 P1' A A' B B') (f2 : ParaLens P2 P2' B B' C C')
    (g1 : ParaLens Q1 Q1' D D' E E') (g2 : ParaLens Q2 Q2' E E' F F')
    (p1 : P1) (p2 : P2) (q1 : Q1) (q2 : Q2) (a : A) (d : D) (c' : C') (f' : F') :
    (ParaLens.reparam (swapMidParamLens P1 P1' Q1 Q1' P2 P2' Q2 Q2')
      (ParaLens.comp (ParaLens.tensor f1 g1) (ParaLens.tensor f2 g2))).bwd
      ((p1, p2), (q1, q2)) (a, d) (c', f') =
      (ParaLens.tensor (ParaLens.comp f1 f2) (ParaLens.comp g1 g2)).bwd
      ((p1, p2), (q1, q2)) (a, d) (c', f') := rfl

theorem para_toOptic_roundtrip {P P' A A' B B' : Type}
    (f : ParaLens P P' A A' B B') (p : P) (a : A) (b' : B') :
    f.toOptic.bwd ((f.toOptic.fwd (p, a)).1, b') = f.bwd p a b' := rfl

/-! ## Section 4: Exact-Step Gradient-Descent Lens `gd_a` -/

/-- Exact integer-step gradient-descent update lens on `Vec n`: `w ↦ w - α · g`. -/
def gdLensInt (n : Nat) (alpha : Int) : Lens (Vec n) (Vec n) (Vec n) (Vec n) where
  get := fun w => w
  put := fun w g => vSub w (vScale alpha g)

/-- Exact rational-step gradient-descent update lens on `QPair`: `p ↦ p - α · g`. -/
def gdLensQ (alpha : QPair) : Lens QPair QPair QPair QPair where
  get := fun p => p
  put := fun p g => qSub p (qMul alpha g)

/-- Parameterized linear inner-product layer as an exact reverse-mode AD `ParaLens`. -/
def paraLinearLens (n : Nat) : ParaLensMono (Vec n) (Vec n) Int where
  fwd := fun w x => vDot w x
  bwd := fun w x dy => (vScale dy x, vScale dy w)

/-- Reparametrized linear learner: `paraLinearLens` coupled with `gdLensInt alpha`. -/
def gdLinearLearner (n : Nat) (alpha : Int) : ParaLensMono (Vec n) (Vec n) Int :=
  ParaLens.reparam (gdLensInt n alpha) (paraLinearLens n)

/-- Scaled integer GD step updated weight `w' = d * w - a * ((w·x - y) * x)`. -/
def gdScaledWeight {n : Nat} (d a y : Int) (w x : Vec n) : Vec n :=
  vSub (vScale d w) (vScale a (vScale (vDot w x - y) x))

/-- Scaled integer GD step updated residual `w'·x - d * y`. -/
def gdScaledResidual {n : Nat} (d a y : Int) (w x : Vec n) : Int :=
  vDot (gdScaledWeight d a y w x) x - d * y

theorem gd_zero_grad_fixed {n : Nat} (alpha : Int) (w : Vec n) (i : Fin n) :
    (gdLensInt n alpha).put w (vZero n) i = w i := by
  change w i - alpha * 0 = w i
  rw [zmul_zero, zsub_zero]

theorem gd_zero_step_fixed {n : Nat} (w g : Vec n) (i : Fin n) :
    (gdLensInt n 0).put w g i = w i := by
  change w i - 0 * g i = w i
  rw [zzero_mul, zsub_zero]

theorem gdQ_zero_grad (alpha p : QPair) :
    qEq ((gdLensQ alpha).put p qZero) p := by
  change (p.num * Int.ofNat (alpha.den * 1) + -(alpha.num * 0) * Int.ofNat p.den) * Int.ofNat p.den =
    p.num * Int.ofNat (p.den * (alpha.den * 1))
  rw [zmul_zero]
  change (p.num * Int.ofNat (alpha.den * 1) + 0 * Int.ofNat p.den) * Int.ofNat p.den =
    p.num * Int.ofNat (p.den * (alpha.den * 1))
  rw [zzero_mul, zadd_zero, Nat.mul_one, int_ofNat_mul, zmul_assoc,
      zmul_comm (Int.ofNat alpha.den) (Int.ofNat p.den), ← zmul_assoc]

theorem gdLinear_fwd {n : Nat} (alpha : Int) (w x : Vec n) :
    (gdLinearLearner n alpha).fwd w x = vDot w x := rfl

theorem gdLinear_bwd_weight {n : Nat} (alpha : Int) (w x : Vec n) (dy : Int) (i : Fin n) :
    ((gdLinearLearner n alpha).bwd w x dy).1 i = w i - alpha * (dy * x i) := rfl

/-- Exact residual identity after one scaled integer GD step `a / d`:
`w'·x - d*y = (d - a * ||x||^2) * (w·x - y)`. -/
theorem gd_scaled_residual_identity {n : Nat} (d a y : Int) (w x : Vec n) :
    gdScaledResidual d a y w x = (d - a * vNormSq x) * (vDot w x - y) := by
  unfold gdScaledResidual gdScaledWeight
  rw [vDot_sub_left, vDot_scale_left, vDot_scale_left, vDot_scale_left]
  unfold vNormSq
  rw [zsub_mul d (a * vDot x x) (vDot w x - y), zmul_sub d (vDot w x) y,
      zmul_comm (vDot w x - y) (vDot x x), ← zmul_assoc a (vDot x x) (vDot w x - y)]
  rw [zsub_eq (d * vDot w x), zsub_eq (d * vDot w x + -(a * vDot x x * (vDot w x - y))),
      zsub_eq (d * vDot w x - d * y), zsub_eq (d * vDot w x) (d * y),
      zadd_assoc (d * vDot w x), zadd_comm (-(a * vDot x x * (vDot w x - y))) (-(d * y)),
      ← zadd_assoc (d * vDot w x)]

/-- Strict exact descent of squared residual under scaled GD step `a / d`
whenever `r ≠ 0` and `0 < a * ||x||^2 < 2 * d`:
`(r')^2 + 1 ≤ (d * r)^2`. -/
theorem gd_quadratic_strict_descent {n : Nat} (d a y : Int) (w x : Vec n)
    (hr : vDot w x - y ≠ 0)
    (hpos : 1 ≤ a * vNormSq x)
    (hub : a * vNormSq x + 1 ≤ d + d) :
    gdScaledResidual d a y w x * gdScaledResidual d a y w x + 1 ≤
      (d * (vDot w x - y)) * (d * (vDot w x - y)) := by
  have hid : gdScaledResidual d a y w x = (d - a * vNormSq x) * (vDot w x - y) :=
    gd_scaled_residual_identity d a y w x
  rw [hid]
  have hdiff :
      (d * (vDot w x - y)) * (d * (vDot w x - y)) -
        ((d - a * vNormSq x) * (vDot w x - y)) * ((d - a * vNormSq x) * (vDot w x - y)) =
      (a * vNormSq x) * (d + d - a * vNormSq x) * ((vDot w x - y) * (vDot w x - y)) := by
    have h1 : (d * (vDot w x - y)) * (d * (vDot w x - y)) =
        (d * d) * ((vDot w x - y) * (vDot w x - y)) := by
      rw [zmul_assoc d (vDot w x - y) (d * (vDot w x - y)),
          ← zmul_assoc (vDot w x - y) d (vDot w x - y),
          zmul_comm (vDot w x - y) d, zmul_assoc d (vDot w x - y) (vDot w x - y), ← zmul_assoc]
    have h2 : ((d - a * vNormSq x) * (vDot w x - y)) * ((d - a * vNormSq x) * (vDot w x - y)) =
        ((d - a * vNormSq x) * (d - a * vNormSq x)) * ((vDot w x - y) * (vDot w x - y)) := by
      rw [zmul_assoc (d - a * vNormSq x) (vDot w x - y) ((d - a * vNormSq x) * (vDot w x - y)),
          ← zmul_assoc (vDot w x - y) (d - a * vNormSq x) (vDot w x - y),
          zmul_comm (vDot w x - y) (d - a * vNormSq x),
          zmul_assoc (d - a * vNormSq x) (vDot w x - y) (vDot w x - y), ← zmul_assoc]
    rw [h1, h2, ← zsub_mul]
    have h3 : d * d - (d - a * vNormSq x) * (d - a * vNormSq x) =
        (a * vNormSq x) * (d + d - a * vNormSq x) := by
      rw [zsub_mul, zmul_sub, zmul_sub, zmul_sub, zmul_add]
      rw [zsub_eq (d * d), zsub_eq (d * d - d * (a * vNormSq x)),
          zsub_eq (d * d) (d * (a * vNormSq x)), zsub_eq (a * vNormSq x * d),
          zneg_add, zneg_add, zneg_neg, zneg_neg]
      rw [← zadd_assoc (d * d) (-(d * d) + d * (a * vNormSq x)),
          ← zadd_assoc (d * d) (-(d * d)) (d * (a * vNormSq x)),
          zadd_neg_cancel, zzero_add]
      rw [zmul_comm (a * vNormSq x) d,
          zsub_eq (d * (a * vNormSq x) + d * (a * vNormSq x)),
          zadd_assoc (d * (a * vNormSq x))]
    rw [h3]
  have hfac2 : 1 ≤ d + d - a * vNormSq x := by
    have h0 := zle_add_right (-(a * vNormSq x)) hub
    rw [zadd_assoc (a * vNormSq x) 1, zadd_comm 1 (-(a * vNormSq x)),
        ← zadd_assoc, zadd_neg_cancel, zzero_add, ← zsub_eq] at h0
    exact h0
  have hfac3 : 1 ≤ (vDot w x - y) * (vDot w x - y) := zsq_pos_of_ne_zero hr
  have h01 : 0 ≤ a * vNormSq x := zle_trans (Int.NonNeg.mk 1) hpos
  have hprod12 : 1 ≤ (a * vNormSq x) * (d + d - a * vNormSq x) := by
    have m1 := zmul_le_mul_of_nonneg_left h01 hfac2
    rw [zmul_one] at m1
    exact zle_trans hpos m1
  have h012 : 0 ≤ (a * vNormSq x) * (d + d - a * vNormSq x) :=
    zle_trans (Int.NonNeg.mk 1) hprod12
  have hprod123 : 1 ≤ (a * vNormSq x) * (d + d - a * vNormSq x) * ((vDot w x - y) * (vDot w x - y)) := by
    have m2 := zmul_le_mul_of_nonneg_left h012 hfac3
    rw [zmul_one] at m2
    exact zle_trans hprod12 m2
  rw [← hdiff] at hprod123
  have hfin := zle_add_right
    (((d - a * vNormSq x) * (vDot w x - y)) * ((d - a * vNormSq x) * (vDot w x - y))) hprod123
  rw [zsub_eq ((d * (vDot w x - y)) * (d * (vDot w x - y))), zadd_assoc,
      zadd_comm (-(((d - a * vNormSq x) * (vDot w x - y)) * ((d - a * vNormSq x) * (vDot w x - y)))),
      zadd_neg_cancel, zadd_zero, zadd_comm 1] at hfin
  exact hfin

/-- Concrete exact-integer GD witness: `w = [1, 2]`, `x = [1, 1]`, `y = 1`, `d = 2, a = 1`.
Initial residual `r = 2`, updated residual `r' = 0`, `0 + 1 ≤ 16`. -/
def gdWitnessW : Vec 2 := fun i => match i.val with | 0 => 1 | _ => 2
def gdWitnessX : Vec 2 := fun _ => 1

theorem gd_witness_exact_step :
    vDot gdWitnessW gdWitnessX - 1 = 2 ∧
    gdScaledResidual 2 1 1 gdWitnessW gdWitnessX = 0 ∧
    gdScaledResidual 2 1 1 gdWitnessW gdWitnessX * gdScaledResidual 2 1 1 gdWitnessW gdWitnessX + 1 ≤
      (2 * (vDot gdWitnessW gdWitnessX - 1)) * (2 * (vDot gdWitnessW gdWitnessX - 1)) := by
  refine ⟨rfl, rfl, ?_⟩
  exact Int.NonNeg.mk 15

/-! ## Section 5: Multi-Agent Selection Relations & Nash Laxator (`S_M ⊠`) -/

/-- A selection relation on strategy space `X` with outcome type `Y` (categorical cybernetics `S_M`, Capucci et al. `arXiv:2105.06332`). -/
abbrev Sel (X Y : Type) := (X → Y) → X → Prop

/-- Utility-maximizing best-response selection relation over exact integer payoffs. -/
def argmaxSel {X : Type} : Sel X Int :=
  fun u x => ∀ x' : X, u x' ≤ u x

/-- Multi-agent Nash laxator `ε₁ ⊠ ε₂` (`S_M ⊠`) coupling two selection relations. -/
def nashProduct {X1 X2 Y1 Y2 : Type} (ε1 : Sel X1 Y1) (ε2 : Sel X2 Y2) :
    Sel (X1 × X2) (Y1 × Y2) :=
  fun k (x1, x2) =>
    ε1 (fun a => (k (a, x2)).1) x1 ∧ ε2 (fun b => (k (x1, b)).2) x2

/-- Exact 2-player Nash equilibrium predicate via `argmaxSel ⊠ argmaxSel`. -/
def isNash {X1 X2 : Type} (u : X1 × X2 → Int × Int) (prof : X1 × X2) : Prop :=
  nashProduct (argmaxSel (X := X1)) (argmaxSel (X := X2)) u prof

theorem nash_iff_best_responses {X1 X2 : Type} (u : X1 × X2 → Int × Int) (x1 : X1) (x2 : X2) :
    isNash u (x1, x2) ↔
      (∀ a : X1, (u (a, x2)).1 ≤ (u (x1, x2)).1) ∧
      (∀ b : X2, (u (x1, b)).2 ≤ (u (x1, x2)).2) :=
  Iff.rfl

theorem nash_payoff_shift_inv {X1 X2 : Type} (u : X1 × X2 → Int × Int) (c1 c2 : Int)
    (x1 : X1) (x2 : X2) :
    isNash (fun p => ((u p).1 + c1, (u p).2 + c2)) (x1, x2) ↔ isNash u (x1, x2) := by
  constructor
  · intro h
    refine ⟨fun a => zle_of_add_le_add_right (h.1 a), fun b => zle_of_add_le_add_right (h.2 b)⟩
  · intro h
    refine ⟨fun a => zle_add_right c1 (h.1 a), fun b => zle_add_right c2 (h.2 b)⟩

theorem nash_pos_scale_inv {X1 X2 : Type} (u : X1 × X2 → Int × Int) (c : Int)
    (hc : 0 ≤ c) (x1 : X1) (x2 : X2) (h : isNash u (x1, x2)) :
    isNash (fun p => (c * (u p).1, c * (u p).2)) (x1, x2) :=
  ⟨fun a => zmul_le_mul_of_nonneg_left hc (h.1 a),
   fun b => zmul_le_mul_of_nonneg_left hc (h.2 b)⟩

theorem nash_swap_iff {X1 X2 Y1 Y2 : Type} (ε1 : Sel X1 Y1) (ε2 : Sel X2 Y2)
    (k : X1 × X2 → Y1 × Y2) (x1 : X1) (x2 : X2) :
    nashProduct ε1 ε2 k (x1, x2) ↔
      nashProduct ε2 ε1 (fun p => ((k (p.2, p.1)).2, (k (p.2, p.1)).1)) (x2, x1) := by
  constructor
  · intro h; exact ⟨h.2, h.1⟩
  · intro h; exact ⟨h.2, h.1⟩

/-- Strictly dominated strategies cannot appear in any Nash equilibrium. -/
theorem nash_strictly_dominated_impossible {X1 X2 : Type} (u : X1 × X2 → Int × Int)
    (x1 a : X1) (x2 : X2) (hdom : (u (x1, x2)).1 + 1 ≤ (u (a, x2)).1) :
    ¬ isNash u (x1, x2) := by
  intro hn
  have hle : (u (a, x2)).1 ≤ (u (x1, x2)).1 := hn.1 a
  have h1 := zle_trans hdom hle
  have h0 : (1 : Int) ≤ 0 := by
    have h2 := zle_add_right (-(u (x1, x2)).1) h1
    rw [zadd_assoc (u (x1, x2)).1 1, zadd_comm 1 (-(u (x1, x2)).1), ← zadd_assoc,
        zadd_neg_cancel, zzero_add] at h2
    exact h2
  cases h0

/-- Action of a `ParaLens` on a selection relation (cybernetic context pullback, Capucci et al. `arXiv:2105.06332`). -/
def paraGameSel {P A B Y : Type} (f : ParaLensMono P A B)
    (ε : Sel P Y) (a : A) (payoff : B → Y) : P → Prop :=
  ε (fun p => payoff (f.fwd p a))

theorem paraGameSel_comp_reparam {Q P A B : Type}
    (φ : Lens Q Q P P) (f : ParaLensMono P A B) (a : A) (payoff : B → Int) (q : Q) :
    paraGameSel (ParaLens.reparam φ f) argmaxSel a payoff q ↔
      ∀ q' : Q, payoff (f.fwd (φ.get q') a) ≤ payoff (f.fwd (φ.get q) a) :=
  Iff.rfl

/-- Concrete 2-player Prisoner's Dilemma over `Bool × Bool` (`false = Cooperate`, `true = Defect`). -/
def pdPayoff : Bool × Bool → Int × Int
  | (false, false) => (3, 3)
  | (false, true)  => (0, 5)
  | (true, false)  => (5, 0)
  | (true, true)   => (1, 1)

theorem pd_defect_is_nash : isNash pdPayoff (true, true) := by
  constructor
  · intro a
    cases a with
    | false => exact Int.NonNeg.mk 1
    | true  => exact zle_refl 1
  · intro b
    cases b with
    | false => exact Int.NonNeg.mk 1
    | true  => exact zle_refl 1

theorem pd_unique_nash (x1 x2 : Bool) (h : isNash pdPayoff (x1, x2)) :
    x1 = true ∧ x2 = true := by
  cases x1 with
  | false =>
      cases x2 with
      | false =>
          have hc := h.1 true
          cases hc
      | true =>
          have hc := h.1 true
          cases hc
  | true =>
      cases x2 with
      | false =>
          have hc := h.2 true
          cases hc
      | true => exact ⟨rfl, rfl⟩

/-- Concrete 2-player Coordination Game with two distinct pure Nash equilibria. -/
def coordPayoff : Bool × Bool → Int × Int
  | (false, false) => (2, 2)
  | (false, true)  => (0, 0)
  | (true, false)  => (0, 0)
  | (true, true)   => (3, 3)

theorem coord_both_diag_nash :
    isNash coordPayoff (false, false) ∧ isNash coordPayoff (true, true) := by
  constructor
  · constructor
    · intro a; cases a with | false => exact zle_refl 2 | true => exact Int.NonNeg.mk 2
    · intro b; cases b with | false => exact zle_refl 2 | true => exact Int.NonNeg.mk 2
  · constructor
    · intro a; cases a with | false => exact Int.NonNeg.mk 3 | true => exact zle_refl 3
    · intro b; cases b with | false => exact Int.NonNeg.mk 3 | true => exact zle_refl 3

/-- Concrete 2-player Matching Pennies (exact-`Int` zero-sum non-existence counterexample). -/
def matchingPenniesPayoff : Bool × Bool → Int × Int
  | (false, false) => (1, -1)
  | (false, true)  => (-1, 1)
  | (true, false)  => (-1, 1)
  | (true, true)   => (1, -1)

theorem matching_pennies_no_pure_nash (x1 x2 : Bool) :
    ¬ isNash matchingPenniesPayoff (x1, x2) := by
  intro h
  cases x1 with
  | false =>
      cases x2 with
      | false =>
          have hc := h.2 true
          cases hc
      | true =>
          have hc := h.1 true
          cases hc
  | true =>
      cases x2 with
      | false =>
          have hc := h.1 false
          cases hc
      | true =>
          have hc := h.2 false
          cases hc

/-! ## Section 6: Bridge Theorem — `PC-WSC` Layer as a `ParaLens` with Preserved Benign Invariance -/

/-- Effective weight of a single `PC-WSC` layer: `W_eff = W_0 + P_null(M_g ⊙ ΔW)`. -/
def pcwscWeff {m n : Nat} (W0 : Mat m n) (g : Vec n) (mask ΔW : Mat m n) : Mat m n :=
  matAdd W0 (matNullProj g (matHadamard mask ΔW))

/-- Single-layer `PC-WSC` compiled operator as a morphism in `ParaLens`:
parameter `ΔW : Mat m n`, input `x : Vec n`, output `y : Vec m`.
Forward computes `(W_0 + P_null(M_g ⊙ ΔW)) · x`;
backward pulls back projected masked parameter gradient `P_null(M_g ⊙ (dy ⊗ x))` and input adjoint `W_eff^T · dy`. -/
def pcwscLayerLens {m n : Nat} (W0 : Mat m n) (g : Vec n) (mask : Mat m n) :
    ParaLensMono (Mat m n) (Vec n) (Vec m) where
  fwd := fun ΔW x => matVec (pcwscWeff W0 g mask ΔW) x
  bwd := fun ΔW x dy =>
    (matNullProj g (matHadamard mask (outerProd dy x)),
     matVecT (pcwscWeff W0 g mask ΔW) dy)

/-- Forward benign-subspace invariance: for any `ΔW` and `mask`, the compiled `ParaLens`
agrees identically with the unmodified base layer `W_0` on the benign direction `g`. -/
theorem pcwsc_fwd_benign_invariant {m n : Nat} (W0 : Mat m n) (g : Vec n)
    (mask ΔW : Mat m n) (i : Fin m) :
    (pcwscLayerLens W0 g mask).fwd ΔW g i = matVec W0 g i := by
  change matVec (matAdd W0 (matNullProj g (matHadamard mask ΔW))) g i = matVec W0 g i
  rw [matVec_add, matNullProj_vec_zero, zadd_zero]

theorem pcwsc_fwd_benign_ray_invariant {m n : Nat} (W0 : Mat m n) (g : Vec n)
    (mask ΔW : Mat m n) (c : Int) (i : Fin m) :
    (pcwscLayerLens W0 g mask).fwd ΔW (vScale c g) i = matVec W0 (vScale c g) i := by
  change matVec (matAdd W0 (matNullProj g (matHadamard mask ΔW))) (vScale c g) i =
    matVec W0 (vScale c g) i
  rw [matVec_add]
  have h0 : matVec (matNullProj g (matHadamard mask ΔW)) (vScale c g) i = 0 := by
    change vDot (intNullProj g (matHadamard mask ΔW i)) (vScale c g) = 0
    rw [vDot_scale_right, intNullProj_orth g (matHadamard mask ΔW i), zmul_zero]
  rw [h0, zadd_zero]

/-- Backward parameter-update invariance: the cotangent parameter pullback of `pcwscLayerLens`
always lies strictly inside the benign nullspace `G_benign · ΔW'_row = 0`. -/
theorem pcwsc_bwd_param_benign_orth {m n : Nat} (W0 : Mat m n) (g : Vec n)
    (mask ΔW : Mat m n) (x : Vec n) (dy : Vec m) (i : Fin m) :
    matVec ((pcwscLayerLens W0 g mask).bwd ΔW x dy).1 g i = 0 :=
  matNullProj_vec_zero g (matHadamard mask (outerProd dy x)) i

/-- Matrix-valued exact-step GD lens `gd_a` on weight perturbations `Mat m n`. -/
def matGdLens (m n : Nat) (alpha : Int) : Lens (Mat m n) (Mat m n) (Mat m n) (Mat m n) where
  get := fun W => W
  put := fun W G => matSub W (matScale alpha G)

/-- Updated weight perturbation after one `gd_a` pullback step on `pcwscLayerLens`. -/
def pcwscGdNext {m n : Nat} (W0 : Mat m n) (g : Vec n) (mask ΔW : Mat m n)
    (alpha : Int) (x : Vec n) (dy : Vec m) : Mat m n :=
  ((ParaLens.reparam (matGdLens m n alpha) (pcwscLayerLens W0 g mask)).bwd ΔW x dy).1

/-- Reparametrizing `pcwscLayerLens` by `gd_a` preserves the benign-nullspace invariant
on any already-benign-orthogonal perturbation `ΔW`, AND preserves exact forward invariance. -/
theorem pcwsc_gd_preserves_benign_orth {m n : Nat} (W0 : Mat m n) (g : Vec n)
    (mask ΔW : Mat m n) (alpha : Int) (x : Vec n) (dy : Vec m)
    (horth : ∀ i : Fin m, matVec ΔW g i = 0) (i : Fin m) :
    matVec (pcwscGdNext W0 g mask ΔW alpha x dy) g i = 0 := by
  change vDot (vSub (ΔW i) (vScale alpha (intNullProj g (matHadamard mask (outerProd dy x) i)))) g = 0
  rw [vDot_sub_left, vDot_scale_left,
      show vDot (ΔW i) g = 0 from horth i,
      intNullProj_orth g (matHadamard mask (outerProd dy x) i), zmul_zero, zsub_zero]

theorem pcwsc_gd_preserves_benign_fwd {m n : Nat} (W0 : Mat m n) (g : Vec n)
    (mask ΔW : Mat m n) (alpha : Int) (x : Vec n) (dy : Vec m) (i : Fin m) :
    (pcwscLayerLens W0 g mask).fwd (pcwscGdNext W0 g mask ΔW alpha x dy) g i = matVec W0 g i :=
  pcwsc_fwd_benign_invariant W0 g mask (pcwscGdNext W0 g mask ΔW alpha x dy) i

/-- Two-layer sequential `ParaLens.comp` of `PC-WSC` layers preserves benign invariance
end-to-end whenever layer 1 maps benign `g1` to layer 2's benign direction `g2`. -/
theorem pcwsc_two_layer_fwd_benign_invariant {k m n : Nat}
    (W1 : Mat m n) (W2 : Mat k m) (g1 : Vec n) (g2 : Vec m)
    (mask1 ΔW1 : Mat m n) (mask2 ΔW2 : Mat k m)
    (hmatch : ∀ j : Fin m, matVec W1 g1 j = g2 j) (i : Fin k) :
    (ParaLens.comp (pcwscLayerLens W1 g1 mask1) (pcwscLayerLens W2 g2 mask2)).fwd
      (ΔW1, ΔW2) g1 i = matVec W2 g2 i := by
  have h1 : ∀ j : Fin m, (pcwscLayerLens W1 g1 mask1).fwd ΔW1 g1 j = g2 j := by
    intro j
    rw [pcwsc_fwd_benign_invariant, hmatch j]
  change matVec (matAdd W2 (matNullProj g2 (matHadamard mask2 ΔW2)))
      ((pcwscLayerLens W1 g1 mask1).fwd ΔW1 g1) i = matVec W2 g2 i
  rw [matVec_add]
  have hdot : ∀ (A : Mat k m),
      matVec A ((pcwscLayerLens W1 g1 mask1).fwd ΔW1 g1) i = matVec A g2 i := by
    intro A
    unfold matVec vDot
    exact finSum_congr _ _ (fun j => congrArg (fun z => A i j * z) (h1 j))
  rw [hdot W2, hdot (matNullProj g2 (matHadamard mask2 ΔW2)), matNullProj_vec_zero, zadd_zero]

theorem pcwsc_zero_mask_eq_base {m n : Nat} (W0 : Mat m n) (g : Vec n)
    (ΔW : Mat m n) (x : Vec n) (i : Fin m) :
    (pcwscLayerLens W0 g (matZero m n)).fwd ΔW x i = matVec W0 x i := by
  change matVec (matAdd W0 (matNullProj g (matHadamard (matZero m n) ΔW))) x i = matVec W0 x i
  rw [matVec_add]
  have hz : ∀ j : Fin n, matNullProj g (matHadamard (matZero m n) ΔW) i j = 0 := by
    intro j
    change vNormSq g * (0 * ΔW i j) - vDot (fun k => 0 * ΔW i k) g * g j = 0
    have h0 : vDot (fun k => 0 * ΔW i k) g = 0 := by
      unfold vDot
      rw [finSum_congr _ (fun _ => 0) (fun k => by
        change (0 * ΔW i k) * g k = 0
        rw [zzero_mul, zzero_mul]), finSum_zero]
    rw [h0, zzero_mul, zzero_mul, zmul_zero, zsub_zero]
  have hv : matVec (matNullProj g (matHadamard (matZero m n) ΔW)) x i = 0 := by
    unfold matVec vDot
    rw [finSum_congr _ (fun _ => 0) (fun j => by rw [hz j, zzero_mul]), finSum_zero]
  rw [hv, zadd_zero]

/-- Concrete 2x3 `PC-WSC` witness: benign `g = [1, 1, 0]`, target `t = [1, -1, 1]`,
base `W0 = [[1,0,0],[0,1,0]]`, `mask = all 1s`, `ΔW = [[1,0,2],[0,1,-1]]`.
Shows exact `0` benign drift on `g` alongside nonzero target activation shift on `t`. -/
def pcwscWitG : Vec 3 := fun j => match j.val with | 0 => 1 | 1 => 1 | _ => 0
def pcwscWitT : Vec 3 := fun j => match j.val with | 0 => 1 | 1 => -1 | _ => 1
def pcwscWitW0 : Mat 2 3 := fun i j => if i.val == j.val then 1 else 0
def pcwscWitMask : Mat 2 3 := fun _ _ => 1
def pcwscWitDelta : Mat 2 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 0 | 0, _ => 2
  | _, 0 => 0 | _, 1 => 1 | _, _ => -1

theorem pcwsc_concrete_2x3_benign_inv :
    (pcwscLayerLens pcwscWitW0 pcwscWitG pcwscWitMask).fwd pcwscWitDelta pcwscWitG ⟨0, Nat.zero_lt_succ 1⟩ = 1 ∧
    (pcwscLayerLens pcwscWitW0 pcwscWitG pcwscWitMask).fwd pcwscWitDelta pcwscWitG ⟨1, Nat.lt_succ_self 1⟩ = 1 :=
  ⟨rfl, rfl⟩

theorem pcwsc_concrete_2x3_target_active :
    (pcwscLayerLens pcwscWitW0 pcwscWitG pcwscWitMask).fwd pcwscWitDelta pcwscWitT ⟨0, Nat.zero_lt_succ 1⟩ = 7 ∧
    (pcwscLayerLens pcwscWitW0 pcwscWitG pcwscWitMask).fwd pcwscWitDelta pcwscWitT ⟨1, Nat.lt_succ_self 1⟩ = -5 ∧
    (pcwscLayerLens pcwscWitW0 pcwscWitG pcwscWitMask).fwd pcwscWitDelta pcwscWitT ⟨0, Nat.zero_lt_succ 1⟩ ≠
      matVec pcwscWitW0 pcwscWitT ⟨0, Nat.zero_lt_succ 1⟩ := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  change (7 : Int) = 1 at h
  have hnat : (7 : Nat) = 1 := Int.ofNat.inj h
  exact Nat.noConfusion (Nat.succ.inj hnat)

end Ground0ParaOptic
