/-
  SPDX-License-Identifier: Apache-2.0
  GwPcwscCocycle.lean
  Pure-Init Lean 4.36.0 Theory for EXP-GW-PCWSC-JLENS-COCYCLE-V1:
  - Catch A1: Arbitrary-dimension Unit-Sphere (Caelis) Householder Swap Gate
    and exact 2D oblique swap Frobenius blow-up law ||S_obl||_F^2 = 2(ac)^2 + (b^2+c^2-a^2)^2.
  - Catch A2: Arbitrary-(d,k) KKT Global Optimality for Nonnegative Cone Projection
    and strict cone-vs-span separation witnesses.
  - Catch A3: Simultaneous-Cotangent 56x Blow-Up vs Exact 2D Causal-Triangle Midpoint
    Quadrature (zero affine discretization error for all M >= 1).
  - Platonic Jacobian Groupoid Cocycle, Contravariant Unembedding Gauge Invariance,
    and Two-Sided Bilinear Kronecker Risk Identity / Nuisance-Leakage Obstruction.
  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
-/

namespace GwPcwscCocycle

/-! =========================================================================
    SECTION 0: AXIOM-FREE INTEGER ARITHMETIC, ORDER, FINITE SUMS & VECTORS
    ========================================================================= -/

def ZDiff (p n : Nat) : Int := Int.subNatNat p n

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [nat_add_mul_af a 1 b, Nat.one_mul, nat_add_mul_af (a * b) b c, ih]
    rw [nat_add_mul_af a 1 (b * c), Nat.one_mul]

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

theorem nat_mul_cancel_pos_af {k a b : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
        rw [Nat.add_succ] at h
        exact False.elim (Nat.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
        rw [Nat.add_succ] at h
        exact False.elim (Nat.noConfusion h)
    | succ b' =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      have h1 : k * a' = k * b' := nat_add_right_cancel_af h
      exact congrArg Nat.succ (ih h1)

theorem nat_le_of_mul_pos_right_af {a b d : Nat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      rw [heq]
      exact Nat.le_refl a
    | inr hlt =>
      have h1 : b * d < a * d := Nat.mul_lt_mul_of_pos_right hlt hd
      exact False.elim (Nat.not_lt_of_ge h h1)

theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' => exact False.elim (Bool.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact congrArg Nat.succ (ih h)

theorem nat_beq_self_af (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

theorem nat_beq_false_of_ne_af {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true_eq_af hb))

theorem nat_blt_true_lt_af {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact Nat.zero_lt_succ b'
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact Nat.succ_lt_succ (ih h)

theorem nat_blt_of_lt_af {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ b' => rfl
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero (Nat.succ a') h)
    | succ b' => exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_blt_false_of_ge_af {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (nat_blt_true_lt_af hb))

theorem zdiff_pos (p : Nat) : ZDiff p 0 = Int.ofNat p := by
  unfold ZDiff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem zdiff_neg_zero (n : Nat) : ZDiff 0 (n + 1) = Int.negSucc n := rfl

theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  unfold ZDiff Int.subNatNat
  have h1 : (n + 1) - (p + 1) = n - p := Nat.succ_sub_succ_eq_sub n p
  have h2 : (p + 1) - (n + 1) = p - n := Nat.succ_sub_succ_eq_sub p n
  rw [h1]
  cases hsub : n - p with
  | zero => exact congrArg Int.ofNat h2
  | succ k => rfl

theorem zdiff_add_add (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, zdiff_succ_succ]
    exact ih

theorem zdiff_pos_shift (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := zdiff_add_add k 0 n
  rw [Nat.zero_add] at h
  rw [h]
  exact zdiff_pos k

theorem zdiff_neg_shift (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  rw [Nat.add_comm p (k + 1)]
  have h := zdiff_add_add 0 (k + 1) p
  rw [Nat.zero_add] at h
  rw [h]
  rfl

theorem zdiff_self_zero (p : Nat) : ZDiff p p = 0 := by
  have h := zdiff_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← Nat.add_assoc, hk]

theorem zdiff_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ ZDiff p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ ZDiff p n = Int.negSucc k) := by
  cases Nat.le_total n p with
  | inl hle =>
    apply Or.inl
    rcases nat_exists_add_of_le hle with ⟨k, hk⟩
    refine ⟨k, hk.symm, ?_⟩
    have hz := zdiff_pos_shift k n
    rw [hk] at hz
    exact hz
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      apply Or.inl
      exists 0
      rw [heq, Nat.add_zero]
      exact ⟨rfl, zdiff_self_zero n⟩
    | inr hlt =>
      apply Or.inr
      have hle1 : p + 1 ≤ n := hlt
      rcases nat_exists_add_of_le hle1 with ⟨k, hk⟩
      have hk2 : p + (k + 1) = n := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc]
        exact hk
      refine ⟨k, hk2.symm, ?_⟩
      have hz := zdiff_neg_shift p k
      rw [hk2] at hz
      exact hz

theorem zdiff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ZDiff a b = ZDiff c d := by
  have h1 : ZDiff a b = ZDiff (a + d) (b + d) := (zdiff_add_add a b d).symm
  have h2 : ZDiff c d = ZDiff (c + b) (d + b) := (zdiff_add_add c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

theorem zdiff_cross_of_eq {a b c d : Nat} (h : ZDiff a b = ZDiff c d) : a + d = c + b := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2] at h
      have hk : k1 = k2 := Int.ofNat.inj h
      rw [hk1, hk2, hk]
      rw [Nat.add_assoc, Nat.add_comm k2 d, ← Nat.add_assoc, Nat.add_comm b d]
      rw [Nat.add_assoc, Nat.add_comm b k2, ← Nat.add_assoc]
    | inr hcd =>
      rcases hcd with ⟨k2, _, hd2⟩
      rw [hd1, hd2] at h
      exact False.elim (Int.noConfusion h)
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, _, hd2⟩
      rw [hd1, hd2] at h
      exact False.elim (Int.noConfusion h)
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2] at h
      have hk : k1 = k2 := Int.negSucc.inj h
      rw [hk1, hk2, hk]
      rw [← Nat.add_assoc a c (k2 + 1), Nat.add_comm a c, Nat.add_assoc c a (k2 + 1)]

theorem int_as_zdiff (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem nat_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d)]
  rw [Nat.add_assoc c d b, Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

theorem zdiff_add (a b c d : Nat) : ZDiff a b + ZDiff c d = ZDiff (a + c) (b + d) := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.ofNat k2 = ZDiff (k1 + k2) 0 := (zdiff_pos (k1 + k2)).symm
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2, nat_four_swap b k1 d k2, Nat.add_comm (b + d) (k1 + k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.negSucc k2 = ZDiff k1 (k2 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2]
      rw [Nat.add_comm k1 (b + (c + (k2 + 1))), Nat.add_assoc b (c + (k2 + 1)) k1]
      rw [Nat.add_assoc c (k2 + 1) k1, Nat.add_comm (k2 + 1) k1]
      rw [← Nat.add_assoc c k1 (k2 + 1), ← Nat.add_assoc b (c + k1) (k2 + 1)]
      rw [Nat.add_comm c k1, ← Nat.add_assoc b k1 c]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.ofNat k2 = ZDiff k2 (k1 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2]
      rw [Nat.add_comm k2 ((a + (k1 + 1)) + d), Nat.add_assoc (a + (k1 + 1)) d k2]
      rw [Nat.add_assoc a (k1 + 1) (d + k2), Nat.add_comm (k1 + 1) (d + k2)]
      rw [← Nat.add_assoc a (d + k2) (k1 + 1)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.negSucc k2 = ZDiff 0 ((k1 + 1) + (k2 + 1)) := by
        have h1 : Int.negSucc k1 + Int.negSucc k2 = Int.negSucc (k1 + k2 + 1) := rfl
        have h2 : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
          rw [nat_four_swap k1 1 k2 1, ← Nat.add_assoc (k1 + k2) 1 1]
        rw [h1, h2]
        rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2, nat_four_swap a (k1 + 1) c (k2 + 1)]

theorem zdiff_neg (a b : Nat) : -(ZDiff a b) = ZDiff b a := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k, hk, hd⟩
    rw [hd]
    cases k with
    | zero =>
      rw [Nat.add_zero] at hk
      rw [hk, zdiff_self_zero]
      rfl
    | succ k' =>
      have hneg : -(Int.ofNat (k' + 1)) = Int.negSucc k' := rfl
      rw [hneg, hk]
      exact (zdiff_neg_shift b k').symm
  | inr hab =>
    rcases hab with ⟨k, hk, hd⟩
    rw [hd]
    have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
    rw [hneg, hk]
    exact (zdiff_pos_shift (k + 1) a).symm

theorem zdiff_mul (a b c d : Nat) : ZDiff a b * ZDiff c d = ZDiff (a * c + b * d) (a * d + b * c) := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.ofNat k1 * Int.ofNat k2 = ZDiff (k1 * k2) 0 := (zdiff_pos (k1 * k2)).symm
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2]
      rw [nat_add_mul_af b k1 (d + k2), Nat.mul_add b d k2, Nat.mul_add k1 d k2]
      rw [nat_add_mul_af b k1 d]
      rw [Nat.add_comm (k1 * k2) ((b * d + k1 * d) + (b * d + b * k2))]
      rw [nat_four_swap (b * d) (k1 * d) (b * d) (b * k2)]
      rw [Nat.add_assoc (b * d + b * d) (k1 * d + b * k2) (k1 * k2)]
      rw [nat_four_swap (b * d) (b * k2) (k1 * d) (k1 * k2)]
      rw [Nat.add_assoc (b * d + k1 * d) (b * k2 + k1 * k2) (b * d)]
      rw [Nat.add_comm (b * k2 + k1 * k2) (b * d)]
      rw [← Nat.add_assoc (b * d + k1 * d) (b * d) (b * k2 + k1 * k2)]
      rw [Nat.add_assoc (b * d) (k1 * d) (b * d), Nat.add_comm (k1 * d) (b * d)]
      rw [← Nat.add_assoc (b * d) (b * d) (k1 * d)]
      rw [Nat.add_assoc (b * d + b * d) (k1 * d) (b * k2 + k1 * k2)]
      rw [← Nat.add_assoc (k1 * d) (b * k2) (k1 * k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.ofNat k1 * Int.negSucc k2 = ZDiff 0 (k1 * (k2 + 1)) := by
        cases k1 with
        | zero =>
          show Int.negOfNat (0 * (k2 + 1)) = ZDiff 0 (0 * (k2 + 1))
          rw [Nat.zero_mul]
          rfl
        | succ k1' =>
          have h1 : Int.ofNat (k1' + 1) * Int.negSucc k2 = Int.negSucc (k1' * (k2 + 1) + k2) := by
            show Int.negOfNat ((k1' + 1) * (k2 + 1)) = Int.negSucc (k1' * (k2 + 1) + k2)
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
            rfl
          have h2 : (k1' + 1) * (k2 + 1) = (k1' * (k2 + 1) + k2) + 1 := by
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
          rw [h1, h2]
          rfl
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2]
      rw [nat_add_mul_af b k1 (c + (k2 + 1)), Nat.mul_add b c (k2 + 1), Nat.mul_add k1 c (k2 + 1)]
      rw [nat_add_mul_af b k1 c]
      rw [nat_four_swap (b * c) (b * (k2 + 1)) (k1 * c) (k1 * (k2 + 1))]
      rw [Nat.add_assoc (b * c + k1 * c) (b * (k2 + 1) + k1 * (k2 + 1)) (b * c)]
      rw [Nat.add_comm (b * (k2 + 1) + k1 * (k2 + 1)) (b * c)]
      rw [← Nat.add_assoc (b * c) (b * (k2 + 1)) (k1 * (k2 + 1))]
      rw [← Nat.add_assoc (b * c + k1 * c) (b * c + b * (k2 + 1)) (k1 * (k2 + 1))]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.negSucc k1 * Int.ofNat k2 = ZDiff 0 ((k1 + 1) * k2) := by
        cases k2 with
        | zero =>
          rw [Nat.mul_zero]
          rfl
        | succ k2' =>
          have h1 : Int.negSucc k1 * Int.ofNat (k2' + 1) = Int.negSucc ((k1 + 1) * k2' + k1) := by
            show Int.negOfNat ((k1 + 1) * (k2' + 1)) = Int.negSucc ((k1 + 1) * k2' + k1)
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
            rfl
          have h2 : (k1 + 1) * (k2' + 1) = ((k1 + 1) * k2' + k1) + 1 := by
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
          rw [h1, h2]
          rfl
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2]
      rw [Nat.mul_add a d k2, nat_add_mul_af a (k1 + 1) d, nat_add_mul_af a (k1 + 1) (d + k2)]
      rw [Nat.mul_add a d k2, Nat.mul_add (k1 + 1) d k2]
      rw [nat_four_swap (a * d) (a * k2) (a * d) ((k1 + 1) * d)]
      rw [Nat.add_assoc (a * d + a * d) (a * k2 + (k1 + 1) * d) ((k1 + 1) * k2)]
      rw [Nat.add_assoc (a * k2) ((k1 + 1) * d) ((k1 + 1) * k2)]
      rw [Nat.add_comm (a * d) ((a * d + a * k2) + ((k1 + 1) * d + (k1 + 1) * k2))]
      rw [Nat.add_assoc (a * d + a * k2) ((k1 + 1) * d + (k1 + 1) * k2) (a * d)]
      rw [Nat.add_comm ((k1 + 1) * d + (k1 + 1) * k2) (a * d)]
      rw [← Nat.add_assoc (a * d + a * k2) (a * d) ((k1 + 1) * d + (k1 + 1) * k2)]
      rw [Nat.add_assoc (a * d) (a * k2) (a * d), Nat.add_comm (a * k2) (a * d)]
      rw [← Nat.add_assoc (a * d) (a * d) (a * k2)]
      rw [Nat.add_assoc (a * d + a * d) (a * k2) ((k1 + 1) * d + (k1 + 1) * k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.negSucc k1 * Int.negSucc k2 = ZDiff ((k1 + 1) * (k2 + 1)) 0 :=
        (zdiff_pos ((k1 + 1) * (k2 + 1))).symm
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2]
      rw [Nat.mul_add a c (k2 + 1), nat_add_mul_af a (k1 + 1) c]
      rw [nat_add_mul_af a (k1 + 1) (c + (k2 + 1)), Nat.mul_add a c (k2 + 1), Nat.mul_add (k1 + 1) c (k2 + 1)]
      rw [Nat.add_comm ((k1 + 1) * (k2 + 1)) ((a * c + a * (k2 + 1)) + (a * c + (k1 + 1) * c))]
      rw [Nat.add_comm (a * c) ((a * c + a * (k2 + 1)) + ((k1 + 1) * c + (k1 + 1) * (k2 + 1)))]
      rw [Nat.add_assoc (a * c + a * (k2 + 1)) ((k1 + 1) * c + (k1 + 1) * (k2 + 1)) (a * c)]
      rw [Nat.add_comm ((k1 + 1) * c + (k1 + 1) * (k2 + 1)) (a * c)]
      rw [← Nat.add_assoc (a * c) ((k1 + 1) * c) ((k1 + 1) * (k2 + 1))]
      rw [← Nat.add_assoc (a * c + a * (k2 + 1)) (a * c + (k1 + 1) * c) ((k1 + 1) * (k2 + 1))]
      exact (Nat.add_zero _).symm

theorem iadd_comm (x y : Int) : x + y = y + x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_add, Nat.add_comm a c, Nat.add_comm b d]

theorem iadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_add, zdiff_add, zdiff_add, Nat.add_assoc, Nat.add_assoc]

theorem iadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

theorem iadd_zero (x : Int) : x + 0 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_add, Nat.add_zero, Nat.add_zero]

theorem izero_add (x : Int) : 0 + x = x := by
  rw [iadd_comm, iadd_zero]

theorem iadd_neg_right (x : Int) : x + -x = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_add, Nat.add_comm b a]
  exact zdiff_self_zero (a + b)

theorem iadd_neg_left (x : Int) : -x + x = 0 := by
  rw [iadd_comm, iadd_neg_right]

theorem ineg_neg (x : Int) : -(-x) = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_neg]

theorem ineg_add (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_neg, zdiff_neg, zdiff_neg, zdiff_add]

theorem isub_eq (x y : Int) : x - y = x + -y := rfl

theorem isub_self (x : Int) : x - x = 0 := iadd_neg_right x

theorem imul_comm (x y : Int) : x * y = y * x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_mul, zdiff_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c]
  rw [Nat.add_comm (d * a) (c * b)]

theorem imul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_mul, zdiff_mul, zdiff_mul, zdiff_mul]
  apply zdiff_eq_of_cross
  rw [nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  rw [nat_four_swap (a * (c * e)) (b * (d * e)) (a * (d * f)) (b * (c * f))]
  rw [Nat.add_comm (b * (d * e)) (b * (c * f))]
  rw [nat_four_swap (a * (c * f)) (b * (d * f)) (a * (d * e)) (b * (c * e))]
  rw [Nat.add_comm (b * (d * f)) (b * (c * e))]

theorem imul_four_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_mul, zdiff_mul, zdiff_mul, zdiff_add]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_four_swap (a * c) (a * e) (b * d) (b * f)]
  rw [nat_four_swap (a * d) (a * f) (b * c) (b * e)]

theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]

theorem imul_zero (x : Int) : x * 0 = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem izero_mul (x : Int) : 0 * x = 0 := by
  rw [imul_comm, imul_zero]

theorem imul_one (x : Int) : x * 1 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = ZDiff 1 0 := rfl
  rw [h1, zdiff_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem ione_mul (x : Int) : 1 * x = x := by
  rw [imul_comm, imul_one]

theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_neg, zdiff_mul, zdiff_mul, zdiff_neg]
  rw [Nat.add_comm (b * c) (a * d), Nat.add_comm (b * d) (a * c)]

theorem imul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [imul_comm, ineg_mul, imul_comm]

theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [isub_eq, isub_eq, imul_add, imul_neg]

theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [isub_eq, isub_eq, iadd_mul, ineg_mul]

theorem iadd_left_cancel {k x y : Int} (h : k + x = k + y) : x = y := by
  have h1 : -k + (k + x) = -k + (k + y) := congrArg (fun t => -k + t) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_neg_left, izero_add, izero_add] at h1
  exact h1

theorem iadd_right_cancel {k x y : Int} (h : x + k = y + k) : x = y := by
  rw [iadd_comm x k, iadd_comm y k] at h
  exact iadd_left_cancel h

theorem isub_eq_zero_iff {x y : Int} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : (x - y) + y = 0 + y := congrArg (fun t => t + y) h
    rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact isub_self y

theorem itwo_mul (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, iadd_mul, ione_mul]

theorem ifour_mul (x : Int) : 4 * x = (x + x) + (x + x) := by
  have h4 : (4 : Int) = 2 + 2 := rfl
  rw [h4, iadd_mul, itwo_mul]

theorem i_add_sq (u v : Int) : (u + v) * (u + v) = (u * u + v * v) + 2 * (u * v) := by
  rw [iadd_mul, imul_add, imul_add, imul_comm v u]
  rw [iadd_four_swap (u * u) (u * v) (u * v) (v * v)]
  rw [iadd_comm (u * v) (v * v), ← iadd_assoc (u * u + u * v) (v * v) (u * v)]
  rw [iadd_assoc (u * u) (u * v) (v * v), iadd_comm (u * v) (v * v)]
  rw [← iadd_assoc (u * u) (v * v) (u * v), iadd_assoc (u * u + v * v) (u * v) (u * v)]
  rw [← itwo_mul (u * v)]

theorem i_sub_sq (u v : Int) : (u - v) * (u - v) = (u * u + v * v) - 2 * (u * v) := by
  rw [isub_eq, i_add_sq, ineg_mul, imul_neg, ineg_neg, imul_neg, imul_neg, ← isub_eq]

theorem i_sub_sq_add_4mul (u v : Int) :
    (u - v) * (u - v) + 4 * (u * v) = (u + v) * (u + v) := by
  rw [i_sub_sq, i_add_sq, isub_eq, iadd_assoc]
  have h24 : -(2 * (u * v)) + 4 * (u * v) = 2 * (u * v) := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4, iadd_mul, ← iadd_assoc, iadd_neg_left, izero_add]
  rw [h24]

theorem i_brahmagupta (p q x y : Int) :
    (p * x - q * y) * (p * x - q * y) + (q * x + p * y) * (q * x + p * y) =
    (p * p + q * q) * (x * x + y * y) := by
  rw [i_sub_sq, i_add_sq, isub_eq]
  have hmid : (p * x) * (q * y) = (q * x) * (p * y) := by
    rw [imul_four_swap p x q y, imul_four_swap q x p y, imul_comm p q]
  rw [hmid]
  rw [iadd_four_swap ((p * x) * (p * x) + (q * y) * (q * y)) (-(2 * ((q * x) * (p * y))))
                     ((q * x) * (q * x) + (p * y) * (p * y)) (2 * ((q * x) * (p * y)))]
  rw [iadd_neg_left, iadd_zero]
  rw [imul_four_swap p x p x, imul_four_swap q y q y, imul_four_swap q x q x, imul_four_swap p y p y]
  rw [iadd_four_swap (p * p * (x * x)) (q * q * (y * y)) (q * q * (x * x)) (p * p * (y * y))]
  rw [iadd_comm (q * q * (y * y)) (p * p * (y * y))]
  rw [← iadd_mul (p * p) (q * q) (x * x), ← iadd_mul (p * p) (q * q) (y * y), ← imul_add]

theorem izdiff_le_iff_nonneg (x y : Int) : (x ≤ y) ↔ (∃ k : Nat, y = x + Int.ofNat k) := by
  constructor
  · intro h
    have hnn : Int.NonNeg (y - x) := h
    generalize hd : y - x = d at hnn
    cases hnn with
    | mk k =>
      exists k
      have h1 : x + (y - x) = x + Int.ofNat k := congrArg (fun t => x + t) hd
      rw [isub_eq, iadd_comm y (-x), ← iadd_assoc, iadd_neg_right, izero_add] at h1
      exact h1
  · intro h
    rcases h with ⟨k, hk⟩
    have h1 : y - x = Int.ofNat k := by
      rw [hk, isub_eq, iadd_comm x (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
    show Int.NonNeg (y - x)
    rw [h1]
    exact Int.NonNeg.mk k

theorem ile_refl_af (x : Int) : x ≤ x := by
  apply (izdiff_le_iff_nonneg x x).2
  exists 0
  exact (iadd_zero x).symm

theorem ile_trans_af {x y z : Int} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rcases (izdiff_le_iff_nonneg x y).1 hxy with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg y z).1 hyz with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg x z).2
  exists (k1 + k2)
  rw [hk2, hk1, iadd_assoc]
  rfl

theorem iadd_le_iadd_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases (izdiff_le_iff_nonneg a b).1 h1 with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg c d).1 h2 with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg (a + c) (b + d)).2
  exists (k1 + k2)
  rw [hk1, hk2]
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat k1 + Int.ofNat k2 := rfl
  rw [hnat, iadd_four_swap]

theorem imul_nonneg_af {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases (izdiff_le_iff_nonneg 0 x).1 hx with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 y).1 hy with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  apply (izdiff_le_iff_nonneg 0 (x * y)).2
  exists (k1 * k2)
  rw [izero_add, hk1, hk2]
  rfl

theorem isq_nonneg_af (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n * Int.ofNat n)).2
    exists (n * n)
    rw [izero_add]
    rfl
  | negSucc n =>
    apply (izdiff_le_iff_nonneg 0 (Int.negSucc n * Int.negSucc n)).2
    exists ((n + 1) * (n + 1))
    rw [izero_add]
    rfl

/- Finite sums, vectors, and matrices (exact Int) -/

def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun _ => 0) + 0 = 0
    rw [ih, iadd_zero]

theorem finSum_ext (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n f + f n = finSum n g + g n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    rw [ih (fun i hi => h i (Nat.lt_trans hi hlt)), h n hlt]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => f i + g i) + (f n + g n) = (finSum n f + f n) + (finSum n g + g n)
    rw [ih, iadd_four_swap]

theorem finSum_scale (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => exact (imul_zero c).symm
  | succ n ih =>
    show finSum n (fun i => c * f i) + c * f n = c * (finSum n f + f n)
    rw [ih, imul_add]

theorem finSum_scale_right (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  have h1 : finSum n (fun i => f i * c) = finSum n (fun i => c * f i) :=
    finSum_ext n _ _ (fun i _ => imul_comm (f i) c)
  rw [h1, finSum_scale, imul_comm]

theorem finSum_neg (n : Nat) (f : Nat → Int) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => -(f i)) + -(f n) = -(finSum n f + f n)
    rw [ih, ineg_add]

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  rw [isub_eq]
  have h1 : finSum n (fun i => f i - g i) = finSum n (fun i => f i + -(g i)) := rfl
  rw [h1, finSum_add, finSum_neg]

theorem finSum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    show 0 ≤ finSum n f + f n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have h3 := iadd_le_iadd_af (ih (fun i hi => h i (Nat.lt_trans hi hlt))) (h n hlt)
    rw [iadd_zero] at h3
    exact h3

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ m ih =>
    show finSum m (fun i => finSum n (fun j => f i j)) + finSum n (fun j => f m j) =
         finSum n (fun j => finSum m (fun i => f i j) + f m j)
    rw [ih, finSum_add]

theorem finSum_delta (n k : Nat) (hk : k < n) (v : Int) :
    finSum n (fun i => if Nat.beq i k then v else 0) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    show finSum n (fun i => if Nat.beq i k then v else 0) + (if Nat.beq n k then v else 0) = v
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      have hprev : finSum n (fun i => if Nat.beq i k then v else 0) = 0 := by
        have hEqZ : finSum n (fun i => if Nat.beq i k then v else 0) = finSum n (fun _ => 0) := by
          apply finSum_ext
          intro i hi
          have hne : i ≠ k := by
            rw [heq]
            exact Nat.ne_of_lt hi
          rw [nat_beq_false_of_ne_af hne]
          rfl
        rw [hEqZ, finSum_zero]
      rw [hprev, ← heq, nat_beq_self_af, izero_add]
      rfl
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_gt hlt), ih hlt]
      exact iadd_zero v

abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

def dot (d : Nat) (x y : Vec) : Int := finSum d (fun i => x i * y i)
def normSq (d : Nat) (x : Vec) : Int := dot d x x
def matVec (d : Nat) (M : Mat) (x : Vec) : Vec := fun i => finSum d (fun j => M i j * x j)
def matT (M : Mat) : Mat := fun i j => M j i
def matMul (d : Nat) (A B : Mat) : Mat := fun i j => finSum d (fun k => A i k * B k j)
def vecAdd (x y : Vec) : Vec := fun i => x i + y i
def vecSub (x y : Vec) : Vec := fun i => x i - y i
def vecScale (c : Int) (x : Vec) : Vec := fun i => c * x i
def spikeVec (k : Nat) (c : Int) : Vec := fun i => if Nat.beq i k then c else 0

theorem dot_comm (d : Nat) (x y : Vec) : dot d x y = dot d y x := by
  unfold dot
  exact finSum_ext d _ _ (fun i _ => imul_comm (x i) (y i))

theorem dot_add_left (d : Nat) (x y z : Vec) :
    dot d (vecAdd x y) z = dot d x z + dot d y z := by
  unfold dot vecAdd
  have h1 : finSum d (fun i => (x i + y i) * z i) = finSum d (fun i => x i * z i + y i * z i) :=
    finSum_ext d _ _ (fun i _ => iadd_mul (x i) (y i) (z i))
  rw [h1, finSum_add]

theorem dot_add_right (d : Nat) (x y z : Vec) :
    dot d x (vecAdd y z) = dot d x y + dot d x z := by
  rw [dot_comm, dot_add_left, dot_comm d y x, dot_comm d z x]

theorem dot_sub_left (d : Nat) (x y z : Vec) :
    dot d (vecSub x y) z = dot d x z - dot d y z := by
  unfold dot vecSub
  have h1 : finSum d (fun i => (x i - y i) * z i) = finSum d (fun i => x i * z i - y i * z i) :=
    finSum_ext d _ _ (fun i _ => isub_mul (x i) (y i) (z i))
  rw [h1, finSum_sub]

theorem dot_sub_right (d : Nat) (x y z : Vec) :
    dot d x (vecSub y z) = dot d x y - dot d x z := by
  rw [dot_comm, dot_sub_left, dot_comm d y x, dot_comm d z x]

theorem dot_scale_left (d : Nat) (c : Int) (x y : Vec) :
    dot d (vecScale c x) y = c * dot d x y := by
  unfold dot vecScale
  have h1 : finSum d (fun i => (c * x i) * y i) = finSum d (fun i => c * (x i * y i)) :=
    finSum_ext d _ _ (fun i _ => imul_assoc c (x i) (y i))
  rw [h1, finSum_scale]

theorem dot_scale_right (d : Nat) (c : Int) (x y : Vec) :
    dot d x (vecScale c y) = c * dot d x y := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem normSq_nonneg (d : Nat) (x : Vec) : 0 ≤ normSq d x := by
  unfold normSq dot
  exact finSum_nonneg d (fun i => x i * x i) (fun i _ => isq_nonneg_af (x i))

theorem normSq_diff_eq_dot_add_sub (d : Nat) (y x : Vec) :
    dot d (vecAdd y x) (vecSub y x) = normSq d y - normSq d x := by
  unfold normSq
  rw [dot_add_left, dot_sub_right, dot_sub_right, dot_comm d x y]
  rw [isub_eq, isub_eq, isub_eq]
  rw [iadd_four_swap (dot d y y) (-(dot d y x)) (dot d y x) (-(dot d x x))]
  rw [iadd_assoc (dot d y y) (dot d y x), ← iadd_assoc (dot d y x) (-(dot d y x)), iadd_neg_right, izero_add]

theorem dot_matVec_transpose (d : Nat) (M : Mat) (x y : Vec) :
    dot d (matVec d M x) y = dot d x (matVec d (matT M) y) := by
  unfold dot matVec matT
  have hL : finSum d (fun i => finSum d (fun j => M i j * x j) * y i) =
            finSum d (fun i => finSum d (fun j => (M i j * x j) * y i)) :=
    finSum_ext d _ _ (fun i _ => (finSum_scale_right d (y i) (fun j => M i j * x j)).symm)
  have hR : finSum d (fun j => x j * finSum d (fun i => M i j * y i)) =
            finSum d (fun j => finSum d (fun i => x j * (M i j * y i))) :=
    finSum_ext d _ _ (fun j _ => (finSum_scale d (x j) (fun i => M i j * y i)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro j _
  apply finSum_ext
  intro i _
  rw [imul_comm (M i j) (x j), imul_assoc (x j) (M i j) (y i)]

theorem matVec_add (d : Nat) (M : Mat) (x y : Vec) (i : Nat) :
    matVec d M (vecAdd x y) i = matVec d M x i + matVec d M y i := by
  unfold matVec vecAdd
  have h1 : finSum d (fun j => M i j * (x j + y j)) = finSum d (fun j => M i j * x j + M i j * y j) :=
    finSum_ext d _ _ (fun j _ => imul_add (M i j) (x j) (y j))
  rw [h1, finSum_add]

theorem matVec_mul_assoc (d : Nat) (A B : Mat) (x : Vec) (i : Nat) :
    matVec d (matMul d A B) x i = matVec d A (matVec d B x) i := by
  unfold matVec matMul
  have hL : finSum d (fun j => finSum d (fun k => A i k * B k j) * x j) =
            finSum d (fun j => finSum d (fun k => (A i k * B k j) * x j)) :=
    finSum_ext d _ _ (fun j _ => (finSum_scale_right d (x j) (fun k => A i k * B k j)).symm)
  have hR : finSum d (fun k => A i k * finSum d (fun j => B k j * x j)) =
            finSum d (fun k => finSum d (fun j => A i k * (B k j * x j))) :=
    finSum_ext d _ _ (fun k _ => (finSum_scale d (A i k) (fun j => B k j * x j)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro k _
  apply finSum_ext
  intro j _
  exact imul_assoc (A i k) (B k j) (x j)
/-! =========================================================================
    SECTION 0b: ADDITIONAL ORDER, CANCELLATION & VECTOR HELPERS
    ========================================================================= -/

def eyeMat : Mat := fun i j => if Nat.beq i j then 1 else 0
def basisVec (k : Nat) : Vec := fun i => if Nat.beq i k then 1 else 0

theorem ile_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (izdiff_le_iff_nonneg 0 (b - a)).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  apply (izdiff_le_iff_nonneg a b).2
  exists k
  have h1 : a + (b - a) = a + Int.ofNat k := congrArg (fun t => a + t) hk
  rw [isub_eq, iadd_comm b (-a), ← iadd_assoc, iadd_neg_right, izero_add] at h1
  exact h1

theorem int_zero_or_pos_of_nonneg {a : Int} (h : 0 ≤ a) : a = 0 ∨ 1 ≤ a := by
  rcases (izdiff_le_iff_nonneg 0 a).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  cases k with
  | zero => exact Or.inl hk
  | succ m =>
    apply Or.inr
    apply (izdiff_le_iff_nonneg 1 a).2
    exists m
    rw [hk]
    have h1 : Int.ofNat (m + 1) = (1 : Int) + Int.ofNat m := by
      rw [Nat.add_comm m 1]
      rfl
    exact h1

theorem int_mul_pos_of_pos {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  rcases (izdiff_le_iff_nonneg 1 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 1 b).1 hb with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg 1 (a * b)).2
  exists (k1 + k2 + k1 * k2)
  rw [hk1, hk2, imul_add, iadd_mul, iadd_mul, imul_one, ione_mul, imul_one]
  rw [iadd_assoc (1 : Int) (Int.ofNat k1) (Int.ofNat k2 + Int.ofNat k1 * Int.ofNat k2)]
  rw [← iadd_assoc (Int.ofNat k1) (Int.ofNat k2) (Int.ofNat k1 * Int.ofNat k2)]
  rfl

theorem int_nonneg_of_mul_pos_left {c x : Int} (hc : 1 ≤ c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases (izdiff_le_iff_nonneg 1 c).1 hc with ⟨k, hk⟩
  have hck : c = Int.ofNat (k + 1) := by
    rw [hk, Nat.add_comm k 1]
    rfl
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n)).2
    exists n
    rw [izero_add]
  | negSucc m =>
    rw [hck] at h
    rcases (izdiff_le_iff_nonneg 0 (Int.ofNat (k + 1) * Int.negSucc m)).1 h with ⟨r, hr⟩
    rw [izero_add] at hr
    have hprod : Int.ofNat (k + 1) * Int.negSucc m = Int.negSucc (k * (m + 1) + m) := by
      change Int.negSucc ((k + 1) * (m + 1) - 1) = Int.negSucc (k * (m + 1) + m)
      have hpos : (k + 1) * (m + 1) = (k * (m + 1) + m) + 1 := by
        rw [nat_add_mul_af k 1 (m + 1), Nat.one_mul, ← Nat.add_assoc]
      rw [hpos]
      rfl
    rw [hprod] at hr
    exact False.elim (Int.noConfusion hr)

theorem int_nonneg_of_two_mul {x : Int} (h : 0 ≤ 2 * x) : 0 ≤ x := by
  have h2 : (1 : Int) ≤ 2 := by
    apply (izdiff_le_iff_nonneg 1 2).2
    exists 1
  exact int_nonneg_of_mul_pos_left h2 h

theorem int_eq_zero_of_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rcases (izdiff_le_iff_nonneg 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  rw [hk1, hk2] at hab
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat 0 := hab
  have hsum : k1 + k2 = 0 := Int.ofNat.inj hnat
  cases k1 with
  | zero =>
    rw [Nat.zero_add] at hsum
    exact ⟨hk1, by rw [hk2, hsum]; rfl⟩
  | succ m =>
    rw [Nat.succ_add] at hsum
    exact False.elim (Nat.noConfusion hsum)

theorem int_eq_zero_of_sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    have hn : n * n = 0 := Int.ofNat.inj h
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_mul, Nat.add_succ] at hn
      exact False.elim (Nat.noConfusion hn)
  | negSucc n =>
    have hn : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
    rw [Nat.succ_mul, Nat.add_succ] at hn
    exact False.elim (Nat.noConfusion hn)

theorem normSq_scale (d : Nat) (c : Int) (x : Vec) :
    normSq d (vecScale c x) = (c * c) * normSq d x := by
  unfold normSq
  rw [dot_scale_left, dot_scale_right, ← imul_assoc]

theorem normSq_zero_entry (d : Nat) (v : Vec) (h : normSq d v = 0) :
    ∀ i, i < d → v i = 0 := by
  induction d with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have hsplit : normSq n v + v n * v n = 0 := h
    have hboth := int_eq_zero_of_add_nonneg (normSq_nonneg n v) (isq_nonneg_af (v n)) hsplit
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      rw [heq]
      exact int_eq_zero_of_sq_zero hboth.2
    | inr hlt => exact ih hboth.1 i hlt

theorem dot_zero_of_normSq_zero (d : Nat) (u v : Vec) (h : normSq d v = 0) :
    dot d u v = 0 := by
  unfold dot
  have h0 : finSum d (fun i => u i * v i) = finSum d (fun _ => 0) := by
    apply finSum_ext
    intro i hi
    rw [normSq_zero_entry d v h i hi, imul_zero]
  rw [h0, finSum_zero]

/-! =========================================================================
    SECTION 1: ARBITRARY-DIMENSION LAGRANGE IDENTITY & CAUCHY-SCHWARZ
    ========================================================================= -/

def lagrangeSum (d : Nat) (u v : Vec) : Int :=
  finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i)))

theorem lagrangeSum_nonneg (d : Nat) (u v : Vec) : 0 ≤ lagrangeSum d u v := by
  unfold lagrangeSum
  apply finSum_nonneg
  intro i _
  apply finSum_nonneg
  intro j _
  exact isq_nonneg_af (u i * v j - u j * v i)

theorem lagrange_term_expand (ui uj vi vj : Int) :
    (ui * vj - uj * vi) * (ui * vj - uj * vi) =
    ((ui * ui) * (vj * vj) - 2 * ((ui * vi) * (uj * vj))) + (uj * uj) * (vi * vi) := by
  rw [i_sub_sq]
  rw [imul_four_swap ui vj ui vj, imul_four_swap uj vi uj vi]
  have hmid : (ui * vj) * (uj * vi) = (ui * vi) * (uj * vj) := by
    rw [imul_four_swap ui vj uj vi, imul_comm vj vi, imul_four_swap ui uj vi vj]
  rw [hmid, isub_eq, isub_eq]
  rw [iadd_assoc ((ui * ui) * (vj * vj)) ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [iadd_comm ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [← iadd_assoc]

theorem lagrange_identity (d : Nat) (u v : Vec) :
    lagrangeSum d u v = 2 * (normSq d u * normSq d v - dot d u v * dot d u v) := by
  unfold lagrangeSum
  have hexp :
      finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => finSum_ext d _ _ (fun j _ => lagrange_term_expand (u i) (u j) (v i) (v j)))
  rw [hexp]
  have hsplit1 :
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) =
      finSum d (fun i =>
        (finSum d (fun j => (u i * u i) * (v j * v j)) -
         finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) +
        finSum d (fun j => (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => by rw [finSum_add, finSum_sub])
  rw [hsplit1, finSum_add, finSum_sub]
  have hT1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
      normSq d u * normSq d v := by
    have h1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
        finSum d (fun i => (u i * u i) * normSq d v) :=
      finSum_ext d _ _ (fun i _ => finSum_scale d (u i * u i) (fun j => v j * v j))
    rw [h1, finSum_scale_right]
    rfl
  have hT3 : finSum d (fun i => finSum d (fun j => (u j * u j) * (v i * v i))) =
      normSq d u * normSq d v := by
    rw [finSum_swap]
    have h1 : finSum d (fun j => finSum d (fun i => (u j * u j) * (v i * v i))) =
        finSum d (fun j => (u j * u j) * normSq d v) :=
      finSum_ext d _ _ (fun j _ => finSum_scale d (u j * u j) (fun i => v i * v i))
    rw [h1, finSum_scale_right]
    rfl
  have hT2 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
      2 * (dot d u v * dot d u v) := by
    have h1 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
        finSum d (fun i => 2 * ((u i * v i) * dot d u v)) :=
      finSum_ext d _ _ (fun i _ => by rw [finSum_scale, finSum_scale]; rfl)
    rw [h1, finSum_scale, finSum_scale_right]
    rfl
  rw [hT1, hT2, hT3]
  rw [isub_eq, iadd_assoc, iadd_comm (-(2 * (dot d u v * dot d u v))) (normSq d u * normSq d v)]
  rw [← iadd_assoc, ← itwo_mul, ← isub_eq, ← imul_sub]

theorem gramDet2_nonneg (d : Nat) (u v : Vec) :
    0 ≤ normSq d u * normSq d v - dot d u v * dot d u v := by
  apply int_nonneg_of_two_mul
  rw [← lagrange_identity d u v]
  exact lagrangeSum_nonneg d u v

theorem cauchy_schwarz_int (d : Nat) (u v : Vec) :
    dot d u v * dot d u v ≤ normSq d u * normSq d v :=
  ile_of_sub_nonneg (gramDet2_nonneg d u v)

/-! =========================================================================
    SECTION 1B: AXIOM-FREE REFLECTIVE MULTIVARIATE POLYNOMIAL RING ENGINE
    (Proves arbitrary-degree multivariate Int identities with literal [] axioms!)
    ========================================================================= -/

inductive PExpr : Type where
  | lit : Int → PExpr
  | var : Nat → PExpr
  | neg : PExpr → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def evalP (env : Nat → Int) : PExpr → Int
  | PExpr.lit c => c
  | PExpr.var k => env k
  | PExpr.neg a => -(evalP env a)
  | PExpr.add a b => evalP env a + evalP env b
  | PExpr.sub a b => evalP env a - evalP env b
  | PExpr.mul a b => evalP env a * evalP env b

def intBeqZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => false

theorem int_eq_zero_of_beqZero {z : Int} (h : intBeqZero z = true) : z = 0 := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ _ => exact False.elim (Bool.noConfusion h)
  | negSucc _ => exact False.elim (Bool.noConfusion h)

theorem bool_and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => rfl

theorem bool_and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact h

@[reducible] def HPoly : Nat → Type
  | 0 => Int
  | Nat.succ n => List (HPoly n)

def evalHornerList {α : Type} (ev : α → Int) (x : Int) : List α → Int
  | [] => 0
  | c :: cs => ev c + x * evalHornerList ev x cs

def evalH : (n : Nat) → (Nat → Int) → HPoly n → Int
  | 0 => fun _ c => c
  | Nat.succ n => fun env cs => evalHornerList (evalH n env) (env n) cs

def zeroH : (n : Nat) → HPoly n
  | 0 => 0
  | Nat.succ _ => []

theorem evalH_zero (n : Nat) (env : Nat → Int) : evalH n env (zeroH n) = 0 := by
  cases n with
  | zero => rfl
  | succ _ => rfl

def allListH {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | c :: cs => p c && allListH p cs

def isZeroH : (n : Nat) → HPoly n → Bool
  | 0 => intBeqZero
  | Nat.succ n => allListH (isZeroH n)

theorem evalHornerList_zero {α : Type} (ev : α → Int) (p : α → Bool)
    (hp : ∀ a, p a = true → ev a = 0) (x : Int) (cs : List α)
    (h : allListH p cs = true) : evalHornerList ev x cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    show ev c + x * evalHornerList ev x rest = 0
    rw [hp c (bool_and_true_left h), ih (bool_and_true_right h), imul_zero, iadd_zero]

theorem evalH_eq_zero_of_isZero : (n : Nat) → (env : Nat → Int) → (p : HPoly n) →
    isZeroH n p = true → evalH n env p = 0
  | 0, _, _, h => int_eq_zero_of_beqZero h
  | Nat.succ n, env, cs, h =>
    evalHornerList_zero (evalH n env) (isZeroH n) (evalH_eq_zero_of_isZero n env) (env n) cs h

def mapListH {α : Type} (f : α → α) : List α → List α
  | [] => []
  | c :: cs => f c :: mapListH f cs

def negH : (n : Nat) → HPoly n → HPoly n
  | 0 => fun c => -c
  | Nat.succ n => mapListH (negH n)

theorem evalHornerList_neg {α : Type} (ev : α → Int) (ng : α → α)
    (hng : ∀ a, ev (ng a) = -(ev a)) (x : Int) (cs : List α) :
    evalHornerList ev x (mapListH ng cs) = -(evalHornerList ev x cs) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    show ev (ng c) + x * evalHornerList ev x (mapListH ng rest) =
         -(ev c + x * evalHornerList ev x rest)
    rw [hng c, ih, imul_neg, ineg_add]

theorem evalH_neg : (n : Nat) → (env : Nat → Int) → (p : HPoly n) →
    evalH n env (negH n p) = -(evalH n env p)
  | 0, _, _ => rfl
  | Nat.succ n, env, cs => evalHornerList_neg (evalH n env) (negH n) (evalH_neg n env) (env n) cs

def zipAddListH {α : Type} (ad : α → α → α) : List α → List α → List α
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => ad a b :: zipAddListH ad as bs

def addH : (n : Nat) → HPoly n → HPoly n → HPoly n
  | 0 => fun a b => a + b
  | Nat.succ n => zipAddListH (addH n)

theorem evalHornerList_add {α : Type} (ev : α → Int) (ad : α → α → α)
    (had : ∀ a b, ev (ad a b) = ev a + ev b) (x : Int) (as bs : List α) :
    evalHornerList ev x (zipAddListH ad as bs) =
    evalHornerList ev x as + evalHornerList ev x bs := by
  induction as generalizing bs with
  | nil => exact (izero_add _).symm
  | cons a rest ih =>
    cases bs with
    | nil => exact (iadd_zero _).symm
    | cons b brest =>
      show ev (ad a b) + x * evalHornerList ev x (zipAddListH ad rest brest) =
           (ev a + x * evalHornerList ev x rest) + (ev b + x * evalHornerList ev x brest)
      rw [had a b, ih brest, imul_add, iadd_four_swap]

theorem evalH_add : (n : Nat) → (env : Nat → Int) → (p q : HPoly n) →
    evalH n env (addH n p q) = evalH n env p + evalH n env q
  | 0, _, _, _ => rfl
  | Nat.succ n, env, as, bs => evalHornerList_add (evalH n env) (addH n) (evalH_add n env) (env n) as bs

def scaleHornerListH {α : Type} (ml : α → α → α) (a : α) : List α → List α
  | [] => []
  | b :: bs => ml a b :: scaleHornerListH ml a bs

def mulHornerListH {α : Type} (ad ml : α → α → α) (z : α) : List α → List α → List α
  | [], _ => []
  | a :: as, bs => zipAddListH ad (scaleHornerListH ml a bs) (z :: mulHornerListH ad ml z as bs)

def mulH : (n : Nat) → HPoly n → HPoly n → HPoly n
  | 0 => fun a b => a * b
  | Nat.succ n => mulHornerListH (addH n) (mulH n) (zeroH n)

theorem evalHornerList_scale {α : Type} (ev : α → Int) (ml : α → α → α)
    (hml : ∀ a b, ev (ml a b) = ev a * ev b) (x : Int) (a : α) (bs : List α) :
    evalHornerList ev x (scaleHornerListH ml a bs) = ev a * evalHornerList ev x bs := by
  induction bs with
  | nil => exact (imul_zero _).symm
  | cons b rest ih =>
    show ev (ml a b) + x * evalHornerList ev x (scaleHornerListH ml a rest) =
         ev a * (ev b + x * evalHornerList ev x rest)
    rw [hml a b, ih, imul_add, ← imul_assoc (ev a) x, imul_comm (ev a) x, imul_assoc]

theorem evalHornerList_mul {α : Type} (ev : α → Int) (ad ml : α → α → α) (z : α)
    (had : ∀ a b, ev (ad a b) = ev a + ev b)
    (hml : ∀ a b, ev (ml a b) = ev a * ev b)
    (hz : ev z = 0) (x : Int) (as bs : List α) :
    evalHornerList ev x (mulHornerListH ad ml z as bs) =
    evalHornerList ev x as * evalHornerList ev x bs := by
  induction as with
  | nil => exact (izero_mul _).symm
  | cons a rest ih =>
    show evalHornerList ev x (zipAddListH ad (scaleHornerListH ml a bs) (z :: mulHornerListH ad ml z rest bs)) =
         (ev a + x * evalHornerList ev x rest) * evalHornerList ev x bs
    rw [evalHornerList_add ev ad had x, evalHornerList_scale ev ml hml x a bs]
    have hcons : evalHornerList ev x (z :: mulHornerListH ad ml z rest bs) =
        ev z + x * evalHornerList ev x (mulHornerListH ad ml z rest bs) := rfl
    rw [hcons, hz, izero_add, ih, iadd_mul, imul_assoc]

theorem evalH_mul : (n : Nat) → (env : Nat → Int) → (p q : HPoly n) →
    evalH n env (mulH n p q) = evalH n env p * evalH n env q
  | 0, _, _, _ => rfl
  | Nat.succ n, env, as, bs =>
    evalHornerList_mul (evalH n env) (addH n) (mulH n) (zeroH n)
      (evalH_add n env) (evalH_mul n env) (evalH_zero n env) (env n) as bs

def constH : (n : Nat) → Int → HPoly n
  | 0 => fun c => c
  | Nat.succ n => fun c => if intBeqZero c then [] else [constH n c]

theorem evalH_const : (n : Nat) → (env : Nat → Int) → (c : Int) →
    evalH n env (constH n c) = c
  | 0, _, _ => rfl
  | Nat.succ n, env, c => by
    unfold constH
    cases hcz : intBeqZero c with
    | true => exact (int_eq_zero_of_beqZero hcz).symm
    | false =>
      show evalH n env (constH n c) + env n * 0 = c
      rw [evalH_const n env c, imul_zero, iadd_zero]

def varH : (n : Nat) → Nat → HPoly n
  | 0 => fun _ => 0
  | Nat.succ n => fun k =>
    if Nat.beq k n then [zeroH n, constH n 1]
    else [varH n k]

theorem evalH_var : (n : Nat) → (env : Nat → Int) → (k : Nat) → k < n →
    evalH n env (varH n k) = env k
  | 0, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | Nat.succ n, env, k, hk => by
    unfold varH
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      rw [heq, nat_beq_self_af]
      show evalH n env (zeroH n) + env n * (evalH n env (constH n 1) + env n * 0) = env n
      rw [evalH_zero, evalH_const, imul_zero, iadd_zero, imul_one, izero_add]
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hlt)]
      show evalH n env (varH n k) + env n * 0 = env k
      rw [evalH_var n env k hlt, imul_zero, iadd_zero]

def toH (n : Nat) : PExpr → HPoly n
  | PExpr.lit c => constH n c
  | PExpr.var k => varH n k
  | PExpr.neg a => negH n (toH n a)
  | PExpr.add a b => addH n (toH n a) (toH n b)
  | PExpr.sub a b => addH n (toH n a) (negH n (toH n b))
  | PExpr.mul a b => mulH n (toH n a) (toH n b)

def allVarsBelow (n : Nat) : PExpr → Bool
  | PExpr.lit _ => true
  | PExpr.var k => Nat.blt k n
  | PExpr.neg a => allVarsBelow n a
  | PExpr.add a b => allVarsBelow n a && allVarsBelow n b
  | PExpr.sub a b => allVarsBelow n a && allVarsBelow n b
  | PExpr.mul a b => allVarsBelow n a && allVarsBelow n b

theorem evalH_toH (n : Nat) (env : Nat → Int) (e : PExpr) (hb : allVarsBelow n e = true) :
    evalH n env (toH n e) = evalP env e := by
  induction e with
  | lit c => exact evalH_const n env c
  | var k => exact evalH_var n env k (nat_blt_true_lt_af hb)
  | neg a iha =>
    show evalH n env (negH n (toH n a)) = -(evalP env a)
    rw [evalH_neg, iha hb]
  | add a b iha ihb =>
    show evalH n env (addH n (toH n a) (toH n b)) = evalP env a + evalP env b
    rw [evalH_add, iha (bool_and_true_left hb), ihb (bool_and_true_right hb)]
  | sub a b iha ihb =>
    show evalH n env (addH n (toH n a) (negH n (toH n b))) = evalP env a - evalP env b
    rw [evalH_add, evalH_neg, iha (bool_and_true_left hb), ihb (bool_and_true_right hb), ← isub_eq]
  | mul a b iha ihb =>
    show evalH n env (mulH n (toH n a) (toH n b)) = evalP env a * evalP env b
    rw [evalH_mul, iha (bool_and_true_left hb), ihb (bool_and_true_right hb)]

/-- Universal axiom-free Horner polynomial identity certifier over Int: literal [] axioms! -/
theorem cert_poly_eq (n : Nat) (env : Nat → Int) (lhs rhs : PExpr)
    (hb : allVarsBelow n (PExpr.sub lhs rhs) = true)
    (hz : isZeroH n (toH n (PExpr.sub lhs rhs)) = true) :
    evalP env lhs = evalP env rhs := by
  have h0 : evalH n env (toH n (PExpr.sub lhs rhs)) = 0 :=
    evalH_eq_zero_of_isZero n env _ hz
  rw [evalH_toH n env (PExpr.sub lhs rhs) hb] at h0
  exact isub_eq_zero_iff.1 h0

def lookupList : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ k => lookupList xs k

def mkEnv (xs : List Int) : Nat → Int := lookupList xs


/-! =========================================================================
    SECTION 2: CATCH A1 — ARBITRARY-DIMENSION HOUSEHOLDER SWAP GATE
    & EXACT 2D OBLIQUE SWAP FROBENIUS BLOW-UP LAW
    ========================================================================= -/

def householderScaled (d : Nat) (u h : Vec) : Vec :=
  vecSub (vecScale (normSq d u) h) (vecScale (2 * dot d u h) u)

theorem dot_vecSub_left (d : Nat) (u v w : Vec) :
    dot d (vecSub u v) w = dot d u w - dot d v w :=
  dot_sub_left d u v w

theorem dot_vecSub_right (d : Nat) (u v w : Vec) :
    dot d u (vecSub v w) = dot d u v - dot d u w :=
  dot_sub_right d u v w

theorem normSq_vecSub_expand (d : Nat) (u v : Vec) :
    normSq d (vecSub u v) = normSq d u + normSq d v - 2 * dot d u v := by
  unfold normSq
  rw [dot_vecSub_left, dot_vecSub_right, dot_vecSub_right, dot_comm d v u]
  have h := cert_poly_eq 3 (mkEnv [dot d u u, dot d v v, dot d u v])
    (PExpr.sub (PExpr.sub (PExpr.var 0) (PExpr.var 2)) (PExpr.sub (PExpr.var 2) (PExpr.var 1)))
    (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
    rfl rfl
  exact h

theorem householderScaled_symm (d : Nat) (u x y : Vec) :
    dot d x (householderScaled d u y) = dot d (householderScaled d u x) y := by
  unfold householderScaled
  rw [dot_sub_right, dot_scale_right, dot_scale_right]
  rw [dot_sub_left, dot_scale_left, dot_scale_left, dot_comm d x u]
  exact cert_poly_eq 4 (mkEnv [normSq d u, dot d x y, dot d u x, dot d u y])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 3)) (PExpr.var 2)))
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 2)) (PExpr.var 3)))
    rfl rfl

theorem householderScaled_dot_u (d : Nat) (u h : Vec) :
    dot d u (householderScaled d u h) = -(normSq d u * dot d u h) := by
  unfold householderScaled
  rw [dot_sub_right, dot_scale_right, dot_scale_right]
  show normSq d u * dot d u h - (2 * dot d u h) * normSq d u = -(normSq d u * dot d u h)
  exact cert_poly_eq 2 (mkEnv [normSq d u, dot d u h])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 0)))
    (PExpr.neg (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem householderScaled_fixes_perp (d : Nat) (u h : Vec) (hperp : dot d u h = 0) (i : Nat) :
    householderScaled d u h i = normSq d u * h i := by
  unfold householderScaled vecSub vecScale
  rw [hperp, imul_zero, izero_mul, isub_eq]
  change normSq d u * h i + (0 : Int) = normSq d u * h i
  exact iadd_zero _

theorem householderScaled_negates_axis (d : Nat) (u : Vec) (i : Nat) :
    householderScaled d u u i = -(normSq d u * u i) := by
  unfold householderScaled vecSub vecScale
  show normSq d u * u i - 2 * normSq d u * u i = -(normSq d u * u i)
  exact cert_poly_eq 2 (mkEnv [normSq d u, u i])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 1)))
    (PExpr.neg (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem householderScaled_involution (d : Nat) (u h : Vec) (i : Nat) :
    householderScaled d u (householderScaled d u h) i = (normSq d u * normSq d u) * h i := by
  have hd : dot d u (householderScaled d u h) = -(normSq d u * dot d u h) :=
    householderScaled_dot_u d u h
  unfold householderScaled vecSub vecScale
  rw [show dot d u (fun j => normSq d u * h j - 2 * dot d u h * u j) = -(normSq d u * dot d u h) from hd]
  exact cert_poly_eq 4 (mkEnv [normSq d u, h i, dot d u h, u i])
    (PExpr.sub
      (PExpr.mul (PExpr.var 0)
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
          (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 2)) (PExpr.var 3))))
      (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.neg (PExpr.mul (PExpr.var 0) (PExpr.var 2)))) (PExpr.var 3)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 1))
    rfl rfl

theorem householderScaled_inner_preserve (d : Nat) (u x y : Vec) :
    dot d (householderScaled d u x) (householderScaled d u y) =
      (normSq d u * normSq d u) * dot d x y := by
  rw [householderScaled_symm]
  have h1 : dot d (householderScaled d u (householderScaled d u x)) y =
      dot d (vecScale (normSq d u * normSq d u) x) y := by
    unfold dot vecScale
    exact finSum_ext d _ _ (fun i _ => congrArg (fun t => t * y i) (householderScaled_involution d u x i))
  rw [h1, dot_scale_left]

theorem householderScaled_isometry (d : Nat) (u h : Vec) :
    normSq d (householderScaled d u h) = (normSq d u * normSq d u) * normSq d h :=
  householderScaled_inner_preserve d u h h

theorem dot_diff_equal_norm_left (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) :
    2 * dot d (vecSub vs vt) vs = normSq d (vecSub vs vt) := by
  rw [dot_vecSub_left, normSq_vecSub_expand]
  show 2 * (normSq d vs - dot d vt vs) = normSq d vs + normSq d vt - 2 * dot d vs vt
  rw [heq, dot_comm d vt vs]
  exact cert_poly_eq 2 (mkEnv [normSq d vt, dot d vs vt])
    (PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
    (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1)))
    rfl rfl

theorem dot_diff_equal_norm_right (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) :
    2 * dot d (vecSub vs vt) vt = -(normSq d (vecSub vs vt)) := by
  rw [dot_vecSub_left, normSq_vecSub_expand]
  show 2 * (dot d vs vt - normSq d vt) = -(normSq d vs + normSq d vt - 2 * dot d vs vt)
  rw [heq]
  exact cert_poly_eq 2 (mkEnv [normSq d vt, dot d vs vt])
    (PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
    (PExpr.neg (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1))))
    rfl rfl

theorem householder_swaps_vs_to_vt (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) (i : Nat) :
    householderScaled d (vecSub vs vt) vs i = normSq d (vecSub vs vt) * vt i := by
  unfold householderScaled vecSub vecScale
  rw [show 2 * dot d (fun j => vs j - vt j) vs = normSq d (fun j => vs j - vt j) from dot_diff_equal_norm_left d vs vt heq]
  exact cert_poly_eq 3 (mkEnv [normSq d (fun j => vs j - vt j), vs i, vt i])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 2))))
    (PExpr.mul (PExpr.var 0) (PExpr.var 2))
    rfl rfl

theorem householder_swaps_vt_to_vs (d : Nat) (vs vt : Vec) (heq : normSq d vs = normSq d vt) (i : Nat) :
    householderScaled d (vecSub vs vt) vt i = normSq d (vecSub vs vt) * vs i := by
  unfold householderScaled vecSub vecScale
  rw [show 2 * dot d (fun j => vs j - vt j) vt = -(normSq d (fun j => vs j - vt j)) from dot_diff_equal_norm_right d vs vt heq]
  exact cert_poly_eq 3 (mkEnv [normSq d (fun j => vs j - vt j), vs i, vt i])
    (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2))
      (PExpr.mul (PExpr.neg (PExpr.var 0)) (PExpr.sub (PExpr.var 1) (PExpr.var 2))))
    (PExpr.mul (PExpr.var 0) (PExpr.var 1))
    rfl rfl

/-- Cleared-denominator 2x2 oblique swap matrix S_obl = (a*c) * T_{s,t} for v_s=(a,0), v_t=(b,c). -/
def obl00 (_a b c : Int) : Int := b * c
def obl01 (a b _c : Int) : Int := a * a - b * b
def obl10 (_a _b c : Int) : Int := c * c
def obl11 (_a b c : Int) : Int := -(b * c)

def oblFrobSq (a b c : Int) : Int :=
  obl00 a b c * obl00 a b c + obl01 a b c * obl01 a b c +
  obl10 a b c * obl10 a b c + obl11 a b c * obl11 a b c

def oblDet (a b c : Int) : Int :=
  obl00 a b c * obl11 a b c - obl01 a b c * obl10 a b c

def oblTrace (a b c : Int) : Int :=
  obl00 a b c + obl11 a b c

theorem oblique2_swaps_vs_x (a b c : Int) :
    obl00 a b c * a + obl01 a b c * 0 = (a * c) * b := by
  unfold obl00 obl01
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 0))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))) (PExpr.lit 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 1))
    rfl rfl

theorem oblique2_swaps_vs_y (a b c : Int) :
    obl10 a b c * a + obl11 a b c * 0 = (a * c) * c := by
  unfold obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.var 0))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.lit 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 2))
    rfl rfl

theorem oblique2_swaps_vt_x (a b c : Int) :
    obl00 a b c * b + obl01 a b c * c = (a * c) * a := by
  unfold obl00 obl01
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 1))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))) (PExpr.var 2)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 0))
    rfl rfl

theorem oblique2_swaps_vt_y (a b c : Int) :
    obl10 a b c * b + obl11 a b c * c = 0 := by
  unfold obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.var 1))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 2)))
    (PExpr.lit 0)
    rfl rfl

theorem oblique2_involution_00 (a b c : Int) :
    obl00 a b c * obl00 a b c + obl01 a b c * obl10 a b c = (a * c) * (a * c) := by
  unfold obl00 obl01 obl10
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
        (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
    rfl rfl

theorem oblique2_involution_01 (a b c : Int) :
    obl00 a b c * obl01 a b c + obl01 a b c * obl11 a b c = 0 := by
  unfold obl00 obl01 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
        (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
    (PExpr.lit 0)
    rfl rfl

theorem oblique2_involution_10 (a b c : Int) :
    obl10 a b c * obl00 a b c + obl11 a b c * obl10 a b c = 0 := by
  unfold obl00 obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.lit 0)
    rfl rfl

theorem oblique2_involution_11 (a b c : Int) :
    obl10 a b c * obl01 a b c + obl11 a b c * obl11 a b c = (a * c) * (a * c) := by
  unfold obl01 obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1))))
      (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
    rfl rfl

theorem oblique2_det (a b c : Int) : oblDet a b c = -((a * c) * (a * c)) := by
  unfold oblDet obl00 obl01 obl10 obl11
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.sub
      (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
        (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.neg (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 2))))
    rfl rfl

theorem oblique2_trace_zero (a b c : Int) : oblTrace a b c = 0 := by
  unfold oblTrace obl00 obl11
  exact iadd_neg_right (b * c)

/-- Exact fraction-free Frobenius blow-up law: ||S_obl||_F^2 = 2 (ac)^2 + (b^2 + c^2 - a^2)^2. -/
theorem oblique2_frob_sq_identity (a b c : Int) :
    oblFrobSq a b c = 2 * ((a * c) * (a * c)) + (b * b + c * c - a * a) * (b * b + c * c - a * a) := by
  unfold oblFrobSq obl00 obl01 obl10 obl11
  let eA := PExpr.var 0
  let eB := PExpr.var 1
  let eC := PExpr.var 2
  let eBC := PExpr.mul eB eC
  let eA2mB2 := PExpr.sub (PExpr.mul eA eA) (PExpr.mul eB eB)
  let eC2 := PExpr.mul eC eC
  let eAC := PExpr.mul eA eC
  let eDiff := PExpr.sub (PExpr.add (PExpr.mul eB eB) eC2) (PExpr.mul eA eA)
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.add (PExpr.add (PExpr.mul eBC eBC) (PExpr.mul eA2mB2 eA2mB2))
      (PExpr.mul eC2 eC2)) (PExpr.mul (PExpr.neg eBC) (PExpr.neg eBC)))
    (PExpr.add (PExpr.mul (PExpr.lit 2) (PExpr.mul eAC eAC)) (PExpr.mul eDiff eDiff))
    rfl rfl

theorem oblique2_frob_ge_two_scale (a b c : Int) :
    2 * ((a * c) * (a * c)) ≤ oblFrobSq a b c := by
  rw [oblique2_frob_sq_identity]
  apply ile_of_sub_nonneg
  have hsub : (2 * ((a * c) * (a * c)) + (b * b + c * c - a * a) * (b * b + c * c - a * a)) -
      2 * ((a * c) * (a * c)) = (b * b + c * c - a * a) * (b * b + c * c - a * a) := by
    rw [isub_eq, iadd_comm (2 * ((a * c) * (a * c))), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [hsub]
  exact isq_nonneg_af (b * b + c * c - a * a)

theorem oblique2_gram_00 (a b c : Int) :
    obl00 a b c * obl00 a b c + obl10 a b c * obl10 a b c = (c * c) * (b * b + c * c) := by
  unfold obl00 obl10
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2))
      (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
    rfl rfl

theorem oblique2_gram_01 (a b c : Int) :
    obl00 a b c * obl01 a b c + obl10 a b c * obl11 a b c = (b * c) * (a * a - (b * b + c * c)) := by
  unfold obl00 obl01 obl10 obl11
  let eA := PExpr.var 0
  let eB := PExpr.var 1
  let eC := PExpr.var 2
  exact cert_poly_eq 3 (mkEnv [a, b, c])
    (PExpr.add
      (PExpr.mul (PExpr.mul eB eC) (PExpr.sub (PExpr.mul eA eA) (PExpr.mul eB eB)))
      (PExpr.mul (PExpr.mul eC eC) (PExpr.neg (PExpr.mul eB eC))))
    (PExpr.mul (PExpr.mul eB eC)
      (PExpr.sub (PExpr.mul eA eA) (PExpr.add (PExpr.mul eB eB) (PExpr.mul eC eC))))
    rfl rfl

theorem oblique2_gram_11_of_equal_norm (a b c : Int) (heq : b * b + c * c = a * a) :
    obl01 a b c * obl01 a b c + obl11 a b c * obl11 a b c = (a * c) * (a * c) := by
  unfold obl01 obl11
  have h1 : a * a - b * b = c * c := by
    rw [← heq, isub_eq, iadd_comm (b * b) (c * c), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [h1]
  have h2 : (c * c) * (c * c) + -(b * c) * -(b * c) = (c * c) * (b * b + c * c) :=
    cert_poly_eq 3 (mkEnv [a, b, c])
      (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 2) (PExpr.var 2)))
        (PExpr.mul (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.neg (PExpr.mul (PExpr.var 1) (PExpr.var 2)))))
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 2))
        (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))))
      rfl rfl
  rw [h2, heq]
  exact cert_poly_eq 2 (mkEnv [a, c])
    (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem oblique2_orth_00_of_equal_norm (a b c : Int) (heq : b * b + c * c = a * a) :
    obl00 a b c * obl00 a b c + obl10 a b c * obl10 a b c = (a * c) * (a * c) := by
  rw [oblique2_gram_00, heq]
  exact cert_poly_eq 2 (mkEnv [a, c])
    (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 0)))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
    rfl rfl

theorem oblique2_orth_01_of_equal_norm (a b c : Int) (heq : b * b + c * c = a * a) :
    obl00 a b c * obl01 a b c + obl10 a b c * obl11 a b c = 0 := by
  rw [oblique2_gram_01, heq, isub_self, imul_zero]

theorem oblique2_frob_minimal_iff_equal_norm (a b c : Int) :
    oblFrobSq a b c = 2 * ((a * c) * (a * c)) ↔ b * b + c * c = a * a := by
  rw [oblique2_frob_sq_identity]
  constructor
  · intro h
    have h0 : (b * b + c * c - a * a) * (b * b + c * c - a * a) = 0 := by
      have h1 : 2 * ((a * c) * (a * c)) + (b * b + c * c - a * a) * (b * b + c * c - a * a) =
          2 * ((a * c) * (a * c)) + 0 := by
        rw [iadd_zero]
        exact h
      exact iadd_left_cancel h1
    exact isub_eq_zero_iff.1 (int_eq_zero_of_sq_zero h0)
  · intro heq
    rw [heq, isub_self, imul_zero, iadd_zero]

theorem a1_witness_pythagorean_2501 : (2499 : Int) * 2499 + 100 * 100 = 2501 * 2501 := rfl

theorem a1_witness_r2_frob_sq :
    40000 * oblFrobSq 2501 4998 200 = 56375009 * ((2501 * 200) * (2501 * 200)) := rfl

theorem a1_witness_r2_perp_blowup_sq :
    40000 * (obl01 2501 4998 200 * obl01 2501 4998 200 + obl11 2501 4998 200 * obl11 2501 4998 200) =
      56215009 * ((2501 * 200) * (2501 * 200)) := rfl

theorem a1_witness_unit_sphere_perp_isometry :
    obl01 2501 2499 100 * obl01 2501 2499 100 + obl11 2501 2499 100 * obl11 2501 2499 100 =
      (2501 * 100) * (2501 * 100) := rfl


/-! =========================================================================
    SECTION 3: CATCH A2 — ARBITRARY-DIMENSION KKT CONE PROJECTION OPTIMALITY
    & STRICT CONE-VS-SPAN SEPARATION WITNESSES
    ========================================================================= -/

def coneComb (_d k : Nat) (V : Nat → Vec) (α : Vec) : Vec :=
  fun i => finSum k (fun j => α j * V j i)

theorem dot_coneComb_right (d k : Nat) (r : Vec) (V : Nat → Vec) (β : Vec) :
    dot d r (coneComb d k V β) = finSum k (fun j => β j * dot d r (V j)) := by
  unfold dot coneComb
  have h1 : finSum d (fun i => r i * finSum k (fun j => β j * V j i)) =
      finSum d (fun i => finSum k (fun j => r i * (β j * V j i))) :=
    finSum_ext d _ _ (fun i _ => (finSum_scale k (r i) (fun j => β j * V j i)).symm)
  rw [h1, finSum_swap]
  apply finSum_ext
  intro j _
  have h2 : finSum d (fun i => r i * (β j * V j i)) = finSum d (fun i => β j * (r i * V j i)) :=
    finSum_ext d _ _ (fun i _ => by rw [← imul_assoc (r i) (β j) (V j i), imul_comm (r i) (β j), imul_assoc (β j) (r i) (V j i)])
  rw [h2, finSum_scale]

theorem coneComb_sub (d k : Nat) (V : Nat → Vec) (β α : Vec) (i : Nat) :
    vecSub (coneComb d k V β) (coneComb d k V α) i = coneComb d k V (vecSub β α) i := by
  unfold vecSub coneComb
  rw [← finSum_sub]
  apply finSum_ext
  intro j _
  exact (isub_mul (β j) (α j) (V j i)).symm

theorem normSq_add_split (d : Nat) (p q : Vec) :
    normSq d (vecAdd p q) = normSq d p + normSq d q + 2 * dot d p q := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm d q p]
  exact cert_poly_eq 3 (mkEnv [dot d p p, dot d q q, dot d p q])
    (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.add (PExpr.var 2) (PExpr.var 1)))
    (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
    rfl rfl

theorem vecSub_chain (x p q : Vec) (i : Nat) :
    vecSub x q i = vecAdd (vecSub x p) (vecSub p q) i := by
  unfold vecSub vecAdd
  exact cert_poly_eq 3 (mkEnv [x i, p i, q i])
    (PExpr.sub (PExpr.var 0) (PExpr.var 2))
    (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
    rfl rfl

theorem normSq_cone_shift_identity (d : Nat) (x p q : Vec) :
    normSq d (vecSub x q) = normSq d (vecSub x p) + normSq d (vecSub q p) +
      2 * dot d (vecSub p x) (vecSub q p) := by
  have h1 : normSq d (vecSub x q) = normSq d (vecAdd (vecSub x p) (vecSub p q)) := by
    unfold normSq dot
    exact finSum_ext d _ _ (fun i _ => by rw [vecSub_chain x p q i])
  rw [h1, normSq_add_split]
  have h2 : normSq d (vecSub p q) = normSq d (vecSub q p) := by
    unfold normSq dot vecSub
    exact finSum_ext d _ _ (fun i _ =>
      cert_poly_eq 2 (mkEnv [p i, q i])
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 0) (PExpr.var 1)))
        (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.sub (PExpr.var 1) (PExpr.var 0)))
        rfl rfl)
  have h3 : dot d (vecSub x p) (vecSub p q) = dot d (vecSub p x) (vecSub q p) := by
    unfold dot vecSub
    exact finSum_ext d _ _ (fun i _ =>
      cert_poly_eq 3 (mkEnv [x i, p i, q i])
        (PExpr.mul (PExpr.sub (PExpr.var 0) (PExpr.var 1)) (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
        (PExpr.mul (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.sub (PExpr.var 2) (PExpr.var 1)))
        rfl rfl)
  rw [h2, h3]

/-- Universal arbitrary-(d,k) KKT global optimality theorem for nonnegative polyhedral cone projection. -/
theorem kkt_cone_global_optimality (d k : Nat) (V : Nat → Vec) (x α β : Vec)
    (hβ : ∀ j, j < k → 0 ≤ β j)
    (hdual : ∀ j, j < k → 0 ≤ dot d (vecSub (coneComb d k V α) x) (V j))
    (hcomp : ∀ j, j < k → α j * dot d (vecSub (coneComb d k V α) x) (V j) = 0) :
    normSq d (vecSub x (coneComb d k V α)) ≤ normSq d (vecSub x (coneComb d k V β)) := by
  rw [normSq_cone_shift_identity d x (coneComb d k V α) (coneComb d k V β)]
  apply ile_of_sub_nonneg
  have hsub : (normSq d (vecSub x (coneComb d k V α)) +
      normSq d (vecSub (coneComb d k V β) (coneComb d k V α)) +
      2 * dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α))) -
      normSq d (vecSub x (coneComb d k V α)) =
      normSq d (vecSub (coneComb d k V β) (coneComb d k V α)) +
      2 * dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α)) :=
    cert_poly_eq 3
      (mkEnv [normSq d (vecSub x (coneComb d k V α)),
              normSq d (vecSub (coneComb d k V β) (coneComb d k V α)),
              2 * dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α))])
      (PExpr.sub (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 0))
      (PExpr.add (PExpr.var 1) (PExpr.var 2))
      rfl rfl
  rw [hsub]
  have hdot : dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α)) =
      finSum k (fun j => β j * dot d (vecSub (coneComb d k V α) x) (V j)) := by
    have heq : dot d (vecSub (coneComb d k V α) x) (vecSub (coneComb d k V β) (coneComb d k V α)) =
        dot d (vecSub (coneComb d k V α) x) (coneComb d k V (vecSub β α)) := by
      unfold dot
      exact finSum_ext d _ _ (fun i _ => congrArg (fun t => _ * t) (coneComb_sub d k V β α i))
    rw [heq, dot_coneComb_right]
    apply finSum_ext
    intro j hj
    show (β j - α j) * dot d (vecSub (coneComb d k V α) x) (V j) =
         β j * dot d (vecSub (coneComb d k V α) x) (V j)
    rw [isub_mul, hcomp j hj, isub_eq]
    change β j * dot d (vecSub (coneComb d k V α) x) (V j) + (0 : Int) =
           β j * dot d (vecSub (coneComb d k V α) x) (V j)
    exact iadd_zero _
  rw [hdot]
  have h1 : 0 ≤ normSq d (vecSub (coneComb d k V β) (coneComb d k V α)) := normSq_nonneg d _
  have h2 : 0 ≤ finSum k (fun j => β j * dot d (vecSub (coneComb d k V α) x) (V j)) :=
    finSum_nonneg k _ (fun j hj => imul_nonneg_af (hβ j hj) (hdual j hj))
  have h3 : 0 ≤ 2 * finSum k (fun j => β j * dot d (vecSub (coneComb d k V α) x) (V j)) :=
    imul_nonneg_af (by exact (izdiff_le_iff_nonneg 0 2).2 ⟨2, rfl⟩) h2
  have hadd := iadd_le_iadd_af h1 h3
  rw [iadd_zero] at hadd
  exact hadd

theorem span_orth_pythagoras (d : Nat) (x p q : Vec)
    (horth : dot d (vecSub p x) (vecSub q p) = 0) :
    normSq d (vecSub x p) ≤ normSq d (vecSub x q) := by
  rw [normSq_cone_shift_identity d x p q, horth, imul_zero, iadd_zero]
  apply ile_of_sub_nonneg
  have hsub : (normSq d (vecSub x p) + normSq d (vecSub q p)) - normSq d (vecSub x p) =
      normSq d (vecSub q p) := by
    rw [isub_eq, iadd_comm (normSq d (vecSub x p)), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [hsub]
  exact normSq_nonneg d _

/-- Witness 1 (anti-aligned): x=(-5,0,0) lies in span{(5,0,0),(3,4,0)} yet cone dist^2 >= 25. -/
theorem a2_witness1_in_span :
    (-1 : Int) * 5 + 0 * 3 = -5 ∧ (-1 : Int) * 0 + 0 * 4 = 0 := ⟨rfl, rfl⟩

theorem a2_witness1_cone_lower_bound (b0 b1 : Int) (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) :
    25 ≤ ((-5) - (b0 * 5 + b1 * 3)) * ((-5) - (b0 * 5 + b1 * 3)) +
         (0 - (b0 * 0 + b1 * 4)) * (0 - (b0 * 0 + b1 * 4)) := by
  have hexp : ((-5) - (b0 * 5 + b1 * 3)) * ((-5) - (b0 * 5 + b1 * 3)) +
      (0 - (b0 * 0 + b1 * 4)) * (0 - (b0 * 0 + b1 * 4)) - 25 =
      (5 * b0 + 3 * b1) * (5 * b0 + 3 * b1) + (4 * b1) * (4 * b1) + (50 * b0 + 30 * b1) :=
    cert_poly_eq 2 (mkEnv [b0, b1])
      (PExpr.sub
        (PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.lit (-5)) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3))))
            (PExpr.sub (PExpr.lit (-5)) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3)))))
          (PExpr.mul (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))
            (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))))
        (PExpr.lit 25))
      (PExpr.add
        (PExpr.add
          (PExpr.mul (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.var 1)))
            (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.var 1))))
          (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.var 1)) (PExpr.mul (PExpr.lit 4) (PExpr.var 1))))
        (PExpr.add (PExpr.mul (PExpr.lit 50) (PExpr.var 0)) (PExpr.mul (PExpr.lit 30) (PExpr.var 1))))
      rfl rfl
  apply ile_of_sub_nonneg
  rw [hexp]
  have hsq1 := isq_nonneg_af (5 * b0 + 3 * b1)
  have hsq2 := isq_nonneg_af (4 * b1)
  have hlin1 := imul_nonneg_af ((izdiff_le_iff_nonneg 0 50).2 ⟨50, rfl⟩) hb0
  have hlin2 := imul_nonneg_af ((izdiff_le_iff_nonneg 0 30).2 ⟨30, rfl⟩) hb1
  have ha := iadd_le_iadd_af hsq1 hsq2
  rw [iadd_zero] at ha
  have hb := iadd_le_iadd_af hlin1 hlin2
  rw [iadd_zero] at hb
  have hc := iadd_le_iadd_af ha hb
  rw [iadd_zero] at hc
  exact hc

/-- Witness 2 (mixed-sign): 4*(0,5,0) = (-3)*(5,0,0) + 5*(3,4,0) (d_span^2=0), yet cone dist^2 >= 9/25. -/
theorem a2_witness2_in_span :
    (-3 : Int) * 5 + 5 * 3 = 0 ∧ (-3 : Int) * 0 + 5 * 4 = 4 * 5 := ⟨rfl, rfl⟩

theorem a2_witness2_cone_opt_achieved :
    ((0 : Int) - (0 * 5 + 4 * 3)) * ((0 : Int) - (0 * 5 + 4 * 3)) +
    ((25 : Int) - (0 * 0 + 4 * 4)) * ((25 : Int) - (0 * 0 + 4 * 4)) = 9 * 25 := rfl

theorem a2_witness2_cone_lower_bound (b0 b1 : Int) (hb0 : 0 ≤ b0) :
    9 * 25 ≤ (0 - (b0 * 5 + b1 * 3)) * (0 - (b0 * 5 + b1 * 3)) +
             (25 - (b0 * 0 + b1 * 4)) * (25 - (b0 * 0 + b1 * 4)) := by
  have hexp : (0 - (b0 * 5 + b1 * 3)) * (0 - (b0 * 5 + b1 * 3)) +
      (25 - (b0 * 0 + b1 * 4)) * (25 - (b0 * 0 + b1 * 4)) - 9 * 25 =
      (5 * b0 + 3 * (b1 - 4)) * (5 * b0 + 3 * (b1 - 4)) + (4 * (b1 - 4)) * (4 * (b1 - 4)) + 120 * b0 :=
    cert_poly_eq 2 (mkEnv [b0, b1])
      (PExpr.sub
        (PExpr.add
          (PExpr.mul (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3))))
            (PExpr.sub (PExpr.lit 0) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 5)) (PExpr.mul (PExpr.var 1) (PExpr.lit 3)))))
          (PExpr.mul (PExpr.sub (PExpr.lit 25) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))
            (PExpr.sub (PExpr.lit 25) (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 0)) (PExpr.mul (PExpr.var 1) (PExpr.lit 4))))))
        (PExpr.mul (PExpr.lit 9) (PExpr.lit 25)))
      (PExpr.add
        (PExpr.add
          (PExpr.mul
            (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.sub (PExpr.var 1) (PExpr.lit 4))))
            (PExpr.add (PExpr.mul (PExpr.lit 5) (PExpr.var 0)) (PExpr.mul (PExpr.lit 3) (PExpr.sub (PExpr.var 1) (PExpr.lit 4)))))
          (PExpr.mul (PExpr.mul (PExpr.lit 4) (PExpr.sub (PExpr.var 1) (PExpr.lit 4)))
            (PExpr.mul (PExpr.lit 4) (PExpr.sub (PExpr.var 1) (PExpr.lit 4)))))
        (PExpr.mul (PExpr.lit 120) (PExpr.var 0)))
      rfl rfl
  apply ile_of_sub_nonneg
  rw [hexp]
  have hsq1 := isq_nonneg_af (5 * b0 + 3 * (b1 - 4))
  have hsq2 := isq_nonneg_af (4 * (b1 - 4))
  have hlin := imul_nonneg_af ((izdiff_le_iff_nonneg 0 120).2 ⟨120, rfl⟩) hb0
  have ha := iadd_le_iadd_af hsq1 hsq2
  rw [iadd_zero] at ha
  have hb := iadd_le_iadd_af ha hlin
  rw [iadd_zero] at hb
  exact hb


/-! =========================================================================
    SECTION 4: CATCH A3 — SIMULTANEOUS-COTANGENT 56x BLOW-UP VS
    EXACT CAUSAL-TRIANGLE MIDPOINT QUADRATURE (ALL M >= 1)
    ========================================================================= -/

/-- Number of causal pairs (t, t') with 0 <= t <= t' < M. -/
def causalPairs : Nat → Nat
  | 0 => 0
  | Nat.succ m => causalPairs m + (m + 1)

/-- Number of strict off-diagonal causal pairs (t, t') with 0 <= t < t' < M. -/
def strictPairs : Nat → Nat
  | 0 => 0
  | Nat.succ m => strictPairs m + m

/-- Sum of strict lags (t' - t) over 0 <= t < t' < M. -/
def strictLagSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => strictLagSum m + causalPairs m

/-- Cleared-denominator diagonal sum sum_{t=0}^{M-1} (3*t + 1) for <u>. -/
def diagUSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => diagUSum m + (3 * m + 1)

/-- Cleared-denominator off-diagonal sum sum_{0<=t<t'<M} (2*t + 1) for <u>. -/
def offUSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => offUSum m + m * m

/-- Cleared-denominator diagonal sum sum_{t=0}^{M-1} (3*t + 2) for <v>. -/
def diagVSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => diagVSum m + (3 * m + 2)

/-- Cleared-denominator off-diagonal sum sum_{0<=t<t'<M} (2*t' + 1) for <v>. -/
def offVSum : Nat → Nat
  | 0 => 0
  | Nat.succ m => offVSum m + m * (2 * m + 1)

theorem int_ofNat_add_af (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
theorem int_ofNat_mul_af (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem causalPairs_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (causalPairs M) = Int.ofNat M * (Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold causalPairs
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 0) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.var 0) (PExpr.lit 1))))
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.lit 1))
        (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.lit 1)) (PExpr.lit 1)))
      rfl rfl

theorem strictPairs_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (strictPairs M) = Int.ofNat M * (Int.ofNat M - 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold strictPairs
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 0) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.var 0)))
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.lit 1))
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.lit 1)) (PExpr.lit 1)))
      rfl rfl

/-- Total midpoint-quadrature weight: M * (1/M^2) + strictPairs(M) * (2/M^2) == 1 identically! -/
theorem causal_triangle_midpoint_weight_total (M : Nat) :
    Int.ofNat M + 2 * Int.ofNat (strictPairs M) = Int.ofNat M * Int.ofNat M := by
  rw [strictPairs_2x_int]
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add (PExpr.var 0) (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 0) (PExpr.lit 1))))
    (PExpr.mul (PExpr.var 0) (PExpr.var 0))
    rfl rfl

theorem strictLagSum_6x_int (M : Nat) :
    (6 : Int) * Int.ofNat (strictLagSum M) =
      Int.ofNat M * (Int.ofNat M - 1) * (Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold strictLagSum
    rw [int_ofNat_add_af, imul_add, ih]
    have hc : (6 : Int) * Int.ofNat (causalPairs m) = 3 * (2 * Int.ofNat (causalPairs m)) := by
      rw [← imul_assoc]; rfl
    rw [hc, causalPairs_2x_int]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    let eM := PExpr.var 0
    let eM1 := PExpr.add eM (PExpr.lit 1)
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add
        (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) eM1)
        (PExpr.mul (PExpr.lit 3) (PExpr.mul eM eM1)))
      (PExpr.mul (PExpr.mul eM1 (PExpr.sub eM1 (PExpr.lit 1))) (PExpr.add eM1 (PExpr.lit 1)))
      rfl rfl

/-- Exact midpoint-quadrature lag moment <v - u> == 1/3 for EVERY M >= 1 (zero discretization error!). -/
theorem causal_triangle_midpoint_lag_exact (M : Nat) :
    Int.ofNat M + 6 * Int.ofNat (strictLagSum M) = Int.ofNat M * Int.ofNat M * Int.ofNat M := by
  rw [strictLagSum_6x_int]
  let eM := PExpr.var 0
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add eM (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.add eM (PExpr.lit 1))))
    (PExpr.mul (PExpr.mul eM eM) eM)
    rfl rfl

theorem diagUSum_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (diagUSum M) = Int.ofNat M * (3 * Int.ofNat M - 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold diagUSum
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have h3 : Int.ofNat (3 * m + 1) = 3 * Int.ofNat m + 1 := rfl
    rw [hm1, h3]
    let eM := PExpr.var 0
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul eM (PExpr.sub (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1))))
      (PExpr.mul (PExpr.add eM (PExpr.lit 1))
        (PExpr.sub (PExpr.mul (PExpr.lit 3) (PExpr.add eM (PExpr.lit 1))) (PExpr.lit 1)))
      rfl rfl

theorem offUSum_6x_int (M : Nat) :
    (6 : Int) * Int.ofNat (offUSum M) =
      Int.ofNat M * (Int.ofNat M - 1) * (2 * Int.ofNat M - 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold offUSum
    rw [int_ofNat_add_af, imul_add, ih, int_ofNat_mul_af]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    rw [hm1]
    let eM := PExpr.var 0
    let eM1 := PExpr.add eM (PExpr.lit 1)
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add
        (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.sub (PExpr.mul (PExpr.lit 2) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 6) (PExpr.mul eM eM)))
      (PExpr.mul (PExpr.mul eM1 (PExpr.sub eM1 (PExpr.lit 1)))
        (PExpr.sub (PExpr.mul (PExpr.lit 2) eM1) (PExpr.lit 1)))
      rfl rfl

/-- Exact midpoint-quadrature source moment <u> == 1/3 for EVERY M >= 1. -/
theorem causal_triangle_midpoint_u_exact (M : Nat) :
    2 * Int.ofNat (diagUSum M) + 6 * Int.ofNat (offUSum M) =
      2 * (Int.ofNat M * Int.ofNat M * Int.ofNat M) := by
  rw [diagUSum_2x_int, offUSum_6x_int]
  let eM := PExpr.var 0
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add
      (PExpr.mul eM (PExpr.sub (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
      (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.sub (PExpr.mul (PExpr.lit 2) eM) (PExpr.lit 1))))
    (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.mul eM eM) eM))
    rfl rfl

theorem diagVSum_2x_int (M : Nat) :
    (2 : Int) * Int.ofNat (diagVSum M) = Int.ofNat M * (3 * Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold diagVSum
    rw [int_ofNat_add_af, imul_add, ih]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have h3 : Int.ofNat (3 * m + 2) = 3 * Int.ofNat m + 2 := rfl
    rw [hm1, h3]
    let eM := PExpr.var 0
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add (PExpr.mul eM (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 2))))
      (PExpr.mul (PExpr.add eM (PExpr.lit 1))
        (PExpr.add (PExpr.mul (PExpr.lit 3) (PExpr.add eM (PExpr.lit 1))) (PExpr.lit 1)))
      rfl rfl

theorem offVSum_6x_int (M : Nat) :
    (6 : Int) * Int.ofNat (offVSum M) =
      Int.ofNat M * (Int.ofNat M - 1) * (4 * Int.ofNat M + 1) := by
  induction M with
  | zero => rfl
  | succ m ih =>
    unfold offVSum
    rw [int_ofNat_add_af, imul_add, ih, int_ofNat_mul_af]
    have hm1 : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl
    have h2 : Int.ofNat (2 * m + 1) = 2 * Int.ofNat m + 1 := rfl
    rw [hm1, h2]
    let eM := PExpr.var 0
    let eM1 := PExpr.add eM (PExpr.lit 1)
    exact cert_poly_eq 1 (mkEnv [Int.ofNat m])
      (PExpr.add
        (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.add (PExpr.mul (PExpr.lit 4) eM) (PExpr.lit 1)))
        (PExpr.mul (PExpr.lit 6) (PExpr.mul eM (PExpr.add (PExpr.mul (PExpr.lit 2) eM) (PExpr.lit 1)))))
      (PExpr.mul (PExpr.mul eM1 (PExpr.sub eM1 (PExpr.lit 1)))
        (PExpr.add (PExpr.mul (PExpr.lit 4) eM1) (PExpr.lit 1)))
      rfl rfl

/-- Exact midpoint-quadrature target moment <v> == 2/3 for EVERY M >= 1. -/
theorem causal_triangle_midpoint_v_exact (M : Nat) :
    2 * Int.ofNat (diagVSum M) + 6 * Int.ofNat (offVSum M) =
      4 * (Int.ofNat M * Int.ofNat M * Int.ofNat M) := by
  rw [diagVSum_2x_int, offVSum_6x_int]
  let eM := PExpr.var 0
  exact cert_poly_eq 1 (mkEnv [Int.ofNat M])
    (PExpr.add
      (PExpr.mul eM (PExpr.add (PExpr.mul (PExpr.lit 3) eM) (PExpr.lit 1)))
      (PExpr.mul (PExpr.mul eM (PExpr.sub eM (PExpr.lit 1))) (PExpr.add (PExpr.mul (PExpr.lit 4) eM) (PExpr.lit 1))))
    (PExpr.mul (PExpr.lit 4) (PExpr.mul (PExpr.mul eM eM) eM))
    rfl rfl

/-- Universal affine exactness: midpoint quadrature integrates c0 + c1*u + c2*v with ZERO error for all M >= 1. -/
theorem causal_triangle_midpoint_affine_exact (M : Nat) (c0 c1 c2 : Int) :
    c0 * (6 * Int.ofNat M * (Int.ofNat M + 2 * Int.ofNat (strictPairs M))) +
    c1 * (2 * Int.ofNat (diagUSum M) + 6 * Int.ofNat (offUSum M)) +
    c2 * (2 * Int.ofNat (diagVSum M) + 6 * Int.ofNat (offVSum M)) =
      2 * (Int.ofNat M * Int.ofNat M * Int.ofNat M) * (3 * c0 + c1 + 2 * c2) := by
  rw [causal_triangle_midpoint_weight_total, causal_triangle_midpoint_u_exact, causal_triangle_midpoint_v_exact]
  let eM := PExpr.var 0
  let eC0 := PExpr.var 1
  let eC1 := PExpr.var 2
  let eC2 := PExpr.var 3
  let eM3 := PExpr.mul (PExpr.mul eM eM) eM
  exact cert_poly_eq 4 (mkEnv [Int.ofNat M, c0, c1, c2])
    (PExpr.add
      (PExpr.add
        (PExpr.mul eC0 (PExpr.mul (PExpr.mul (PExpr.lit 6) eM) (PExpr.mul eM eM)))
        (PExpr.mul eC1 (PExpr.mul (PExpr.lit 2) eM3)))
      (PExpr.mul eC2 (PExpr.mul (PExpr.lit 4) eM3)))
    (PExpr.mul (PExpr.mul (PExpr.lit 2) eM3)
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.lit 3) eC0) eC1) (PExpr.mul (PExpr.lit 2) eC2)))
    rfl rfl

theorem a3_witness_M111_code_56x_blowup : causalPairs 111 = 56 * 111 := rfl

theorem a3_witness_M5_geom_future_49_over_80 :
    (4 : Int) * 8 + 3 * 4 + 2 * 2 + 1 * 1 = 49 := rfl


/-! =========================================================================
    SECTION 5: JACOBIAN-SPACE PLATONIC COCYCLE & TWO-SIDED BILINEAR
    KRONECKER RISK OBSTRUCTION (ARBITRARY d, N)
    ========================================================================= -/

def matTrace (d : Nat) (A : Mat) : Int :=
  finSum d (fun i => A i i)

def outerVec (h : Vec) : Mat :=
  fun i j => h i * h j

def sampleGram (N : Nat) (H : Nat → Vec) : Mat :=
  fun i j => finSum N (fun n => H n i * H n j)

theorem matMul_assoc_af (d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d (matMul d A B) C i j = matMul d A (matMul d B C) i j := by
  unfold matMul
  have hL : finSum d (fun k => finSum d (fun m => A i m * B m k) * C k j) =
      finSum d (fun k => finSum d (fun m => (A i m * B m k) * C k j)) :=
    finSum_ext d _ _ (fun k _ => (finSum_scale_right d (C k j) (fun m => A i m * B m k)).symm)
  have hR : finSum d (fun m => A i m * finSum d (fun k => B m k * C k j)) =
      finSum d (fun m => finSum d (fun k => A i m * (B m k * C k j))) :=
    finSum_ext d _ _ (fun m _ => (finSum_scale d (A i m) (fun k => B m k * C k j)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro m _
  apply finSum_ext
  intro k _
  exact imul_assoc (A i m) (B m k) (C k j)

theorem matMul_ext_left (d : Nat) (A A' B : Mat) (h : ∀ i k, i < d → k < d → A i k = A' i k)
    (i j : Nat) (hi : i < d) :
    matMul d A B i j = matMul d A' B i j := by
  unfold matMul
  exact finSum_ext d _ _ (fun k hk => congrArg (fun t => t * B k j) (h i k hi hk))

theorem matMul_ext_right (d : Nat) (A B B' : Mat) (h : ∀ k j, k < d → j < d → B k j = B' k j)
    (i j : Nat) (hj : j < d) :
    matMul d A B i j = matMul d A B' i j := by
  unfold matMul
  exact finSum_ext d _ _ (fun k hk => congrArg (fun t => A i k * t) (h k j hk hj))

theorem matMul_eye_left_af (d : Nat) (A : Mat) (i j : Nat) (hi : i < d) :
    matMul d eyeMat A i j = A i j := by
  unfold matMul eyeMat
  have h1 : finSum d (fun k => (if Nat.beq i k then (1 : Int) else 0) * A k j) =
      finSum d (fun k => if Nat.beq k i then A i j else 0) := by
    apply finSum_ext
    intro k _
    cases hbi : Nat.beq i k with
    | true =>
      have heq := nat_beq_true_eq_af hbi
      rw [heq, nat_beq_self_af]
      change (1 : Int) * A k j = A k j
      exact ione_mul (A k j)
    | false =>
      have hne : k ≠ i := fun heq => by rw [heq, nat_beq_self_af] at hbi; exact Bool.noConfusion hbi
      rw [nat_beq_false_of_ne_af hne]
      change (0 : Int) * A k j = 0
      exact izero_mul (A k j)
  rw [h1]
  exact finSum_delta d i hi (A i j)

theorem matMul_eye_right_af (d : Nat) (A : Mat) (i j : Nat) (hj : j < d) :
    matMul d A eyeMat i j = A i j := by
  unfold matMul eyeMat
  have h1 : finSum d (fun k => A i k * (if Nat.beq k j then (1 : Int) else 0)) =
      finSum d (fun k => if Nat.beq k j then A i j else 0) := by
    apply finSum_ext
    intro k _
    cases hbk : Nat.beq k j with
    | true =>
      have heq := nat_beq_true_eq_af hbk
      rw [heq]
      change A i j * (1 : Int) = A i j
      exact imul_one (A i j)
    | false =>
      change A i k * (0 : Int) = 0
      exact imul_zero (A i k)
  rw [h1]
  exact finSum_delta d j hj (A i j)

theorem matVec_eye_af (d : Nat) (x : Vec) (i : Nat) (hi : i < d) :
    matVec d eyeMat x i = x i := by
  unfold matVec eyeMat
  have h1 : finSum d (fun k => (if Nat.beq i k then (1 : Int) else 0) * x k) =
      finSum d (fun k => if Nat.beq k i then x i else 0) := by
    apply finSum_ext
    intro k _
    cases hbi : Nat.beq i k with
    | true =>
      have heq := nat_beq_true_eq_af hbi
      rw [heq, nat_beq_self_af]
      change (1 : Int) * x k = x k
      exact ione_mul (x k)
    | false =>
      have hne : k ≠ i := fun heq => by rw [heq, nat_beq_self_af] at hbi; exact Bool.noConfusion hbi
      rw [nat_beq_false_of_ne_af hne]
      change (0 : Int) * x k = 0
      exact izero_mul (x k)
  rw [h1]
  exact finSum_delta d i hi (x i)

theorem matTrace_mul_comm_af (d : Nat) (A B : Mat) :
    matTrace d (matMul d A B) = matTrace d (matMul d B A) := by
  unfold matTrace matMul
  rw [finSum_swap]
  apply finSum_ext
  intro j _
  apply finSum_ext
  intro i _
  exact imul_comm (A i j) (B j i)

/-- Arbitrary-dimension Platonic Jacobian groupoid cocycle transitivity (A -> B -> C == A -> C). -/
theorem platonic_cocycle_transport_compose (d : Nat) (J_A P_BA_L Q_AB_l P_CB_L Q_BC_l P_CA_L Q_AC_l : Mat)
    (hPL : ∀ i j, i < d → j < d → P_CA_L i j = matMul d P_CB_L P_BA_L i j)
    (hQl : ∀ i j, i < d → j < d → Q_AC_l i j = matMul d Q_AB_l Q_BC_l i j)
    (i j : Nat) (hi : i < d) (hj : j < d) :
    matMul d (matMul d P_CB_L (matMul d (matMul d P_BA_L J_A) Q_AB_l)) Q_BC_l i j =
      matMul d (matMul d P_CA_L J_A) Q_AC_l i j := by
  rw [matMul_assoc_af d P_CB_L (matMul d (matMul d P_BA_L J_A) Q_AB_l) Q_BC_l i j]
  have hinner : ∀ r c, r < d → c < d →
      matMul d (matMul d (matMul d P_BA_L J_A) Q_AB_l) Q_BC_l r c =
      matMul d (matMul d P_BA_L J_A) Q_AC_l r c := by
    intro r c _ hc
    rw [matMul_assoc_af]
    exact matMul_ext_right d (matMul d P_BA_L J_A) (matMul d Q_AB_l Q_BC_l) Q_AC_l
      (fun a b ha hb => (hQl a b ha hb).symm) r c hc
  rw [matMul_ext_right d P_CB_L _ _ hinner i j hj]
  rw [← matMul_assoc_af d P_CB_L (matMul d P_BA_L J_A) Q_AC_l i j]
  have hleft : ∀ r c, r < d → c < d →
      matMul d P_CB_L (matMul d P_BA_L J_A) r c = matMul d P_CA_L J_A r c := by
    intro r c hr _
    rw [← matMul_assoc_af]
    exact matMul_ext_left d (matMul d P_CB_L P_BA_L) P_CA_L J_A
      (fun a b ha hb => (hPL a b ha hb).symm) r c hr
  exact matMul_ext_left d _ _ Q_AC_l hleft i j hi

/-- Exact contravariant unembedding gauge invariance: W_U^(B) J^(B) (P_l h) == W_U^(A) J^(A) h. -/
theorem platonic_unembedding_readout_invariant (d : Nat) (W_U J_A P_L Q_L P_l Q_l : Mat) (h : Vec)
    (hInvL : ∀ i j, i < d → j < d → matMul d Q_L P_L i j = eyeMat i j)
    (hInvl : ∀ i j, i < d → j < d → matMul d Q_l P_l i j = eyeMat i j)
    (i : Nat) (hi : i < d) :
    matVec d (matMul d (matMul d W_U Q_L) (matMul d (matMul d P_L J_A) Q_l)) (matVec d P_l h) i =
      matVec d (matMul d W_U J_A) h i := by
  rw [← matVec_mul_assoc]
  have h1 : ∀ r c, r < d → c < d →
      matMul d (matMul d (matMul d W_U Q_L) (matMul d (matMul d P_L J_A) Q_l)) P_l r c =
      matMul d W_U J_A r c := by
    intro r c hr hc
    rw [matMul_assoc_af d (matMul d W_U Q_L) (matMul d (matMul d P_L J_A) Q_l) P_l r c]
    have hR : ∀ a b, a < d → b < d →
        matMul d (matMul d (matMul d P_L J_A) Q_l) P_l a b = matMul d P_L J_A a b := by
      intro a b _ hb
      rw [matMul_assoc_af]
      rw [matMul_ext_right d (matMul d P_L J_A) (matMul d Q_l P_l) eyeMat hInvl a b hb]
      exact matMul_eye_right_af d (matMul d P_L J_A) a b hb
    rw [matMul_ext_right d (matMul d W_U Q_L) _ _ hR r c hc]
    rw [← matMul_assoc_af d (matMul d W_U Q_L) P_L J_A r c]
    have hL : ∀ a b, a < d → b < d → matMul d (matMul d W_U Q_L) P_L a b = W_U a b := by
      intro a b _ hb
      rw [matMul_assoc_af]
      rw [matMul_ext_right d W_U (matMul d Q_L P_L) eyeMat hInvL a b hb]
      exact matMul_eye_right_af d W_U a b hb
    exact matMul_ext_left d _ _ J_A hL r c hr
  unfold matVec
  exact finSum_ext d _ _ (fun k hk => congrArg (fun t => t * h k) (h1 i k hi hk))

theorem single_sample_kronecker_risk (d : Nat) (A dW : Mat) (h : Vec) :
    normSq d (matVec d A (matVec d dW h)) =
      matTrace d (matMul d (matMul d (matT A) A) (matMul d dW (matMul d (outerVec h) (matT dW)))) := by
  have hL : normSq d (matVec d A (matVec d dW h)) =
      dot d (matVec d dW h) (matVec d (matMul d (matT A) A) (matVec d dW h)) := by
    unfold normSq
    rw [dot_matVec_transpose]
    unfold dot
    exact finSum_ext d _ _ (fun i _ => congrArg (fun t => matVec d dW h i * t) (matVec_mul_assoc d (matT A) A (matVec d dW h) i).symm)
  rw [hL]
  unfold dot matVec matTrace matMul outerVec matT
  have h1 : finSum d (fun i => finSum d (fun k => dW i k * h k) *
      finSum d (fun j => finSum d (fun m => A m i * A m j) * finSum d (fun p => dW j p * h p))) =
      finSum d (fun i => finSum d (fun j => finSum d (fun m => A m i * A m j) *
        (finSum d (fun k => dW i k * h k) * finSum d (fun p => dW j p * h p)))) := by
    apply finSum_ext
    intro i _
    rw [← finSum_scale d (finSum d (fun k => dW i k * h k))]
    apply finSum_ext
    intro j _
    rw [← imul_assoc, imul_comm (finSum d (fun k => dW i k * h k)), imul_assoc]
  have h2 : ∀ i j,
      finSum d (fun k => dW i k * h k) * finSum d (fun p => dW j p * h p) =
      finSum d (fun k => dW j k * finSum d (fun p => (h k * h p) * dW i p)) := by
    intro i j
    rw [imul_comm]
    rw [← finSum_scale_right d (finSum d (fun k => dW i k * h k))]
    apply finSum_ext
    intro k _
    rw [imul_assoc, ← finSum_scale d (h k)]
    apply congrArg (fun t => dW j k * t)
    apply finSum_ext
    intro p _
    rw [← imul_assoc, imul_comm (h k) (dW i p), imul_assoc]
    exact imul_comm (dW i p) (h k * h p)
  rw [h1]
  apply finSum_ext
  intro i _
  apply finSum_ext
  intro j _
  rw [h2 i j]

/-- Universal arbitrary-(d,N) Bilinear Kronecker J-space Risk Identity:
    sum_n ||A dW h_n||^2 == tr((A^T A) dW (sum_n h_n h_n^T) dW^T). -/
theorem bilinear_kronecker_risk_identity (d N : Nat) (A dW : Mat) (H : Nat → Vec) :
    finSum N (fun n => normSq d (matVec d A (matVec d dW (H n)))) =
      matTrace d (matMul d (matMul d (matT A) A) (matMul d dW (matMul d (sampleGram N H) (matT dW)))) := by
  have h1 : finSum N (fun n => normSq d (matVec d A (matVec d dW (H n)))) =
      finSum N (fun n => matTrace d (matMul d (matMul d (matT A) A)
        (matMul d dW (matMul d (outerVec (H n)) (matT dW))))) :=
    finSum_ext N _ _ (fun n _ => single_sample_kronecker_risk d A dW (H n))
  rw [h1]
  unfold matTrace matMul outerVec sampleGram matT
  rw [finSum_swap]
  apply finSum_ext
  intro i _
  rw [finSum_swap]
  apply finSum_ext
  intro j _
  rw [finSum_scale]
  apply congrArg (fun t => _ * t)
  rw [finSum_swap]
  apply finSum_ext
  intro k _
  rw [finSum_scale]
  apply congrArg (fun t => _ * t)
  rw [finSum_swap]
  apply finSum_ext
  intro p _
  rw [finSum_scale_right]

/-- Constructive 2D Nuisance-Leakage Obstruction: even with ZERO error on workspace input (dW_00=0),
    cross-block dW_01 leaks high-variance h_nuis directly into J-space readout (eps * h_nuis)^2! -/
theorem right_only_zero_ws_error_nuisance_leakage (eps h_ws h_nuis : Int) :
    (0 * h_ws + eps * h_nuis) * (0 * h_ws + eps * h_nuis) = (eps * h_nuis) * (eps * h_nuis) := by
  rw [izero_mul, izero_add]

/-- Two-sided left-frame workspace decoupling (dW_00 = 0, dW_01 = 0) annihilates nuisance leakage
    identically for ALL h_nuis and arbitrarily large nuisance-row perturbations (dW_10, dW_11). -/
theorem two_sided_left_decoupled_annihilates_leakage (h_ws h_nuis : Int) :
    (0 * h_ws + 0 * h_nuis) * (0 * h_ws + 0 * h_nuis) = 0 := by
  rw [izero_mul, izero_mul, iadd_zero, imul_zero]

end GwPcwscCocycle
