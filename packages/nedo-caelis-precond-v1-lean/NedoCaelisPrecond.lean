/-
  SPDX-License-Identifier: Apache-2.0
  NedoCaelisPrecond.lean

  Pure-Init Lean 4.36.0 Exact Algebraic Theory for EXP-NEDO-CAELIS-SO3-EQ-PRECOND
  (Caelis-NeDO SO(3)-Equivariant 1-Hop SPD Preconditioner).

  Clean-room original formalization; shared-r_k secant invariance & 1-hop
  smoothing insight attributed to NeDO (Jingyu Zhou et al., Apache-2.0).

  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
-/

namespace NedoCaelisPrecond

/-! =========================================================================
    SECTION 0: AXIOM-FREE NAT & INT RING / ORDER FOUNDATION (0 AXIOMS)
    ========================================================================= -/

def ZDiff (p n : Nat) : Int := Int.subNatNat p n

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [nat_add_mul_af a 1 b, Nat.one_mul, nat_add_mul_af (a * b) b c, ih]
    rw [nat_add_mul_af a 1 (b * c), Nat.one_mul]

theorem nat_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d)]
  rw [Nat.add_assoc c d b, Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← Nat.add_assoc, hk]

theorem nat_blt_false_both_eq {a b : Nat} (h1 : Nat.blt a b = false) (h2 : Nat.blt b a = false) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' => exact False.elim (Bool.noConfusion h1)
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h2)
    | succ b' =>
      have h1' : Nat.blt a' b' = false := h1
      have h2' : Nat.blt b' a' = false := h2
      exact congrArg Nat.succ (ih h1' h2')

theorem nat_zero_sub_af (m : Nat) : 0 - m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show Nat.pred (0 - m) = 0
    rw [ih]
    rfl

theorem nat_sub_add_left_af (n k : Nat) : n - (n + k) = 0 := by
  induction n with
  | zero => exact nat_zero_sub_af (0 + k)
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem nat_add_sub_left_af (n k : Nat) : (n + k) - n = k := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

theorem zdiff_pos_shift (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  show Int.subNatNat (n + k) n = Int.ofNat k
  unfold Int.subNatNat
  rw [nat_sub_add_left_af n k, nat_add_sub_left_af n k]

theorem zdiff_pos (k : Nat) : ZDiff k 0 = Int.ofNat k := by
  have h := zdiff_pos_shift k 0
  rw [Nat.zero_add] at h
  exact h

theorem zdiff_neg_shift (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  show Int.subNatNat p (p + (k + 1)) = Int.negSucc k
  unfold Int.subNatNat
  rw [nat_add_sub_left_af p (k + 1)]

theorem zdiff_self_zero (p : Nat) : ZDiff p p = 0 := by
  have h := zdiff_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  show Int.subNatNat (p + 1) (n + 1) = Int.subNatNat p n
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem zdiff_add_add (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, zdiff_succ_succ, ih]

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
      refine ⟨0, ?_, ?_⟩
      · rw [heq, Nat.add_zero]
      · rw [heq]; exact zdiff_self_zero n
    | inr hlt =>
      apply Or.inr
      rcases nat_exists_add_of_le hlt with ⟨k, hk⟩
      have hk2 : p + (k + 1) = n := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact hk
      refine ⟨k, hk2.symm, ?_⟩
      have hz := zdiff_neg_shift p k
      rw [hk2] at hz
      exact hz

theorem zdiff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ZDiff a b = ZDiff c d := by
  have h1 : ZDiff a b = ZDiff (a + d) (b + d) := (zdiff_add_add a b d).symm
  have h2 : ZDiff c d = ZDiff (c + b) (d + b) := (zdiff_add_add c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

theorem int_as_zdiff (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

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
      rw [Nat.add_zero, hk1, hk2, nat_four_swap b k1 d k2, Nat.add_comm (k1 + k2) (b + d)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.negSucc k2 = ZDiff k1 (k2 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2, ← Nat.add_assoc k1 b (c + (k2 + 1)), Nat.add_comm k1 b, ← Nat.add_assoc (b + k1) c (k2 + 1)]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.ofNat k2 = ZDiff k2 (k1 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2, Nat.add_assoc a (k1 + 1) d, Nat.add_comm (k1 + 1) d]
      rw [← Nat.add_assoc a d (k1 + 1), ← Nat.add_assoc k2 (a + d) (k1 + 1)]
      rw [Nat.add_comm k2 (a + d), Nat.add_assoc a d k2]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.negSucc k2 = ZDiff 0 ((k1 + 1) + (k2 + 1)) := by
        show Int.negSucc (Nat.succ (k1 + k2)) = Int.subNatNat 0 ((k1 + 1) + (k2 + 1))
        have h1 : (k1 + 1) + (k2 + 1) = Nat.succ (k1 + k2) + 1 := by
          rw [Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1)]
          rw [← Nat.add_assoc k1 (k2 + 1) 1, ← Nat.add_assoc k1 k2 1]
        rw [h1]; rfl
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
      rw [hk, zdiff_self_zero]; rfl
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
          rw [Nat.zero_mul]; rfl
        | succ k1' =>
          have h1 : Int.ofNat (k1' + 1) * Int.negSucc k2 = Int.negSucc (k1' * (k2 + 1) + k2) := by
            show Int.negOfNat ((k1' + 1) * (k2 + 1)) = Int.negSucc (k1' * (k2 + 1) + k2)
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]; rfl
          have h2 : (k1' + 1) * (k2 + 1) = (k1' * (k2 + 1) + k2) + 1 := by
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
          rw [h1, h2]; rfl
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
        | zero => rw [Nat.mul_zero]; rfl
        | succ k2' =>
          have h1 : Int.negSucc k1 * Int.ofNat (k2' + 1) = Int.negSucc ((k1 + 1) * k2' + k1) := by
            show Int.negOfNat ((k1 + 1) * (k2' + 1)) = Int.negSucc ((k1 + 1) * k2' + k1)
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]; rfl
          have h2 : (k1 + 1) * (k2' + 1) = ((k1 + 1) * k2' + k1) + 1 := by
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
          rw [h1, h2]; rfl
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

theorem ineg_zero : -(0 : Int) = 0 := rfl

theorem isub_eq (x y : Int) : x - y = x + -y := rfl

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

theorem ile_nonneg_ofNat (k : Nat) : (0 : Int) ≤ Int.ofNat k := by
  apply (izdiff_le_iff_nonneg 0 (Int.ofNat k)).2
  exact ⟨k, (izero_add (Int.ofNat k)).symm⟩

theorem ile_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  rcases (izdiff_le_iff_nonneg 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1 hk2
  rw [hk1, hk2]
  exact ile_nonneg_ofNat (k1 + k2)

theorem ilt_iff_exists_succ (x y : Int) : (x < y) ↔ (∃ k : Nat, y = x + Int.ofNat (k + 1)) := by
  constructor
  · intro h
    rcases (izdiff_le_iff_nonneg (x + 1) y).1 h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, iadd_assoc]
    have h1 : (1 : Int) + Int.ofNat k = Int.ofNat (k + 1) := by
      rw [iadd_comm]
      rfl
    rw [h1]
  · intro h
    rcases h with ⟨k, hk⟩
    apply (izdiff_le_iff_nonneg (x + 1) y).2
    refine ⟨k, ?_⟩
    rw [hk, iadd_assoc]
    have h1 : (1 : Int) + Int.ofNat k = Int.ofNat (k + 1) := by
      rw [iadd_comm]
      rfl
    rw [h1]

theorem ilt_add_pos_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rcases (ilt_iff_exists_succ 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1 hk2
  apply (ilt_iff_exists_succ 0 (a + b)).2
  refine ⟨k1 + k2, ?_⟩
  rw [hk1, hk2, izero_add]
  show Int.ofNat ((k1 + 1) + k2) = Int.ofNat ((k1 + k2) + 1)
  rw [Nat.add_assoc k1 1 k2, Nat.add_comm 1 k2, ← Nat.add_assoc]

theorem ilt_add_nonneg_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [iadd_comm]
  exact ilt_add_pos_nonneg hb ha

theorem imul_nonneg_af {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (izdiff_le_iff_nonneg 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1 hk2
  rw [hk1, hk2]
  exact ile_nonneg_ofNat (k1 * k2)

theorem imul_pos_af {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases (ilt_iff_exists_succ 0 a).1 ha with ⟨k1, hk1⟩
  rcases (ilt_iff_exists_succ 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1 hk2
  apply (ilt_iff_exists_succ 0 (a * b)).2
  refine ⟨k1 * (k2 + 1) + k2, ?_⟩
  rw [hk1, hk2, izero_add]
  show Int.ofNat ((k1 + 1) * (k2 + 1)) = Int.ofNat ((k1 * (k2 + 1) + k2) + 1)
  rw [nat_add_mul_af k1 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]

theorem isq_nonneg_af (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact ile_nonneg_ofNat (k * k)
  | negSucc k => exact ile_nonneg_ofNat ((k + 1) * (k + 1))

theorem isq_pos_of_ne_zero_af {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases x with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (hx rfl)
    | succ k' =>
      apply (ilt_iff_exists_succ 0 (Int.ofNat (k' + 1) * Int.ofNat (k' + 1))).2
      refine ⟨k' * (k' + 1) + k', ?_⟩
      rw [izero_add]
      show Int.ofNat ((k' + 1) * (k' + 1)) = Int.ofNat ((k' * (k' + 1) + k') + 1)
      rw [nat_add_mul_af k' 1 (k' + 1), Nat.one_mul, ← Nat.add_assoc]
  | negSucc k =>
    apply (ilt_iff_exists_succ 0 (Int.negSucc k * Int.negSucc k)).2
    refine ⟨k * (k + 1) + k, ?_⟩
    rw [izero_add]
    show Int.ofNat ((k + 1) * (k + 1)) = Int.ofNat ((k * (k + 1) + k) + 1)
    rw [nat_add_mul_af k 1 (k + 1), Nat.one_mul, ← Nat.add_assoc]

theorem isub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := by
  rcases (izdiff_le_iff_nonneg a b).1 h with ⟨k, hk⟩
  have h1 : b - a = Int.ofNat k := by
    rw [hk, isub_eq, iadd_comm a (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [h1]
  exact ile_nonneg_ofNat k

theorem imul_cancel_ne_zero_af {k a b : Int} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  have hsub : k * (a - b) = 0 := by
    rw [isub_eq, imul_add, imul_neg, h, iadd_neg_right]
  have hab0 : a - b = 0 := by
    cases k with
    | ofNat m =>
      cases m with
      | zero => exact False.elim (hk rfl)
      | succ m' =>
        cases hd : a - b with
        | ofNat n =>
          cases n with
          | zero => rfl
          | succ n' =>
            rw [hd] at hsub
            have hnz : (m' + 1) * (n' + 1) = (m' * (n' + 1) + n') + 1 := by
              rw [nat_add_mul_af m' 1 (n' + 1), Nat.one_mul, ← Nat.add_assoc]
            have h0 : (m' + 1) * (n' + 1) = 0 := Int.ofNat.inj hsub
            rw [hnz] at h0
            exact False.elim (Nat.noConfusion h0)
        | negSucc n =>
          rw [hd] at hsub
          have h1 : Int.ofNat (m' + 1) * Int.negSucc n = Int.negSucc (m' * (n + 1) + n) := by
            show Int.negOfNat ((m' + 1) * (n + 1)) = Int.negSucc (m' * (n + 1) + n)
            rw [nat_add_mul_af m' 1 (n + 1), Nat.one_mul, ← Nat.add_assoc]; rfl
          rw [h1] at hsub
          exact False.elim (Int.noConfusion hsub)
    | negSucc m =>
      cases hd : a - b with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n' =>
          rw [hd] at hsub
          have h1 : Int.negSucc m * Int.ofNat (n' + 1) = Int.negSucc ((m + 1) * n' + m) := by
            show Int.negOfNat ((m + 1) * (n' + 1)) = Int.negSucc ((m + 1) * n' + m)
            rw [Nat.mul_add (m + 1) n' 1, Nat.mul_one, ← Nat.add_assoc]; rfl
          rw [h1] at hsub
          exact False.elim (Int.noConfusion hsub)
      | negSucc n =>
        rw [hd] at hsub
        have hnz : (m + 1) * (n + 1) = (m * (n + 1) + n) + 1 := by
          rw [nat_add_mul_af m 1 (n + 1), Nat.one_mul, ← Nat.add_assoc]
        have h0 : (m + 1) * (n + 1) = 0 := Int.ofNat.inj hsub
        rw [hnz] at h0
        exact False.elim (Nat.noConfusion h0)
  have hfin : (a - b) + b = 0 + b := congrArg (fun t => t + b) hab0
  rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at hfin
  exact hfin

/-! =========================================================================
    SECTION 1: AXIOM-FREE STRUCTURAL MULTIVARIATE POLYNOMIAL NORMALIZER
    ========================================================================= -/

inductive Ord3 where
  | lt : Ord3
  | eq : Ord3
  | gt : Ord3

def intIsZero (c : Int) : Bool :=
  match c with
  | Int.ofNat k =>
    match k with
    | 0 => true
    | Nat.succ _ => false
  | Int.negSucc _ => false

theorem intIsZero_true_eq {c : Int} (h : intIsZero c = true) : c = 0 := by
  cases c with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ _ => exact False.elim (Bool.noConfusion h)
  | negSucc _ => exact False.elim (Bool.noConfusion h)

def monoCmp : List Nat → List Nat → Ord3
  | [], [] => Ord3.eq
  | [], _ :: _ => Ord3.lt
  | _ :: _, [] => Ord3.gt
  | x :: xs, y :: ys =>
    if Nat.blt x y then Ord3.lt
    else if Nat.blt y x then Ord3.gt
    else monoCmp xs ys

theorem monoCmp_eq_imp {m1 m2 : List Nat} (h : monoCmp m1 m2 = Ord3.eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil =>
    cases m2 with
    | nil => rfl
    | cons _ _ => exact False.elim (Ord3.noConfusion h)
  | cons x xs ih =>
    cases m2 with
    | nil => exact False.elim (Ord3.noConfusion h)
    | cons y ys =>
      unfold monoCmp at h
      cases h1 : Nat.blt x y with
      | true =>
        rw [h1] at h
        exact False.elim (Ord3.noConfusion h)
      | false =>
        rw [h1] at h
        cases h2 : Nat.blt y x with
        | true =>
          rw [h2] at h
          exact False.elim (Ord3.noConfusion h)
        | false =>
          rw [h2] at h
          have hxy : x = y := nat_blt_false_both_eq h1 h2
          have hxs : xs = ys := ih h
          rw [hxy, hxs]

def monoInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if Nat.blt y x then y :: monoInsert x ys else x :: y :: ys

def monoMul : List Nat → List Nat → List Nat
  | [], m2 => m2
  | x :: xs, m2 => monoInsert x (monoMul xs m2)

def evalMono (env : Nat → Int) : List Nat → Int
  | [] => 1
  | x :: xs => env x * evalMono env xs

theorem evalMono_insert (env : Nat → Int) (x : Nat) (m : List Nat) :
    evalMono env (monoInsert x m) = env x * evalMono env m := by
  induction m with
  | nil => rfl
  | cons y ys ih =>
    unfold monoInsert
    cases Nat.blt y x with
    | false => rfl
    | true =>
      show env y * evalMono env (monoInsert x ys) = env x * (env y * evalMono env ys)
      rw [ih, ← imul_assoc, imul_comm (env y) (env x), imul_assoc]

theorem evalMono_mul (env : Nat → Int) (m1 m2 : List Nat) :
    evalMono env (monoMul m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil =>
    show evalMono env m2 = 1 * evalMono env m2
    exact (ione_mul _).symm
  | cons x xs ih =>
    show evalMono env (monoInsert x (monoMul xs m2)) = (env x * evalMono env xs) * evalMono env m2
    rw [evalMono_insert, ih, imul_assoc]

abbrev Poly := List (Int × List Nat)

def evalPoly (env : Nat → Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMono env m + evalPoly env rest

def polyInsert (c : Int) (m : List Nat) : Poly → Poly
  | [] => match intIsZero c with | true => [] | false => [(c, m)]
  | (c2, m2) :: rest =>
    match monoCmp m m2 with
    | Ord3.lt => match intIsZero c with | true => (c2, m2) :: rest | false => (c, m) :: (c2, m2) :: rest
    | Ord3.eq =>
      match intIsZero (c + c2) with | true => rest | false => (c + c2, m2) :: rest
    | Ord3.gt => (c2, m2) :: polyInsert c m rest

theorem evalPoly_insert (env : Nat → Int) (c : Int) (m : List Nat) (p : Poly) :
    evalPoly env (polyInsert c m p) = c * evalMono env m + evalPoly env p := by
  induction p with
  | nil =>
    unfold polyInsert
    cases hz : intIsZero c with
    | true =>
      have hc0 : c = 0 := intIsZero_true_eq hz
      show 0 = c * evalMono env m + 0
      rw [hc0, izero_mul, iadd_zero]
    | false =>
      show c * evalMono env m + 0 = c * evalMono env m + 0
      rfl
  | cons hd rest ih =>
    rcases hd with ⟨c2, m2⟩
    unfold polyInsert
    cases hcmp : monoCmp m m2 with
    | lt =>
      cases hz : intIsZero c with
      | true =>
        have hc0 : c = 0 := intIsZero_true_eq hz
        show evalPoly env ((c2, m2) :: rest) = c * evalMono env m + evalPoly env ((c2, m2) :: rest)
        rw [hc0, izero_mul, izero_add]
      | false => rfl
    | eq =>
      have hm : m = m2 := monoCmp_eq_imp hcmp
      rw [hm]
      cases hz : intIsZero (c + c2) with
      | true =>
        have hsum0 : c + c2 = 0 := intIsZero_true_eq hz
        show evalPoly env rest = c * evalMono env m2 + (c2 * evalMono env m2 + evalPoly env rest)
        rw [← iadd_assoc, ← iadd_mul, hsum0, izero_mul, izero_add]
      | false =>
        show (c + c2) * evalMono env m2 + evalPoly env rest =
             c * evalMono env m2 + (c2 * evalMono env m2 + evalPoly env rest)
        rw [iadd_mul, iadd_assoc]
    | gt =>
      show c2 * evalMono env m2 + evalPoly env (polyInsert c m rest) =
           c * evalMono env m + (c2 * evalMono env m2 + evalPoly env rest)
      rw [ih, ← iadd_assoc, iadd_comm (c2 * evalMono env m2) (c * evalMono env m), iadd_assoc]

def polyAdd : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: rest, q => polyInsert c m (polyAdd rest q)

theorem evalPoly_add (env : Nat → Int) (p q : Poly) :
    evalPoly env (polyAdd p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => exact (izero_add _).symm
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    show evalPoly env (polyInsert c m (polyAdd rest q)) = (c * evalMono env m + evalPoly env rest) + evalPoly env q
    rw [evalPoly_insert, ih, iadd_assoc]

def polyNeg : Poly → Poly
  | [] => []
  | (c, m) :: rest => (-c, m) :: polyNeg rest

theorem evalPoly_neg (env : Nat → Int) (p : Poly) :
    evalPoly env (polyNeg p) = -(evalPoly env p) := by
  induction p with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    show (-c) * evalMono env m + evalPoly env (polyNeg rest) = -(c * evalMono env m + evalPoly env rest)
    rw [ih, ineg_mul, ineg_add]

def polyScaleTerm (c : Int) (m : List Nat) : Poly → Poly
  | [] => []
  | (c2, m2) :: rest => polyInsert (c * c2) (monoMul m m2) (polyScaleTerm c m rest)

theorem evalPoly_scaleTerm (env : Nat → Int) (c : Int) (m : List Nat) (p : Poly) :
    evalPoly env (polyScaleTerm c m p) = (c * evalMono env m) * evalPoly env p := by
  induction p with
  | nil => exact (imul_zero _).symm
  | cons hd rest ih =>
    rcases hd with ⟨c2, m2⟩
    show evalPoly env (polyInsert (c * c2) (monoMul m m2) (polyScaleTerm c m rest)) =
         (c * evalMono env m) * (c2 * evalMono env m2 + evalPoly env rest)
    rw [evalPoly_insert, ih, evalMono_mul, imul_add]
    have hterm : (c * c2) * (evalMono env m * evalMono env m2) = (c * evalMono env m) * (c2 * evalMono env m2) := by
      rw [imul_assoc, ← imul_assoc c2 (evalMono env m) (evalMono env m2)]
      rw [imul_comm c2 (evalMono env m), imul_assoc (evalMono env m) c2 (evalMono env m2), ← imul_assoc]
    rw [hterm]

def polyMul : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, q => polyAdd (polyScaleTerm c m q) (polyMul rest q)

theorem evalPoly_mul (env : Nat → Int) (p q : Poly) :
    evalPoly env (polyMul p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => exact (izero_mul _).symm
  | cons hd rest ih =>
    rcases hd with ⟨c, m⟩
    show evalPoly env (polyAdd (polyScaleTerm c m q) (polyMul rest q)) =
         (c * evalMono env m + evalPoly env rest) * evalPoly env q
    rw [evalPoly_add, evalPoly_scaleTerm, ih, iadd_mul]

inductive PExpr where
  | lit : Int → PExpr
  | var : Nat → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | neg : PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def evalExpr (env : Nat → Int) : PExpr → Int
  | PExpr.lit k => k
  | PExpr.var i => env i
  | PExpr.add a b => evalExpr env a + evalExpr env b
  | PExpr.sub a b => evalExpr env a - evalExpr env b
  | PExpr.neg a => -(evalExpr env a)
  | PExpr.mul a b => evalExpr env a * evalExpr env b

def normExpr : PExpr → Poly
  | PExpr.lit k => match intIsZero k with | true => [] | false => [(k, [])]
  | PExpr.var i => [(1, [i])]
  | PExpr.add a b => polyAdd (normExpr a) (normExpr b)
  | PExpr.sub a b => polyAdd (normExpr a) (polyNeg (normExpr b))
  | PExpr.neg a => polyNeg (normExpr a)
  | PExpr.mul a b => polyMul (normExpr a) (normExpr b)

theorem evalExpr_eq_norm (env : Nat → Int) (e : PExpr) :
    evalExpr env e = evalPoly env (normExpr e) := by
  induction e with
  | lit k =>
    unfold evalExpr normExpr
    cases hz : intIsZero k with
    | true => exact intIsZero_true_eq hz
    | false =>
      show k = k * 1 + 0
      rw [imul_one, iadd_zero]
  | var i =>
    show env i = 1 * (env i * 1) + 0
    rw [imul_one, ione_mul, iadd_zero]
  | add a b iha ihb =>
    show evalExpr env a + evalExpr env b = evalPoly env (polyAdd (normExpr a) (normExpr b))
    rw [evalPoly_add, iha, ihb]
  | sub a b iha ihb =>
    show evalExpr env a - evalExpr env b = evalPoly env (polyAdd (normExpr a) (polyNeg (normExpr b)))
    rw [isub_eq, evalPoly_add, evalPoly_neg, iha, ihb]
  | neg a iha =>
    show -(evalExpr env a) = evalPoly env (polyNeg (normExpr a))
    rw [evalPoly_neg, iha]
  | mul a b iha ihb =>
    show evalExpr env a * evalExpr env b = evalPoly env (polyMul (normExpr a) (normExpr b))
    rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → Int) (e1 e2 : PExpr) (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [evalExpr_eq_norm env e1, evalExpr_eq_norm env e2, h]

/-! =========================================================================
    SECTION 2: 3D VECTORS, MATRICES, IsScaledSO3, AND EULER-RODRIGUES SO(3)
    ========================================================================= -/

structure Vec3 where
  x : Int
  y : Int
  z : Int

structure Mat3 where
  r0 : Vec3
  r1 : Vec3
  r2 : Vec3

def vZero : Vec3 := ⟨0, 0, 0⟩

def vAdd (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def vSub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def vNeg (u : Vec3) : Vec3 := ⟨-u.x, -u.y, -u.z⟩
def vScale (k : Int) (u : Vec3) : Vec3 := ⟨k * u.x, k * u.y, k * u.z⟩
def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def normSq3 (u : Vec3) : Int := dot3 u u

def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

def matTranspose (A : Mat3) : Mat3 :=
  ⟨⟨A.r0.x, A.r1.x, A.r2.x⟩, ⟨A.r0.y, A.r1.y, A.r2.y⟩, ⟨A.r0.z, A.r1.z, A.r2.z⟩⟩

def matVec (A : Mat3) (v : Vec3) : Vec3 :=
  ⟨dot3 A.r0 v, dot3 A.r1 v, dot3 A.r2 v⟩

def matMul (A B : Mat3) : Mat3 :=
  let Bt := matTranspose B
  ⟨⟨dot3 A.r0 Bt.r0, dot3 A.r0 Bt.r1, dot3 A.r0 Bt.r2⟩,
   ⟨dot3 A.r1 Bt.r0, dot3 A.r1 Bt.r1, dot3 A.r1 Bt.r2⟩,
   ⟨dot3 A.r2 Bt.r0, dot3 A.r2 Bt.r1, dot3 A.r2 Bt.r2⟩⟩

def matId : Mat3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

def matScale (k : Int) (A : Mat3) : Mat3 :=
  ⟨vScale k A.r0, vScale k A.r1, vScale k A.r2⟩

def det3 (A : Mat3) : Int := dot3 A.r0 (cross3 A.r1 A.r2)

def colsMat (u v w : Vec3) : Mat3 := matTranspose ⟨u, v, w⟩

structure IsScaledSO3 (R : Mat3) (s : Int) : Prop where
  orth_l : matMul (matTranspose R) R = matScale (s * s) matId
  orth_r : matMul R (matTranspose R) = matScale (s * s) matId
  det_eq : det3 R = s * s * s

theorem vec3_ext {u v : Vec3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only at hx hy hz; rw [hx, hy, hz]

theorem mat3_ext {A B : Mat3} (h0 : A.r0 = B.r0) (h1 : A.r1 = B.r1) (h2 : A.r2 = B.r2) : A = B := by
  cases A; cases B; simp only at h0 h1 h2; rw [h0, h1, h2]

theorem dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  unfold dot3
  rw [imul_comm u.x v.x, imul_comm u.y v.y, imul_comm u.z v.z]

theorem dot3_add_right (u v w : Vec3) : dot3 u (vAdd v w) = dot3 u v + dot3 u w := by
  let env : Nat → Int := fun
    | 0 => u.x | 1 => u.y | 2 => u.z
    | 3 => v.x | 4 => v.y | 5 => v.z
    | 6 => w.x | 7 => w.y | 8 => w.z | _ => 0
  have h := poly_eq_of_norm env
    (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.var 3) (PExpr.var 6)))
                          (PExpr.mul (PExpr.var 1) (PExpr.add (PExpr.var 4) (PExpr.var 7))))
               (PExpr.mul (PExpr.var 2) (PExpr.add (PExpr.var 5) (PExpr.var 8))))
    (PExpr.add (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3))
                                     (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                          (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
               (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 6))
                                     (PExpr.mul (PExpr.var 1) (PExpr.var 7)))
                          (PExpr.mul (PExpr.var 2) (PExpr.var 8))))
    rfl
  exact h

theorem dot3_add_left (u v w : Vec3) : dot3 (vAdd u v) w = dot3 u w + dot3 v w := by
  rw [dot3_comm, dot3_add_right, dot3_comm w u, dot3_comm w v]

theorem dot3_scale_right (k : Int) (u v : Vec3) : dot3 u (vScale k v) = k * dot3 u v := by
  unfold dot3 vScale
  rw [imul_add, imul_add]
  rw [← imul_assoc u.x k v.x, imul_comm u.x k, imul_assoc k u.x v.x]
  rw [← imul_assoc u.y k v.y, imul_comm u.y k, imul_assoc k u.y v.y]
  rw [← imul_assoc u.z k v.z, imul_comm u.z k, imul_assoc k u.z v.z]

theorem dot3_scale_left (k : Int) (u v : Vec3) : dot3 (vScale k u) v = k * dot3 u v := by
  rw [dot3_comm, dot3_scale_right, dot3_comm]

theorem dot3_zero_right (u : Vec3) : dot3 u vZero = 0 := by
  unfold dot3 vZero
  rw [imul_zero, imul_zero, imul_zero, iadd_zero, iadd_zero]

theorem dot3_zero_left (u : Vec3) : dot3 vZero u = 0 := by
  rw [dot3_comm, dot3_zero_right]

theorem normSq3_nonneg (u : Vec3) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  exact ile_add_nonneg (ile_add_nonneg (isq_nonneg_af u.x) (isq_nonneg_af u.y)) (isq_nonneg_af u.z)

theorem normSq3_pos_of_ne_zero {u : Vec3} (hu : u ≠ vZero) : 0 < normSq3 u := by
  unfold normSq3 dot3
  cases hx : intIsZero u.x with
  | false =>
    have hxn : u.x ≠ 0 := by
      intro h0; rw [h0] at hx; exact Bool.noConfusion hx
    exact ilt_add_pos_nonneg (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hxn) (isq_nonneg_af u.y)) (isq_nonneg_af u.z)
  | true =>
    have hx0 : u.x = 0 := intIsZero_true_eq hx
    cases hy : intIsZero u.y with
    | false =>
      have hyn : u.y ≠ 0 := by
        intro h0; rw [h0] at hy; exact Bool.noConfusion hy
      exact ilt_add_pos_nonneg (ilt_add_nonneg_pos (isq_nonneg_af u.x) (isq_pos_of_ne_zero_af hyn)) (isq_nonneg_af u.z)
    | true =>
      have hy0 : u.y = 0 := intIsZero_true_eq hy
      cases hz : intIsZero u.z with
      | false =>
        have hzn : u.z ≠ 0 := by
          intro h0; rw [h0] at hz; exact Bool.noConfusion hz
        exact ilt_add_nonneg_pos (ile_add_nonneg (isq_nonneg_af u.x) (isq_nonneg_af u.y)) (isq_pos_of_ne_zero_af hzn)
      | true =>
        have hz0 : u.z = 0 := intIsZero_true_eq hz
        exact False.elim (hu (vec3_ext hx0 hy0 hz0))

theorem imul_four_swap_af (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

theorem iadd_four_swap_af (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

theorem isub_sq_af (x y : Int) : (x - y) * (x - y) = (x * x + y * y) - 2 * (x * y) := by
  let env : Nat → Int := fun | 0 => x | 1 => y | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let d := PExpr.sub (p 0) (p 1)
  let rhs := PExpr.sub (PExpr.add (PExpr.mul (p 0) (p 0)) (PExpr.mul (p 1) (p 1)))
                       (PExpr.mul (PExpr.lit 2) (PExpr.mul (p 0) (p 1)))
  exact poly_eq_of_norm env (PExpr.mul d d) rhs rfl

theorem vec3_lagrange_identity (u v : Vec3) :
    normSq3 u * normSq3 v - dot3 u v * dot3 u v = normSq3 (cross3 u v) := by
  unfold normSq3 dot3 cross3
  rw [iadd_mul, iadd_mul, imul_add, imul_add, imul_add, imul_add, imul_add, imul_add]
  rw [imul_four_swap_af u.x u.x v.x v.x, imul_four_swap_af u.x u.x v.y v.y, imul_four_swap_af u.x u.x v.z v.z]
  rw [imul_four_swap_af u.y u.y v.x v.x, imul_four_swap_af u.y u.y v.y v.y, imul_four_swap_af u.y u.y v.z v.z]
  rw [imul_four_swap_af u.z u.z v.x v.x, imul_four_swap_af u.z u.z v.y v.y, imul_four_swap_af u.z u.z v.z v.z]
  have hxy : (u.x * v.x) * (u.y * v.y) = (u.x * v.y) * (u.y * v.x) := by
    rw [imul_four_swap_af u.x v.x u.y v.y, imul_four_swap_af u.x v.y u.y v.x, imul_comm v.x v.y]
  have hyz : (u.y * v.y) * (u.z * v.z) = (u.y * v.z) * (u.z * v.y) := by
    rw [imul_four_swap_af u.y v.y u.z v.z, imul_four_swap_af u.y v.z u.z v.y, imul_comm v.y v.z]
  have hzx : (u.z * v.z) * (u.x * v.x) = (u.z * v.x) * (u.x * v.z) := by
    rw [imul_four_swap_af u.z v.z u.x v.x, imul_four_swap_af u.z v.x u.x v.z, imul_comm v.z v.x]
  have hcore : ∀ a b c p1 q1 p2 q2 p3 q3 : Int,
      a * b = p3 * q3 → b * c = p1 * q1 → c * a = p2 * q2 →
      (((a * a + p3 * p3 + q2 * q2) + (q3 * q3 + b * b + p1 * p1)) + (p2 * p2 + q1 * q1 + c * c)) -
      ((a + b + c) * (a + b + c)) =
      (p1 - q1) * (p1 - q1) + (p2 - q2) * (p2 - q2) + (p3 - q3) * (p3 - q3) := by
    intro a b c p1 q1 p2 q2 p3 q3 hab hbc hca
    have hsq : (a + b + c) * (a + b + c) =
               (a * a + b * b + c * c) + (2 * (b * c) + 2 * (c * a) + 2 * (a * b)) := by
      let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | _ => 0
      let p (i : Nat) : PExpr := PExpr.var i
      let s := PExpr.add (PExpr.add (p 0) (p 1)) (p 2)
      let d0 := PExpr.add (PExpr.add (PExpr.mul (p 0) (p 0)) (PExpr.mul (p 1) (p 1))) (PExpr.mul (p 2) (p 2))
      let d1 := PExpr.add (PExpr.add (PExpr.mul (PExpr.lit 2) (PExpr.mul (p 1) (p 2)))
                                     (PExpr.mul (PExpr.lit 2) (PExpr.mul (p 2) (p 0))))
                          (PExpr.mul (PExpr.lit 2) (PExpr.mul (p 0) (p 1)))
      exact poly_eq_of_norm env (PExpr.mul s s) (PExpr.add d0 d1) rfl
    have hrearr :
        (((a * a + p3 * p3 + q2 * q2) + (q3 * q3 + b * b + p1 * p1)) + (p2 * p2 + q1 * q1 + c * c)) =
        (a * a + b * b + c * c) + ((p1 * p1 + q1 * q1) + (p2 * p2 + q2 * q2) + (p3 * p3 + q3 * q3)) := by
      let env : Nat → Int := fun
        | 0 => a * a | 1 => b * b | 2 => c * c
        | 3 => p1 * p1 | 4 => q1 * q1 | 5 => p2 * p2 | 6 => q2 * q2 | 7 => p3 * p3 | 8 => q3 * q3 | _ => 0
      let p (i : Nat) : PExpr := PExpr.var i
      let lhs := PExpr.add (PExpr.add (PExpr.add (PExpr.add (p 0) (p 7)) (p 6)) (PExpr.add (PExpr.add (p 8) (p 1)) (p 3)))
                           (PExpr.add (PExpr.add (p 5) (p 4)) (p 2))
      let rhs := PExpr.add (PExpr.add (PExpr.add (p 0) (p 1)) (p 2))
                           (PExpr.add (PExpr.add (PExpr.add (p 3) (p 4)) (PExpr.add (p 5) (p 6))) (PExpr.add (p 7) (p 8)))
      exact poly_eq_of_norm env lhs rhs rfl
    rw [hrearr, hsq, hab, hbc, hca, isub_sq_af, isub_sq_af, isub_sq_af]
    have hfin : ∀ D S1 S2 S3 T1 T2 T3 : Int,
        (D + (S1 + S2 + S3)) - (D + (T1 + T2 + T3)) = (S1 - T1) + (S2 - T2) + (S3 - T3) := by
      intro D S1 S2 S3 T1 T2 T3
      let env : Nat → Int := fun
        | 0 => D | 1 => S1 | 2 => S2 | 3 => S3 | 4 => T1 | 5 => T2 | 6 => T3 | _ => 0
      let p (i : Nat) : PExpr := PExpr.var i
      let lhs := PExpr.sub (PExpr.add (p 0) (PExpr.add (PExpr.add (p 1) (p 2)) (p 3)))
                           (PExpr.add (p 0) (PExpr.add (PExpr.add (p 4) (p 5)) (p 6)))
      let rhs := PExpr.add (PExpr.add (PExpr.sub (p 1) (p 4)) (PExpr.sub (p 2) (p 5))) (PExpr.sub (p 3) (p 6))
      exact poly_eq_of_norm env lhs rhs rfl
    exact hfin (a * a + b * b + c * c) (p1 * p1 + q1 * q1) (p2 * p2 + q2 * q2) (p3 * p3 + q3 * q3)
               (2 * (p1 * q1)) (2 * (p2 * q2)) (2 * (p3 * q3))
  exact hcore (u.x * v.x) (u.y * v.y) (u.z * v.z) (u.y * v.z) (u.z * v.y) (u.z * v.x) (u.x * v.z) (u.x * v.y) (u.y * v.x) hxy hyz hzx

theorem vec3_cauchy_schwarz (u v : Vec3) : 0 ≤ normSq3 u * normSq3 v - dot3 u v * dot3 u v := by
  rw [vec3_lagrange_identity]
  exact normSq3_nonneg (cross3 u v)

theorem matVec_zero (A : Mat3) : matVec A vZero = vZero := by
  apply vec3_ext <;> exact dot3_zero_right _

theorem matVec_add (A : Mat3) (u v : Vec3) : matVec A (vAdd u v) = vAdd (matVec A u) (matVec A v) := by
  apply vec3_ext <;> exact dot3_add_right _ u v

theorem matVec_scale (A : Mat3) (k : Int) (u : Vec3) : matVec A (vScale k u) = vScale k (matVec A u) := by
  apply vec3_ext <;> exact dot3_scale_right k _ u

theorem matVec_id (u : Vec3) : matVec matId u = u := by
  apply vec3_ext
  · show 1 * u.x + 0 * u.y + 0 * u.z = u.x
    rw [ione_mul, izero_mul, izero_mul, iadd_zero, iadd_zero]
  · show 0 * u.x + 1 * u.y + 0 * u.z = u.y
    rw [izero_mul, ione_mul, izero_mul, izero_add, iadd_zero]
  · show 0 * u.x + 0 * u.y + 1 * u.z = u.z
    rw [izero_mul, izero_mul, ione_mul, iadd_zero, izero_add]

theorem matVec_scale_mat (k : Int) (A : Mat3) (u : Vec3) :
    matVec (matScale k A) u = vScale k (matVec A u) := by
  apply vec3_ext <;> exact dot3_scale_left k _ u

theorem matVec_transpose_dot (A : Mat3) (u v : Vec3) :
    dot3 u (matVec A v) = dot3 (matVec (matTranspose A) u) v := by
  let env : Nat → Int := fun
    | 0 => A.r0.x | 1 => A.r0.y | 2 => A.r0.z
    | 3 => A.r1.x | 4 => A.r1.y | 5 => A.r1.z
    | 6 => A.r2.x | 7 => A.r2.y | 8 => A.r2.z
    | 9 => u.x | 10 => u.y | 11 => u.z
    | 12 => v.x | 13 => v.y | 14 => v.z | _ => 0
  let rdot (a b c x y z : Nat) : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (PExpr.var a) (PExpr.var x))
                         (PExpr.mul (PExpr.var b) (PExpr.var y)))
              (PExpr.mul (PExpr.var c) (PExpr.var z))
  let lhs : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (PExpr.var 9) (rdot 0 1 2 12 13 14))
                         (PExpr.mul (PExpr.var 10) (rdot 3 4 5 12 13 14)))
              (PExpr.mul (PExpr.var 11) (rdot 6 7 8 12 13 14))
  let rhs : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (rdot 0 3 6 9 10 11) (PExpr.var 12))
                         (PExpr.mul (rdot 1 4 7 9 10 11) (PExpr.var 13)))
              (PExpr.mul (rdot 2 5 8 9 10 11) (PExpr.var 14))
  exact poly_eq_of_norm env lhs rhs rfl

theorem matVec_mul_row (r : Vec3) (B : Mat3) (v : Vec3) :
    dot3 ⟨dot3 r (matTranspose B).r0, dot3 r (matTranspose B).r1, dot3 r (matTranspose B).r2⟩ v =
    dot3 r (matVec B v) := by
  let env : Nat → Int := fun
    | 0 => r.x | 1 => r.y | 2 => r.z
    | 3 => B.r0.x | 4 => B.r0.y | 5 => B.r0.z
    | 6 => B.r1.x | 7 => B.r1.y | 8 => B.r1.z
    | 9 => B.r2.x | 10 => B.r2.y | 11 => B.r2.z
    | 12 => v.x | 13 => v.y | 14 => v.z | _ => 0
  let rdot (a b c x y z : Nat) : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (PExpr.var a) (PExpr.var x))
                         (PExpr.mul (PExpr.var b) (PExpr.var y)))
              (PExpr.mul (PExpr.var c) (PExpr.var z))
  let lhs : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (rdot 0 1 2 3 6 9) (PExpr.var 12))
                         (PExpr.mul (rdot 0 1 2 4 7 10) (PExpr.var 13)))
              (PExpr.mul (rdot 0 1 2 5 8 11) (PExpr.var 14))
  let rhs : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (rdot 3 4 5 12 13 14))
                         (PExpr.mul (PExpr.var 1) (rdot 6 7 8 12 13 14)))
              (PExpr.mul (PExpr.var 2) (rdot 9 10 11 12 13 14))
  exact poly_eq_of_norm env lhs rhs rfl

theorem matVec_mul (A B : Mat3) (v : Vec3) : matVec (matMul A B) v = matVec A (matVec B v) := by
  apply vec3_ext
  · exact matVec_mul_row A.r0 B v
  · exact matVec_mul_row A.r1 B v
  · exact matVec_mul_row A.r2 B v

theorem isScaledSO3_dot_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s) (u v : Vec3) :
    dot3 (matVec R u) (matVec R v) = (s * s) * dot3 u v := by
  rw [matVec_transpose_dot R (matVec R u) v]
  rw [← matVec_mul (matTranspose R) R u, hR.orth_l, matVec_scale_mat, matVec_id, dot3_scale_left]

theorem isScaledSO3_normSq_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s) (u : Vec3) :
    normSq3 (matVec R u) = (s * s) * normSq3 u :=
  isScaledSO3_dot_invariance hR u u

theorem det3_transpose (A : Mat3) : det3 (matTranspose A) = det3 A := by
  let env : Nat → Int := fun
    | 0 => A.r0.x | 1 => A.r0.y | 2 => A.r0.z
    | 3 => A.r1.x | 4 => A.r1.y | 5 => A.r1.z
    | 6 => A.r2.x | 7 => A.r2.y | 8 => A.r2.z | _ => 0
  let detE (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Nat) : PExpr :=
    PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.var a00) (PExpr.sub (PExpr.mul (PExpr.var a11) (PExpr.var a22)) (PExpr.mul (PExpr.var a12) (PExpr.var a21))))
        (PExpr.mul (PExpr.var a01) (PExpr.sub (PExpr.mul (PExpr.var a12) (PExpr.var a20)) (PExpr.mul (PExpr.var a10) (PExpr.var a22)))))
      (PExpr.mul (PExpr.var a02) (PExpr.sub (PExpr.mul (PExpr.var a10) (PExpr.var a21)) (PExpr.mul (PExpr.var a11) (PExpr.var a20))))
  exact poly_eq_of_norm env (detE 0 3 6 1 4 7 2 5 8) (detE 0 1 2 3 4 5 6 7 8) rfl

theorem matMul_colsMat (R : Mat3) (u v w : Vec3) :
    matMul R (colsMat u v w) = colsMat (matVec R u) (matVec R v) (matVec R w) := by
  apply mat3_ext <;> apply vec3_ext <;> rfl

def linComb3 (c : Vec3) (b0 b1 b2 : Vec3) : Vec3 :=
  vAdd (vAdd (vScale c.x b0) (vScale c.y b1)) (vScale c.z b2)

theorem matMul_row_eq_linComb (r : Vec3) (B : Mat3) :
    (⟨dot3 r (matTranspose B).r0, dot3 r (matTranspose B).r1, dot3 r (matTranspose B).r2⟩ : Vec3) =
    linComb3 r B.r0 B.r1 B.r2 := by
  apply vec3_ext <;> rfl

theorem matMul_eq_linComb (A B : Mat3) :
    matMul A B = ⟨linComb3 A.r0 B.r0 B.r1 B.r2, linComb3 A.r1 B.r0 B.r1 B.r2, linComb3 A.r2 B.r0 B.r1 B.r2⟩ := by
  apply mat3_ext <;> apply vec3_ext <;> rfl

theorem det3_add_r0 (u1 u2 v w : Vec3) :
    det3 ⟨vAdd u1 u2, v, w⟩ = det3 ⟨u1, v, w⟩ + det3 ⟨u2, v, w⟩ :=
  dot3_add_left u1 u2 (cross3 v w)

theorem det3_scale_r0 (k : Int) (u v w : Vec3) :
    det3 ⟨vScale k u, v, w⟩ = k * det3 ⟨u, v, w⟩ :=
  dot3_scale_left k u (cross3 v w)

theorem det3_cycle (u v w : Vec3) : det3 ⟨u, v, w⟩ = det3 ⟨v, w, u⟩ := by
  let env : Nat → Int := fun
    | 0 => u.x | 1 => u.y | 2 => u.z
    | 3 => v.x | 4 => v.y | 5 => v.z
    | 6 => w.x | 7 => w.y | 8 => w.z | _ => 0
  let detE (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : PExpr :=
    PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.var a0) (PExpr.sub (PExpr.mul (PExpr.var b1) (PExpr.var c2)) (PExpr.mul (PExpr.var b2) (PExpr.var c1))))
        (PExpr.mul (PExpr.var a1) (PExpr.sub (PExpr.mul (PExpr.var b2) (PExpr.var c0)) (PExpr.mul (PExpr.var b0) (PExpr.var c2)))))
      (PExpr.mul (PExpr.var a2) (PExpr.sub (PExpr.mul (PExpr.var b0) (PExpr.var c1)) (PExpr.mul (PExpr.var b1) (PExpr.var c0))))
  exact poly_eq_of_norm env (detE 0 1 2 3 4 5 6 7 8) (detE 3 4 5 6 7 8 0 1 2) rfl

theorem det3_swap_r01 (u v w : Vec3) : det3 ⟨u, v, w⟩ = -(det3 ⟨v, u, w⟩) := by
  let env : Nat → Int := fun
    | 0 => u.x | 1 => u.y | 2 => u.z
    | 3 => v.x | 4 => v.y | 5 => v.z
    | 6 => w.x | 7 => w.y | 8 => w.z | _ => 0
  let detE (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : PExpr :=
    PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.var a0) (PExpr.sub (PExpr.mul (PExpr.var b1) (PExpr.var c2)) (PExpr.mul (PExpr.var b2) (PExpr.var c1))))
        (PExpr.mul (PExpr.var a1) (PExpr.sub (PExpr.mul (PExpr.var b2) (PExpr.var c0)) (PExpr.mul (PExpr.var b0) (PExpr.var c2)))))
      (PExpr.mul (PExpr.var a2) (PExpr.sub (PExpr.mul (PExpr.var b0) (PExpr.var c1)) (PExpr.mul (PExpr.var b1) (PExpr.var c0))))
  exact poly_eq_of_norm env (detE 0 1 2 3 4 5 6 7 8) (PExpr.neg (detE 3 4 5 0 1 2 6 7 8)) rfl

theorem det3_dup_r01 (u w : Vec3) : det3 ⟨u, u, w⟩ = 0 := by
  let env : Nat → Int := fun
    | 0 => u.x | 1 => u.y | 2 => u.z
    | 3 => w.x | 4 => w.y | 5 => w.z | _ => 0
  let detE (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : PExpr :=
    PExpr.add
      (PExpr.add
        (PExpr.mul (PExpr.var a0) (PExpr.sub (PExpr.mul (PExpr.var b1) (PExpr.var c2)) (PExpr.mul (PExpr.var b2) (PExpr.var c1))))
        (PExpr.mul (PExpr.var a1) (PExpr.sub (PExpr.mul (PExpr.var b2) (PExpr.var c0)) (PExpr.mul (PExpr.var b0) (PExpr.var c2)))))
      (PExpr.mul (PExpr.var a2) (PExpr.sub (PExpr.mul (PExpr.var b0) (PExpr.var c1)) (PExpr.mul (PExpr.var b1) (PExpr.var c0))))
  exact poly_eq_of_norm env (detE 0 1 2 0 1 2 3 4 5) (PExpr.lit 0) rfl

theorem det3_dup_r02 (u v : Vec3) : det3 ⟨u, v, u⟩ = 0 := by
  rw [det3_cycle, det3_cycle]
  exact det3_dup_r01 u v

theorem det3_dup_r12 (u v : Vec3) : det3 ⟨u, v, v⟩ = 0 := by
  rw [det3_cycle]
  exact det3_dup_r01 v u

theorem det3_add_r1 (u v1 v2 w : Vec3) :
    det3 ⟨u, vAdd v1 v2, w⟩ = det3 ⟨u, v1, w⟩ + det3 ⟨u, v2, w⟩ := by
  rw [det3_cycle u (vAdd v1 v2) w, det3_add_r0]
  rw [det3_cycle v1 w u, det3_cycle w u v1, det3_cycle v2 w u, det3_cycle w u v2]

theorem det3_scale_r1 (k : Int) (u v w : Vec3) :
    det3 ⟨u, vScale k v, w⟩ = k * det3 ⟨u, v, w⟩ := by
  rw [det3_cycle u (vScale k v) w, det3_scale_r0, det3_cycle v w u, det3_cycle w u v]

theorem det3_add_r2 (u v w1 w2 : Vec3) :
    det3 ⟨u, v, vAdd w1 w2⟩ = det3 ⟨u, v, w1⟩ + det3 ⟨u, v, w2⟩ := by
  rw [det3_cycle u v (vAdd w1 w2), det3_cycle v (vAdd w1 w2) u, det3_add_r0]
  rw [det3_cycle w1 u v, det3_cycle w2 u v]

theorem det3_scale_r2 (k : Int) (u v w : Vec3) :
    det3 ⟨u, v, vScale k w⟩ = k * det3 ⟨u, v, w⟩ := by
  rw [det3_cycle u v (vScale k w), det3_cycle v (vScale k w) u, det3_scale_r0, det3_cycle w u v]

theorem det3_linComb_r0 (c b0 b1 b2 v w : Vec3) :
    det3 ⟨linComb3 c b0 b1 b2, v, w⟩ =
    c.x * det3 ⟨b0, v, w⟩ + c.y * det3 ⟨b1, v, w⟩ + c.z * det3 ⟨b2, v, w⟩ := by
  unfold linComb3
  rw [det3_add_r0, det3_add_r0, det3_scale_r0, det3_scale_r0, det3_scale_r0]

theorem det3_linComb_r1 (c u b0 b1 b2 w : Vec3) :
    det3 ⟨u, linComb3 c b0 b1 b2, w⟩ =
    c.x * det3 ⟨u, b0, w⟩ + c.y * det3 ⟨u, b1, w⟩ + c.z * det3 ⟨u, b2, w⟩ := by
  unfold linComb3
  rw [det3_add_r1, det3_add_r1, det3_scale_r1, det3_scale_r1, det3_scale_r1]

theorem det3_linComb_r2 (c u v b0 b1 b2 : Vec3) :
    det3 ⟨u, v, linComb3 c b0 b1 b2⟩ =
    c.x * det3 ⟨u, v, b0⟩ + c.y * det3 ⟨u, v, b1⟩ + c.z * det3 ⟨u, v, b2⟩ := by
  unfold linComb3
  rw [det3_add_r2, det3_add_r2, det3_scale_r2, det3_scale_r2, det3_scale_r2]

theorem det3_swap_r12 (u v w : Vec3) : det3 ⟨u, v, w⟩ = -(det3 ⟨u, w, v⟩) := by
  rw [det3_cycle, det3_swap_r01, ← det3_cycle]

theorem det3_swap_r02 (u v w : Vec3) : det3 ⟨u, v, w⟩ = -(det3 ⟨w, v, u⟩) := by
  rw [det3_swap_r01, det3_cycle, det3_cycle, det3_swap_r01, ineg_neg, det3_cycle, det3_swap_r01, det3_cycle]

theorem det3_mul (A B : Mat3) : det3 (matMul A B) = det3 A * det3 B := by
  rw [matMul_eq_linComb, det3_linComb_r0]
  rw [det3_linComb_r1, det3_linComb_r1, det3_linComb_r1]
  rw [det3_linComb_r2, det3_linComb_r2, det3_linComb_r2]
  rw [det3_linComb_r2, det3_linComb_r2, det3_linComb_r2]
  rw [det3_linComb_r2, det3_linComb_r2, det3_linComb_r2]
  rw [det3_dup_r01, det3_dup_r01, det3_dup_r01]
  rw [det3_dup_r01, det3_dup_r01, det3_dup_r01]
  rw [det3_dup_r01, det3_dup_r01, det3_dup_r01]
  rw [det3_dup_r02, det3_dup_r02, det3_dup_r02]
  rw [det3_dup_r02, det3_dup_r02, det3_dup_r02]
  rw [det3_dup_r12, det3_dup_r12, det3_dup_r12]
  rw [det3_dup_r12, det3_dup_r12, det3_dup_r12]
  have h021 : det3 ⟨B.r0, B.r2, B.r1⟩ = -(det3 B) := by
    rw [det3_swap_r12]
  have h102 : det3 ⟨B.r1, B.r0, B.r2⟩ = -(det3 B) := by
    rw [det3_swap_r01]
  have h120 : det3 ⟨B.r1, B.r2, B.r0⟩ = det3 B := by
    rw [← det3_cycle]
  have h201 : det3 ⟨B.r2, B.r0, B.r1⟩ = det3 B := by
    rw [det3_cycle]
  have h210 : det3 ⟨B.r2, B.r1, B.r0⟩ = -(det3 B) := by
    rw [det3_swap_r02]
  have h012 : det3 ⟨B.r0, B.r1, B.r2⟩ = det3 B := rfl
  rw [h012, h021, h102, h120, h201, h210]
  simp only [imul_zero, iadd_zero, izero_add]
  let dB := det3 B
  let env : Nat → Int := fun
    | 0 => A.r0.x | 1 => A.r0.y | 2 => A.r0.z
    | 3 => A.r1.x | 4 => A.r1.y | 5 => A.r1.z
    | 6 => A.r2.x | 7 => A.r2.y | 8 => A.r2.z
    | 9 => dB | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let pB := p 9
  let nB := PExpr.neg (p 9)
  let t (c v : PExpr) : PExpr := PExpr.mul c v
  let s3 (a b c : PExpr) : PExpr := PExpr.add (PExpr.add a b) c
  let lhs := s3
    (t (p 0) (PExpr.add (t (p 4) (t (p 8) pB)) (t (p 5) (t (p 7) nB))))
    (t (p 1) (PExpr.add (t (p 3) (t (p 8) nB)) (t (p 5) (t (p 6) pB))))
    (t (p 2) (PExpr.add (t (p 3) (t (p 7) pB)) (t (p 4) (t (p 6) nB))))
  let detA := s3
    (t (p 0) (PExpr.sub (t (p 4) (p 8)) (t (p 5) (p 7))))
    (t (p 1) (PExpr.sub (t (p 5) (p 6)) (t (p 3) (p 8))))
    (t (p 2) (PExpr.sub (t (p 3) (p 7)) (t (p 4) (p 6))))
  exact poly_eq_of_norm env lhs (PExpr.mul detA pB) rfl

theorem det3_colsMat (u v w : Vec3) : det3 (colsMat u v w) = dot3 u (cross3 v w) := by
  unfold colsMat
  rw [det3_transpose]
  rfl

theorem isScaledSO3_triple_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s) (u v w : Vec3) :
    dot3 (matVec R u) (cross3 (matVec R v) (matVec R w)) = (s * s * s) * dot3 u (cross3 v w) := by
  rw [← det3_colsMat (matVec R u) (matVec R v) (matVec R w)]
  rw [← matMul_colsMat R u v w, det3_mul, hR.det_eq, det3_colsMat]

/-! Parametric Euler-Rodrigues Quaternion Family in SO(3) -/

def qNorm (a b c d : Int) : Int := a * a + b * b + c * c + d * d

def rotQ (a b c d : Int) : Mat3 :=
  ⟨⟨a * a + b * b - c * c - d * d, 2 * (b * c - a * d), 2 * (b * d + a * c)⟩,
   ⟨2 * (b * c + a * d), a * a - b * b + c * c - d * d, 2 * (c * d - a * b)⟩,
   ⟨2 * (b * d - a * c), 2 * (c * d + a * b), a * a - b * b - c * c + d * d⟩⟩

private def qP (i : Nat) : PExpr := PExpr.var i
private def qSq (i : Nat) : PExpr := PExpr.mul (qP i) (qP i)
private def qNormE : PExpr := PExpr.add (PExpr.add (PExpr.add (qSq 0) (qSq 1)) (qSq 2)) (qSq 3)
private def qR00 : PExpr := PExpr.sub (PExpr.sub (PExpr.add (qSq 0) (qSq 1)) (qSq 2)) (qSq 3)
private def qR01 : PExpr := PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.mul (qP 1) (qP 2)) (PExpr.mul (qP 0) (qP 3)))
private def qR02 : PExpr := PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (qP 1) (qP 3)) (PExpr.mul (qP 0) (qP 2)))
private def qR10 : PExpr := PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (qP 1) (qP 2)) (PExpr.mul (qP 0) (qP 3)))
private def qR11 : PExpr := PExpr.sub (PExpr.add (PExpr.sub (qSq 0) (qSq 1)) (qSq 2)) (qSq 3)
private def qR12 : PExpr := PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.mul (qP 2) (qP 3)) (PExpr.mul (qP 0) (qP 1)))
private def qR20 : PExpr := PExpr.mul (PExpr.lit 2) (PExpr.sub (PExpr.mul (qP 1) (qP 3)) (PExpr.mul (qP 0) (qP 2)))
private def qR21 : PExpr := PExpr.mul (PExpr.lit 2) (PExpr.add (PExpr.mul (qP 2) (qP 3)) (PExpr.mul (qP 0) (qP 1)))
private def qR22 : PExpr := PExpr.add (PExpr.sub (PExpr.sub (qSq 0) (qSq 1)) (qSq 2)) (qSq 3)

private def dotE (a0 a1 a2 b0 b1 b2 : PExpr) : PExpr :=
  PExpr.add (PExpr.add (PExpr.mul a0 b0) (PExpr.mul a1 b1)) (PExpr.mul a2 b2)

theorem rotQ_orth_l (a b c d : Int) :
    matMul (matTranspose (rotQ a b c d)) (rotQ a b c d) =
    matScale (qNorm a b c d * qNorm a b c d) matId := by
  let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0
  let s2 := PExpr.mul qNormE qNormE
  let s2_1 := PExpr.mul s2 (PExpr.lit 1)
  let s2_0 := PExpr.mul s2 (PExpr.lit 0)
  apply mat3_ext
  · apply vec3_ext
    · exact poly_eq_of_norm env (dotE qR00 qR10 qR20 qR00 qR10 qR20) s2_1 rfl
    · exact poly_eq_of_norm env (dotE qR00 qR10 qR20 qR01 qR11 qR21) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR00 qR10 qR20 qR02 qR12 qR22) s2_0 rfl
  · apply vec3_ext
    · exact poly_eq_of_norm env (dotE qR01 qR11 qR21 qR00 qR10 qR20) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR01 qR11 qR21 qR01 qR11 qR21) s2_1 rfl
    · exact poly_eq_of_norm env (dotE qR01 qR11 qR21 qR02 qR12 qR22) s2_0 rfl
  · apply vec3_ext
    · exact poly_eq_of_norm env (dotE qR02 qR12 qR22 qR00 qR10 qR20) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR02 qR12 qR22 qR01 qR11 qR21) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR02 qR12 qR22 qR02 qR12 qR22) s2_1 rfl

theorem rotQ_orth_r (a b c d : Int) :
    matMul (rotQ a b c d) (matTranspose (rotQ a b c d)) =
    matScale (qNorm a b c d * qNorm a b c d) matId := by
  let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0
  let s2 := PExpr.mul qNormE qNormE
  let s2_1 := PExpr.mul s2 (PExpr.lit 1)
  let s2_0 := PExpr.mul s2 (PExpr.lit 0)
  apply mat3_ext
  · apply vec3_ext
    · exact poly_eq_of_norm env (dotE qR00 qR01 qR02 qR00 qR01 qR02) s2_1 rfl
    · exact poly_eq_of_norm env (dotE qR00 qR01 qR02 qR10 qR11 qR12) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR00 qR01 qR02 qR20 qR21 qR22) s2_0 rfl
  · apply vec3_ext
    · exact poly_eq_of_norm env (dotE qR10 qR11 qR12 qR00 qR01 qR02) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR10 qR11 qR12 qR10 qR11 qR12) s2_1 rfl
    · exact poly_eq_of_norm env (dotE qR10 qR11 qR12 qR20 qR21 qR22) s2_0 rfl
  · apply vec3_ext
    · exact poly_eq_of_norm env (dotE qR20 qR21 qR22 qR00 qR01 qR02) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR20 qR21 qR22 qR10 qR11 qR12) s2_0 rfl
    · exact poly_eq_of_norm env (dotE qR20 qR21 qR22 qR20 qR21 qR22) s2_1 rfl

set_option maxHeartbeats 2400000 in
theorem rotQ_det (a b c d : Int) :
    det3 (rotQ a b c d) = qNorm a b c d * qNorm a b c d * qNorm a b c d := by
  let env : Nat → Int := fun | 0 => a | 1 => b | 2 => c | 3 => d | _ => 0
  let lhs : PExpr :=
    PExpr.add
      (PExpr.add
        (PExpr.mul qR00 (PExpr.sub (PExpr.mul qR11 qR22) (PExpr.mul qR12 qR21)))
        (PExpr.mul qR01 (PExpr.sub (PExpr.mul qR12 qR20) (PExpr.mul qR10 qR22))))
      (PExpr.mul qR02 (PExpr.sub (PExpr.mul qR10 qR21) (PExpr.mul qR11 qR20)))
  let rhs : PExpr := PExpr.mul (PExpr.mul qNormE qNormE) qNormE
  exact poly_eq_of_norm env lhs rhs rfl

theorem rotQ_isScaledSO3 (a b c d : Int) : IsScaledSO3 (rotQ a b c d) (qNorm a b c d) :=
  ⟨rotQ_orth_l a b c d, rotQ_orth_r a b c d, rotQ_det a b c d⟩

theorem rotQ_dot_invariance (a b c d : Int) (u v : Vec3) :
    dot3 (matVec (rotQ a b c d) u) (matVec (rotQ a b c d) v) =
    (qNorm a b c d * qNorm a b c d) * dot3 u v :=
  isScaledSO3_dot_invariance (rotQ_isScaledSO3 a b c d) u v

theorem rotQ_normSq_invariance (a b c d : Int) (u : Vec3) :
    normSq3 (matVec (rotQ a b c d) u) =
    (qNorm a b c d * qNorm a b c d) * normSq3 u :=
  isScaledSO3_normSq_invariance (rotQ_isScaledSO3 a b c d) u

/-! =========================================================================
    SECTION 3: 3-BODY CAELIS CAYLEY TRIANGLE INVARIANTS (EXACT 3D GRAM)
    ========================================================================= -/

def cayleyGram3 (u v w : Vec3) : Int :=
  let su := normSq3 u
  let sv := normSq3 v
  let sw := normSq3 w
  let g12 := dot3 u v
  let g23 := dot3 v w
  let g31 := dot3 w u
  su * sv * sw + 2 * (g12 * g23 * g31) - su * (g23 * g23) - sv * (g31 * g31) - sw * (g12 * g12)

def gramMat3 (u v w : Vec3) : Mat3 :=
  ⟨⟨normSq3 u, dot3 u v, dot3 w u⟩,
   ⟨dot3 u v, normSq3 v, dot3 v w⟩,
   ⟨dot3 w u, dot3 v w, normSq3 w⟩⟩

theorem gramMat3_eq_transpose_mul (u v w : Vec3) :
    gramMat3 u v w = matMul (matTranspose (colsMat u v w)) (colsMat u v w) := by
  apply mat3_ext
  · apply vec3_ext
    · rfl
    · rfl
    · exact dot3_comm w u
  · apply vec3_ext
    · exact dot3_comm u v
    · rfl
    · rfl
  · apply vec3_ext
    · rfl
    · exact dot3_comm v w
    · rfl

theorem det3_gramMat3_eq_cayleyGram3 (u v w : Vec3) :
    det3 (gramMat3 u v w) = cayleyGram3 u v w := by
  let env : Nat → Int := fun
    | 0 => normSq3 u | 1 => normSq3 v | 2 => normSq3 w
    | 3 => dot3 u v | 4 => dot3 v w | 5 => dot3 w u | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let lhs :=
    PExpr.add
      (PExpr.add
        (PExpr.mul (p 0) (PExpr.sub (PExpr.mul (p 1) (p 2)) (PExpr.mul (p 4) (p 4))))
        (PExpr.mul (p 3) (PExpr.sub (PExpr.mul (p 4) (p 5)) (PExpr.mul (p 3) (p 2)))))
      (PExpr.mul (p 5) (PExpr.sub (PExpr.mul (p 3) (p 4)) (PExpr.mul (p 1) (p 5))))
  let rhs :=
    PExpr.sub
      (PExpr.sub
        (PExpr.sub
          (PExpr.add (PExpr.mul (PExpr.mul (p 0) (p 1)) (p 2))
                     (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.mul (p 3) (p 4)) (p 5))))
          (PExpr.mul (p 0) (PExpr.mul (p 4) (p 4))))
        (PExpr.mul (p 1) (PExpr.mul (p 5) (p 5))))
      (PExpr.mul (p 2) (PExpr.mul (p 3) (p 3)))
  exact poly_eq_of_norm env lhs rhs rfl

theorem cayleyGram3_eq_triple_sq (u v w : Vec3) :
    cayleyGram3 u v w = dot3 u (cross3 v w) * dot3 u (cross3 v w) := by
  rw [← det3_gramMat3_eq_cayleyGram3, gramMat3_eq_transpose_mul, det3_mul, det3_transpose, det3_colsMat]

theorem cayleyGram3_nonneg (u v w : Vec3) : 0 ≤ cayleyGram3 u v w := by
  rw [cayleyGram3_eq_triple_sq]
  exact isq_nonneg_af _

theorem cayleyGram3_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s) (u v w : Vec3) :
    cayleyGram3 (matVec R u) (matVec R v) (matVec R w) =
    (s * s * s) * (s * s * s) * cayleyGram3 u v w := by
  rw [cayleyGram3_eq_triple_sq, cayleyGram3_eq_triple_sq, isScaledSO3_triple_invariance hR]
  have h4 : ∀ p q : Int, (p * q) * (p * q) = (p * p) * (q * q) := by
    intro p q
    rw [imul_assoc, ← imul_assoc q p q, imul_comm q p, imul_assoc p q q, ← imul_assoc]
  exact h4 (s * s * s) (dot3 u (cross3 v w))

theorem cayleyGram3_rotQ_invariance (a b c d : Int) (u v w : Vec3) :
    cayleyGram3 (matVec (rotQ a b c d) u) (matVec (rotQ a b c d) v) (matVec (rotQ a b c d) w) =
    (qNorm a b c d * qNorm a b c d * qNorm a b c d) *
    (qNorm a b c d * qNorm a b c d * qNorm a b c d) *
    cayleyGram3 u v w :=
  cayleyGram3_isScaledSO3_invariance (rotQ_isScaledSO3 a b c d) u v w

theorem cayleyGram3_coplanar_zero (α β : Int) (u v : Vec3) :
    cayleyGram3 u v (vAdd (vScale α u) (vScale β v)) = 0 := by
  rw [cayleyGram3_eq_triple_sq]
  have htr : det3 ⟨u, v, vAdd (vScale α u) (vScale β v)⟩ = 0 := by
    rw [det3_add_r2, det3_scale_r2, det3_scale_r2, det3_dup_r02, det3_dup_r12, imul_zero, imul_zero, iadd_zero]
  have htr' : dot3 u (cross3 v (vAdd (vScale α u) (vScale β v))) = 0 := htr
  rw [htr', imul_zero]

theorem cayleyGram3_triangle_loop_zero (u v : Vec3) :
    cayleyGram3 u v (vNeg (vAdd u v)) = 0 := by
  have heq : vNeg (vAdd u v) = vAdd (vScale (-1) u) (vScale (-1) v) := by
    apply vec3_ext <;> (
      show -( _ + _ ) = (-1) * _ + (-1) * _
      rw [ineg_add, ineg_mul, ineg_mul, ione_mul, ione_mul]
    )
  rw [heq]
  exact cayleyGram3_coplanar_zero (-1) (-1) u v

theorem cayleyGram3_scale_u (k : Int) (u v w : Vec3) :
    cayleyGram3 (vScale k u) v w = (k * k) * cayleyGram3 u v w := by
  rw [cayleyGram3_eq_triple_sq, cayleyGram3_eq_triple_sq, dot3_scale_left]
  rw [imul_assoc, ← imul_assoc (dot3 u (cross3 v w)) k (dot3 u (cross3 v w))]
  rw [imul_comm (dot3 u (cross3 v w)) k, imul_assoc k (dot3 u (cross3 v w)) (dot3 u (cross3 v w)), ← imul_assoc]

set_option maxHeartbeats 800000 in
theorem cayleyGram3_schur_identity (su sv sw g12 g23 g31 : Int) :
    su * (su * sv * sw + 2 * (g12 * g23 * g31) - su * (g23 * g23) - sv * (g31 * g31) - sw * (g12 * g12)) =
    (su * sv - g12 * g12) * (su * sw - g31 * g31) - (su * g23 - g12 * g31) * (su * g23 - g12 * g31) := by
  let env : Nat → Int := fun
    | 0 => su | 1 => sv | 2 => sw | 3 => g12 | 4 => g23 | 5 => g31 | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let gdet :=
    PExpr.sub
      (PExpr.sub
        (PExpr.sub
          (PExpr.add (PExpr.mul (PExpr.mul (p 0) (p 1)) (p 2))
                     (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.mul (p 3) (p 4)) (p 5))))
          (PExpr.mul (p 0) (PExpr.mul (p 4) (p 4))))
        (PExpr.mul (p 1) (PExpr.mul (p 5) (p 5))))
      (PExpr.mul (p 2) (PExpr.mul (p 3) (p 3)))
  let lhs := PExpr.mul (p 0) gdet
  let s1 := PExpr.sub (PExpr.mul (p 0) (p 1)) (PExpr.mul (p 3) (p 3))
  let s2 := PExpr.sub (PExpr.mul (p 0) (p 2)) (PExpr.mul (p 5) (p 5))
  let s3 := PExpr.sub (PExpr.mul (p 0) (p 4)) (PExpr.mul (p 3) (p 5))
  let rhs := PExpr.sub (PExpr.mul s1 s2) (PExpr.mul s3 s3)
  exact poly_eq_of_norm env lhs rhs rfl

theorem cayleyGram3_orth_basis_eq_one :
    cayleyGram3 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = 1 := rfl

/-! =========================================================================
    SECTION 4: SO(3)-EQUIVARIANT EDGE BLOCK, 1-HOP SPD SOS & GRAPH LIFTING
    ========================================================================= -/

def edgeBlock (α β : Int) (e w : Vec3) : Vec3 :=
  vAdd (vScale (α * dot3 e w) e)
       (vScale β (vSub (vScale (normSq3 e) w) (vScale (dot3 e w) e)))

theorem edgeBlock_zero (α β : Int) (e : Vec3) : edgeBlock α β e vZero = vZero := by
  unfold edgeBlock
  rw [dot3_zero_right, imul_zero]
  apply vec3_ext <;> (
    show 0 * _ + β * (normSq3 e * 0 - 0 * _) = 0
    rw [izero_mul, imul_zero, isub_eq, ineg_zero, iadd_zero, imul_zero, iadd_zero]
  )

theorem edgeBlock_add (α β : Int) (e u v : Vec3) :
    edgeBlock α β e (vAdd u v) = vAdd (edgeBlock α β e u) (edgeBlock α β e v) := by
  unfold edgeBlock
  rw [dot3_add_right]
  let de1 := dot3 e u
  let de2 := dot3 e v
  let ne := normSq3 e
  have hcomp : ∀ ex ux vx : Int,
      α * (de1 + de2) * ex + β * (ne * (ux + vx) - (de1 + de2) * ex) =
      (α * de1 * ex + β * (ne * ux - de1 * ex)) + (α * de2 * ex + β * (ne * vx - de2 * ex)) := by
    intro ex ux vx
    let env : Nat → Int := fun
      | 0 => α | 1 => β | 2 => de1 | 3 => de2 | 4 => ne | 5 => ex | 6 => ux | 7 => vx | _ => 0
    let p (i : Nat) : PExpr := PExpr.var i
    let lhs := PExpr.add (PExpr.mul (PExpr.mul (p 0) (PExpr.add (p 2) (p 3))) (p 5))
                         (PExpr.mul (p 1) (PExpr.sub (PExpr.mul (p 4) (PExpr.add (p 6) (p 7)))
                                                     (PExpr.mul (PExpr.add (p 2) (p 3)) (p 5))))
    let t1 := PExpr.add (PExpr.mul (PExpr.mul (p 0) (p 2)) (p 5))
                        (PExpr.mul (p 1) (PExpr.sub (PExpr.mul (p 4) (p 6)) (PExpr.mul (p 2) (p 5))))
    let t2 := PExpr.add (PExpr.mul (PExpr.mul (p 0) (p 3)) (p 5))
                        (PExpr.mul (p 1) (PExpr.sub (PExpr.mul (p 4) (p 7)) (PExpr.mul (p 3) (p 5))))
    exact poly_eq_of_norm env lhs (PExpr.add t1 t2) rfl
  apply vec3_ext
  · exact hcomp e.x u.x v.x
  · exact hcomp e.y u.y v.y
  · exact hcomp e.z u.z v.z

theorem dot3_edgeBlock_expand (α β : Int) (e u v : Vec3) :
    dot3 u (edgeBlock α β e v) =
    α * (dot3 e u * dot3 e v) + β * (normSq3 e * dot3 u v - dot3 e u * dot3 e v) := by
  unfold edgeBlock
  rw [dot3_add_right, dot3_scale_right, dot3_scale_right]
  have hsub : dot3 u (vSub (vScale (normSq3 e) v) (vScale (dot3 e v) e)) =
              normSq3 e * dot3 u v - dot3 e u * dot3 e v := by
    let env : Nat → Int := fun
      | 0 => u.x | 1 => u.y | 2 => u.z
      | 3 => v.x | 4 => v.y | 5 => v.z
      | 6 => e.x | 7 => e.y | 8 => e.z
      | 9 => normSq3 e | 10 => dot3 e v | _ => 0
    let p (i : Nat) : PExpr := PExpr.var i
    let lhs := PExpr.add
      (PExpr.add (PExpr.mul (p 0) (PExpr.sub (PExpr.mul (p 9) (p 3)) (PExpr.mul (p 10) (p 6))))
                 (PExpr.mul (p 1) (PExpr.sub (PExpr.mul (p 9) (p 4)) (PExpr.mul (p 10) (p 7)))))
      (PExpr.mul (p 2) (PExpr.sub (PExpr.mul (p 9) (p 5)) (PExpr.mul (p 10) (p 8))))
    let duv := PExpr.add (PExpr.add (PExpr.mul (p 0) (p 3)) (PExpr.mul (p 1) (p 4))) (PExpr.mul (p 2) (p 5))
    let deu := PExpr.add (PExpr.add (PExpr.mul (p 6) (p 0)) (PExpr.mul (p 7) (p 1))) (PExpr.mul (p 8) (p 2))
    let rhs := PExpr.sub (PExpr.mul (p 9) duv) (PExpr.mul deu (p 10))
    exact poly_eq_of_norm env lhs rhs rfl
  rw [hsub, dot3_comm u e, imul_assoc, imul_comm (dot3 e v) (dot3 e u)]

theorem edgeBlock_symm (α β : Int) (e u v : Vec3) :
    dot3 u (edgeBlock α β e v) = dot3 v (edgeBlock α β e u) := by
  rw [dot3_edgeBlock_expand, dot3_edgeBlock_expand, dot3_comm u v, imul_comm (dot3 e u) (dot3 e v)]

theorem edgeBlock_quad_psd {α β : Int} (hα : 0 ≤ α) (hβ : 0 ≤ β) (e w : Vec3) :
    0 ≤ dot3 w (edgeBlock α β e w) := by
  rw [dot3_edgeBlock_expand]
  have h1 : 0 ≤ α * (dot3 e w * dot3 e w) := imul_nonneg_af hα (isq_nonneg_af _)
  have h2 : 0 ≤ β * (normSq3 e * normSq3 w - dot3 e w * dot3 e w) :=
    imul_nonneg_af hβ (vec3_cauchy_schwarz e w)
  exact ile_add_nonneg h1 h2

theorem edgeBlock_isScaledSO3_equivariant {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (α β : Int) (e w : Vec3) :
    edgeBlock α β (matVec R e) (matVec R w) = vScale (s * s) (matVec R (edgeBlock α β e w)) := by
  unfold edgeBlock
  rw [isScaledSO3_dot_invariance hR e w, isScaledSO3_normSq_invariance hR e]
  rw [matVec_add, matVec_scale, matVec_scale]
  have hsubR : matVec R (vSub (vScale (normSq3 e) w) (vScale (dot3 e w) e)) =
               vSub (vScale (normSq3 e) (matVec R w)) (vScale (dot3 e w) (matVec R e)) := by
    have h1 : vSub (vScale (normSq3 e) w) (vScale (dot3 e w) e) =
              vAdd (vScale (normSq3 e) w) (vScale (-(dot3 e w)) e) := by
      apply vec3_ext <;> (
        show normSq3 e * _ - dot3 e w * _ = normSq3 e * _ + (-(dot3 e w)) * _
        rw [isub_eq, ineg_mul]
      )
    rw [h1, matVec_add, matVec_scale, matVec_scale]
    apply vec3_ext <;> (
      show normSq3 e * _ + (-(dot3 e w)) * _ = normSq3 e * _ - dot3 e w * _
      rw [ineg_mul, ← isub_eq]
    )
  rw [hsubR]
  let Re := matVec R e
  let Rw := matVec R w
  let s2 := s * s
  let dew := dot3 e w
  let ne := normSq3 e
  have hcomp : ∀ rex rwx : Int,
      α * (s2 * dew) * rex + β * (s2 * ne * rwx - s2 * dew * rex) =
      s2 * (α * dew * rex + β * (ne * rwx - dew * rex)) := by
    intro rex rwx
    let env : Nat → Int := fun
      | 0 => α | 1 => β | 2 => s2 | 3 => dew | 4 => ne | 5 => rex | 6 => rwx | _ => 0
    let p (i : Nat) : PExpr := PExpr.var i
    let lhs := PExpr.add
      (PExpr.mul (PExpr.mul (p 0) (PExpr.mul (p 2) (p 3))) (p 5))
      (PExpr.mul (p 1) (PExpr.sub (PExpr.mul (PExpr.mul (p 2) (p 4)) (p 6))
                                  (PExpr.mul (PExpr.mul (p 2) (p 3)) (p 5))))
    let rhs := PExpr.mul (p 2)
      (PExpr.add (PExpr.mul (PExpr.mul (p 0) (p 3)) (p 5))
                 (PExpr.mul (p 1) (PExpr.sub (PExpr.mul (p 4) (p 6)) (PExpr.mul (p 3) (p 5)))))
    exact poly_eq_of_norm env lhs rhs rfl
  apply vec3_ext
  · exact hcomp Re.x Rw.x
  · exact hcomp Re.y Rw.y
  · exact hcomp Re.z Rw.z

theorem edgeBlock_quad_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (α β : Int) (e w : Vec3) :
    dot3 (matVec R w) (edgeBlock α β (matVec R e) (matVec R w)) =
    (s * s) * (s * s) * dot3 w (edgeBlock α β e w) := by
  rw [edgeBlock_isScaledSO3_equivariant hR, dot3_scale_right, isScaledSO3_dot_invariance hR, ← imul_assoc]

/-! Coupled 1-Hop Edge Operator (D + ω A) Exact SOS & Strict SPD -/

def edgeQuad1Hop (W ω α β : Int) (e w1 w2 : Vec3) : Int :=
  W * (dot3 w1 (edgeBlock α β e w1) + dot3 w2 (edgeBlock α β e w2)) +
  2 * ω * dot3 w1 (edgeBlock α β e w2)

theorem edgeQuad1Hop_sos_decomp (W ω α β : Int) (e w1 w2 : Vec3) :
    edgeQuad1Hop W ω α β e w1 w2 =
    (W - ω) * (dot3 w1 (edgeBlock α β e w1) + dot3 w2 (edgeBlock α β e w2)) +
    ω * dot3 (vAdd w1 w2) (edgeBlock α β e (vAdd w1 w2)) := by
  unfold edgeQuad1Hop
  rw [edgeBlock_add, dot3_add_right, dot3_add_left, dot3_add_left, edgeBlock_symm α β e w2 w1]
  let q11 := dot3 w1 (edgeBlock α β e w1)
  let q22 := dot3 w2 (edgeBlock α β e w2)
  let q12 := dot3 w1 (edgeBlock α β e w2)
  let env : Nat → Int := fun
    | 0 => W | 1 => ω | 2 => q11 | 3 => q22 | 4 => q12 | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let lhs := PExpr.add (PExpr.mul (p 0) (PExpr.add (p 2) (p 3)))
                       (PExpr.mul (PExpr.mul (PExpr.lit 2) (p 1)) (p 4))
  let rhs := PExpr.add
    (PExpr.mul (PExpr.sub (p 0) (p 1)) (PExpr.add (p 2) (p 3)))
    (PExpr.mul (p 1) (PExpr.add (PExpr.add (p 2) (p 4)) (PExpr.add (p 4) (p 3))))
  exact poly_eq_of_norm env lhs rhs rfl

theorem edgeQuad1Hop_nonneg {W ω α β : Int}
    (hω0 : 0 ≤ ω) (hωW : ω ≤ W) (hα : 0 ≤ α) (hβ : 0 ≤ β) (e w1 w2 : Vec3) :
    0 ≤ edgeQuad1Hop W ω α β e w1 w2 := by
  rw [edgeQuad1Hop_sos_decomp]
  have h1 : 0 ≤ (W - ω) * (dot3 w1 (edgeBlock α β e w1) + dot3 w2 (edgeBlock α β e w2)) :=
    imul_nonneg_af (isub_nonneg_of_le hωW)
      (ile_add_nonneg (edgeBlock_quad_psd hα hβ e w1) (edgeBlock_quad_psd hα hβ e w2))
  have h2 : 0 ≤ ω * dot3 (vAdd w1 w2) (edgeBlock α β e (vAdd w1 w2)) :=
    imul_nonneg_af hω0 (edgeBlock_quad_psd hα hβ e (vAdd w1 w2))
  exact ile_add_nonneg h1 h2

theorem edgeQuad1Hop_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (W ω α β : Int) (e w1 w2 : Vec3) :
    edgeQuad1Hop W ω α β (matVec R e) (matVec R w1) (matVec R w2) =
    (s * s) * (s * s) * edgeQuad1Hop W ω α β e w1 w2 := by
  unfold edgeQuad1Hop
  rw [edgeBlock_quad_isScaledSO3_invariance hR α β e w1]
  rw [edgeBlock_quad_isScaledSO3_invariance hR α β e w2]
  rw [edgeBlock_isScaledSO3_equivariant hR α β e w2, dot3_scale_right, isScaledSO3_dot_invariance hR]
  let s4 := (s * s) * (s * s)
  let q11 := dot3 w1 (edgeBlock α β e w1)
  let q22 := dot3 w2 (edgeBlock α β e w2)
  let q12 := dot3 w1 (edgeBlock α β e w2)
  let env : Nat → Int := fun
    | 0 => W | 1 => ω | 2 => s * s | 3 => q11 | 4 => q22 | 5 => q12 | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let s2e := p 2
  let s4e := PExpr.mul s2e s2e
  let lhs := PExpr.add
    (PExpr.mul (p 0) (PExpr.add (PExpr.mul s4e (p 3)) (PExpr.mul s4e (p 4))))
    (PExpr.mul (PExpr.mul (PExpr.lit 2) (p 1)) (PExpr.mul s2e (PExpr.mul s2e (p 5))))
  let rhs := PExpr.mul s4e
    (PExpr.add (PExpr.mul (p 0) (PExpr.add (p 3) (p 4)))
               (PExpr.mul (PExpr.mul (PExpr.lit 2) (p 1)) (p 5)))
  exact poly_eq_of_norm env lhs rhs rfl

def pairQuad1Hop (m1 m2 W ω α β : Int) (e w1 w2 : Vec3) : Int :=
  W * (m1 * normSq3 w1 + m2 * normSq3 w2) + edgeQuad1Hop W ω α β e w1 w2

theorem pairQuad1Hop_strict_pos {m1 m2 W ω α β : Int}
    (hW : 0 < W) (hω0 : 0 ≤ ω) (hωW : ω ≤ W)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (e w1 w2 : Vec3) (hnz : w1 ≠ vZero ∨ w2 ≠ vZero) :
    0 < pairQuad1Hop m1 m2 W ω α β e w1 w2 := by
  unfold pairQuad1Hop
  have hedge : 0 ≤ edgeQuad1Hop W ω α β e w1 w2 := edgeQuad1Hop_nonneg hω0 hωW hα hβ e w1 w2
  have hmass : 0 < W * (m1 * normSq3 w1 + m2 * normSq3 w2) := by
    apply imul_pos_af hW
    cases hnz with
    | inl h1 =>
      exact ilt_add_pos_nonneg (imul_pos_af hm1 (normSq3_pos_of_ne_zero h1))
                               (imul_nonneg_af (by rcases (ilt_iff_exists_succ 0 m2).1 hm2 with ⟨k, hk⟩; rw [hk, izero_add]; exact ile_nonneg_ofNat (k + 1)) (normSq3_nonneg w2))
    | inr h2 =>
      exact ilt_add_nonneg_pos (imul_nonneg_af (by rcases (ilt_iff_exists_succ 0 m1).1 hm1 with ⟨k, hk⟩; rw [hk, izero_add]; exact ile_nonneg_ofNat (k + 1)) (normSq3_nonneg w1))
                               (imul_pos_af hm2 (normSq3_pos_of_ne_zero h2))
  exact ilt_add_pos_nonneg hmass hedge

theorem pairQuad1Hop_pinned_strict_pos {m1 W ω α β : Int}
    (hW : 0 < W) (hω0 : 0 ≤ ω) (hωW : ω ≤ W)
    (hm1 : 0 < m1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (e w1 : Vec3) (hnz : w1 ≠ vZero) :
    0 < pairQuad1Hop m1 1 W ω α β e w1 vZero :=
  pairQuad1Hop_strict_pos hW hω0 hωW hm1 (by show Int.NonNeg (1 - (0 + 1)); exact Int.NonNeg.mk 0) hα hβ e w1 vZero (Or.inl hnz)

/-! Homogeneous Mass-Co-Scaled 1-Hop Form (Exact Uniform s^4 SO(3) Invariance)
    & Universal Finite-Edge Mesh Graph Induction -/

structure EdgeSpec where
  i : Nat
  j : Nat
  ω : Int
  α : Int
  β : Int
  e : Vec3

def graphEdgeQuad1Hop (W : Int) : List EdgeSpec → (Nat → Vec3) → Int
  | [], _ => 0
  | ed :: rest, w => edgeQuad1Hop W ed.ω ed.α ed.β ed.e (w ed.i) (w ed.j) + graphEdgeQuad1Hop W rest w

def rotateEdges (R : Mat3) : List EdgeSpec → List EdgeSpec
  | [] => []
  | ed :: rest => ⟨ed.i, ed.j, ed.ω, ed.α, ed.β, matVec R ed.e⟩ :: rotateEdges R rest

def EdgesValid (W : Int) : List EdgeSpec → Prop
  | [] => True
  | ed :: rest => (0 ≤ ed.ω ∧ ed.ω ≤ W ∧ 0 ≤ ed.α ∧ 0 ≤ ed.β) ∧ EdgesValid W rest

theorem graphEdgeQuad1Hop_nonneg {W : Int} (edges : List EdgeSpec) (hv : EdgesValid W edges) (w : Nat → Vec3) :
    0 ≤ graphEdgeQuad1Hop W edges w := by
  induction edges with
  | nil => exact ile_nonneg_ofNat 0
  | cons ed rest ih =>
    rcases hv with ⟨⟨hω0, hωW, hα, hβ⟩, hrest⟩
    exact ile_add_nonneg (edgeQuad1Hop_nonneg hω0 hωW hα hβ ed.e (w ed.i) (w ed.j)) (ih hrest)

theorem graphEdgeQuad1Hop_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (W : Int) (edges : List EdgeSpec) (w : Nat → Vec3) :
    graphEdgeQuad1Hop W (rotateEdges R edges) (fun k => matVec R (w k)) =
    (s * s) * (s * s) * graphEdgeQuad1Hop W edges w := by
  induction edges with
  | nil =>
    show 0 = (s * s) * (s * s) * 0
    exact (imul_zero _).symm
  | cons ed rest ih =>
    show edgeQuad1Hop W ed.ω ed.α ed.β (matVec R ed.e) (matVec R (w ed.i)) (matVec R (w ed.j)) +
         graphEdgeQuad1Hop W (rotateEdges R rest) (fun k => matVec R (w k)) =
         (s * s) * (s * s) * (edgeQuad1Hop W ed.ω ed.α ed.β ed.e (w ed.i) (w ed.j) + graphEdgeQuad1Hop W rest w)
    rw [edgeQuad1Hop_isScaledSO3_invariance hR, ih, imul_add]

def graphMassQuad (W : Int) (eRef : Vec3) : Nat → (Nat → Int) → (Nat → Vec3) → Int
  | 0, _, _ => 0
  | n + 1, m, w => graphMassQuad W eRef n m w + W * (m n * normSq3 eRef * normSq3 (w n))

def graphTotalQuad1Hop (W : Int) (eRef : Vec3) (n : Nat) (m : Nat → Int) (edges : List EdgeSpec) (w : Nat → Vec3) : Int :=
  graphMassQuad W eRef n m w + graphEdgeQuad1Hop W edges w

theorem graphMassQuad_nonneg {W : Int} (hW : 0 ≤ W) (eRef : Vec3) (n : Nat)
    (m : Nat → Int) (hm : ∀ k, k < n → 0 ≤ m k) (w : Nat → Vec3) :
    0 ≤ graphMassQuad W eRef n m w := by
  induction n with
  | zero => exact ile_nonneg_ofNat 0
  | succ n ih =>
    apply ile_add_nonneg
    · exact ih (fun k hk => hm k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    · exact imul_nonneg_af hW
        (imul_nonneg_af (imul_nonneg_af (hm n (Nat.lt_succ_self n)) (normSq3_nonneg eRef)) (normSq3_nonneg (w n)))

theorem graphMassQuad_strict_pos {W : Int} (hW : 0 < W) {eRef : Vec3} (heRef : eRef ≠ vZero)
    (n : Nat) (m : Nat → Int) (hm : ∀ k, k < n → 0 < m k)
    (w : Nat → Vec3) {v : Nat} (hv : v < n) (hwv : w v ≠ vZero) :
    0 < graphMassQuad W eRef n m w := by
  have hm_nn : ∀ k, k < n → 0 ≤ m k := by
    intro k hk
    rcases (ilt_iff_exists_succ 0 (m k)).1 (hm k hk) with ⟨t, ht⟩
    rw [ht, izero_add]; exact ile_nonneg_ofNat (t + 1)
  have hW_nn : 0 ≤ W := by
    rcases (ilt_iff_exists_succ 0 W).1 hW with ⟨t, ht⟩
    rw [ht, izero_add]; exact ile_nonneg_ofNat (t + 1)
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero v hv)
  | succ n ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hv) with
    | inl hvn =>
      rw [hvn] at hwv
      have hterm : 0 < W * (m n * normSq3 eRef * normSq3 (w n)) :=
        imul_pos_af hW (imul_pos_af (imul_pos_af (hm n (Nat.lt_succ_self n)) (normSq3_pos_of_ne_zero heRef)) (normSq3_pos_of_ne_zero hwv))
      exact ilt_add_nonneg_pos (graphMassQuad_nonneg hW_nn eRef n m (fun k hk => hm_nn k (Nat.lt_trans hk (Nat.lt_succ_self n))) w) hterm
    | inr hlt =>
      have hprev : 0 < graphMassQuad W eRef n m w :=
        ih (fun k hk => hm k (Nat.lt_trans hk (Nat.lt_succ_self n))) hlt (fun k hk => hm_nn k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      have hterm_nn : 0 ≤ W * (m n * normSq3 eRef * normSq3 (w n)) :=
        imul_nonneg_af hW_nn (imul_nonneg_af (imul_nonneg_af (hm_nn n (Nat.lt_succ_self n)) (normSq3_nonneg eRef)) (normSq3_nonneg (w n)))
      exact ilt_add_pos_nonneg hprev hterm_nn

theorem graphTotalQuad1Hop_strict_pos {W : Int} (hW : 0 < W) {eRef : Vec3} (heRef : eRef ≠ vZero)
    (n : Nat) (m : Nat → Int) (hm : ∀ k, k < n → 0 < m k)
    (edges : List EdgeSpec) (hed : EdgesValid W edges)
    (w : Nat → Vec3) {v : Nat} (hv : v < n) (hwv : w v ≠ vZero) :
    0 < graphTotalQuad1Hop W eRef n m edges w :=
  ilt_add_pos_nonneg (graphMassQuad_strict_pos hW heRef n m hm w hv hwv)
                     (graphEdgeQuad1Hop_nonneg edges hed w)

theorem graphMassQuad_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (W : Int) (eRef : Vec3) (n : Nat) (m : Nat → Int) (w : Nat → Vec3) :
    graphMassQuad W (matVec R eRef) n m (fun k => matVec R (w k)) =
    (s * s) * (s * s) * graphMassQuad W eRef n m w := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    show graphMassQuad W (matVec R eRef) n m (fun k => matVec R (w k)) +
         W * (m n * normSq3 (matVec R eRef) * normSq3 (matVec R (w n))) =
         (s * s) * (s * s) * (graphMassQuad W eRef n m w + W * (m n * normSq3 eRef * normSq3 (w n)))
    rw [ih, isScaledSO3_normSq_invariance hR eRef, isScaledSO3_normSq_invariance hR (w n), imul_add]
    have ht : W * (m n * (s * s * normSq3 eRef) * (s * s * normSq3 (w n))) =
              (s * s) * (s * s) * (W * (m n * normSq3 eRef * normSq3 (w n))) := by
      let env : Nat → Int := fun
        | 0 => W | 1 => m n | 2 => s * s | 3 => normSq3 eRef | 4 => normSq3 (w n) | _ => 0
      let p (i : Nat) : PExpr := PExpr.var i
      let lhs := PExpr.mul (p 0) (PExpr.mul (PExpr.mul (p 1) (PExpr.mul (p 2) (p 3))) (PExpr.mul (p 2) (p 4)))
      let rhs := PExpr.mul (PExpr.mul (p 2) (p 2)) (PExpr.mul (p 0) (PExpr.mul (PExpr.mul (p 1) (p 3)) (p 4)))
      exact poly_eq_of_norm env lhs rhs rfl
    rw [ht]

theorem graphTotalQuad1Hop_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (W : Int) (eRef : Vec3) (n : Nat) (m : Nat → Int) (edges : List EdgeSpec) (w : Nat → Vec3) :
    graphTotalQuad1Hop W (matVec R eRef) n m (rotateEdges R edges) (fun k => matVec R (w k)) =
    (s * s) * (s * s) * graphTotalQuad1Hop W eRef n m edges w := by
  unfold graphTotalQuad1Hop
  rw [graphMassQuad_isScaledSO3_invariance hR, graphEdgeQuad1Hop_isScaledSO3_invariance hR, imul_add]

theorem congruence_spd_transfer {W : Int} (hW : 0 < W) {eRef : Vec3} (heRef : eRef ≠ vZero)
    (n : Nat) (m : Nat → Int) (hm : ∀ k, k < n → 0 < m k)
    (edges : List EdgeSpec) (hed : EdgesValid W edges)
    (Dinv : (Nat → Vec3) → (Nat → Vec3))
    (u : Nat → Vec3) {v : Nat} (hv : v < n) (hinj : Dinv u v ≠ vZero) :
    0 < graphTotalQuad1Hop W eRef n m edges (Dinv u) :=
  graphTotalQuad1Hop_strict_pos hW heRef n m hm edges hed (Dinv u) hv hinj

/-! =========================================================================
    SECTION 5: SHARED-r_k SECANT HOMOGENEITY, RAYLEIGH INVARIANCE & CATCHES
    ========================================================================= -/

/-- Cleared-denominator shared-r_k secant step equality:
    For any nonzero global scaling α and shared r_k,
      (dx * (α * g1 / (α * rk))) / ((α * g1 / (α * rk)) - (α * g0 / (α * rk)))
    has exact cleared-denominator cross-multiplication equality with
      (dx * g1) / (g1 - g0),
    canceling BOTH α and r_k identically. -/
theorem secant_shared_rk_scale_invariant (α rk g1 g0 dx : Int) :
    (dx * (α * g1)) * (α * rk * (g1 - g0)) =
    (dx * g1) * (α * rk * (α * g1 - α * g0)) := by
  let env : Nat → Int := fun
    | 0 => α | 1 => rk | 2 => g1 | 3 => g0 | 4 => dx | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let lhs := PExpr.mul (PExpr.mul (p 4) (PExpr.mul (p 0) (p 2)))
                       (PExpr.mul (PExpr.mul (p 0) (p 1)) (PExpr.sub (p 2) (p 3)))
  let rhs := PExpr.mul (PExpr.mul (p 4) (p 2))
                       (PExpr.mul (PExpr.mul (p 0) (p 1)) (PExpr.sub (PExpr.mul (p 0) (p 2)) (PExpr.mul (p 0) (p 3))))
  exact poly_eq_of_norm env lhs rhs rfl

/-- Exact 0-homogeneity of Rayleigh-calibrated preconditioner step
    sigma * M(g1) = (⟨s, y⟩ / ⟨y, M y⟩) * M(g1) under global scaling (g1, y) ↦ (α g1, α y):
    cross-multiplied numerator and denominator cancel α^2 identically. -/
theorem secant_rayleigh_scale_invariant (α sy yMy mg : Int) :
    ((α * sy) * (α * mg)) * yMy = (sy * mg) * ((α * α) * yMy) := by
  let env : Nat → Int := fun
    | 0 => α | 1 => sy | 2 => yMy | 3 => mg | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let lhs := PExpr.mul (PExpr.mul (PExpr.mul (p 0) (p 1)) (PExpr.mul (p 0) (p 3))) (p 2)
  let rhs := PExpr.mul (PExpr.mul (p 1) (p 3)) (PExpr.mul (PExpr.mul (p 0) (p 0)) (p 2))
  exact poly_eq_of_norm env lhs rhs rfl

/-- Exact SO(3) invariance of Rayleigh secant scale factor under IsScaledSO3 R s:
    numerator ⟨R s_v, R y⟩ scales by s^2, denominator y_R^T M(RX) y_R scales by s^4,
    and action M(RX)(R g) scales by s^2 * R(M(X) g) => net factor s^4 cancels identically! -/
theorem secant_rayleigh_isScaledSO3_invariance {R : Mat3} {s : Int} (hR : IsScaledSO3 R s)
    (W : Int) (eRef : Vec3) (n : Nat) (m : Nat → Int) (edges : List EdgeSpec)
    (sVec yVec : Vec3) (yField : Nat → Vec3) :
    (dot3 (matVec R sVec) (matVec R yVec) * (s * s)) *
    graphTotalQuad1Hop W eRef n m edges yField =
    dot3 sVec yVec *
    graphTotalQuad1Hop W (matVec R eRef) n m (rotateEdges R edges) (fun k => matVec R (yField k)) := by
  rw [isScaledSO3_dot_invariance hR sVec yVec, graphTotalQuad1Hop_isScaledSO3_invariance hR]
  let env : Nat → Int := fun
    | 0 => s * s | 1 => dot3 sVec yVec | 2 => graphTotalQuad1Hop W eRef n m edges yField | _ => 0
  let p (i : Nat) : PExpr := PExpr.var i
  let lhs := PExpr.mul (PExpr.mul (PExpr.mul (p 0) (p 1)) (p 0)) (p 2)
  let rhs := PExpr.mul (p 1) (PExpr.mul (PExpr.mul (p 0) (p 0)) (p 2))
  exact poly_eq_of_norm env lhs rhs rfl

/-- Cross-component free_rms decoupling: per-component RMS sum over component A
    is strictly invariant under arbitrary spikes injected onto component B. -/
def compNormSqSum : List Nat → (Nat → Vec3) → Int
  | [], _ => 0
  | i :: rest, g => normSq3 (g i) + compNormSqSum rest g

def DisjointFrom (comp : List Nat) (spikeMask : Nat → Bool) : Prop :=
  match comp with
  | [] => True
  | i :: rest => spikeMask i = false ∧ DisjointFrom rest spikeMask

theorem component_rms_spike_decoupled (comp : List Nat) (spikeMask : Nat → Bool)
    (hdisj : DisjointFrom comp spikeMask) (g : Nat → Vec3) (spike : Int) :
    compNormSqSum comp (fun i => match spikeMask i with | true => vScale spike (g i) | false => g i) =
    compNormSqSum comp g := by
  induction comp with
  | nil => rfl
  | cons i rest ih =>
    rcases hdisj with ⟨hfalse, hrest⟩
    show normSq3 (match spikeMask i with | true => vScale spike (g i) | false => g i) +
         compNormSqSum rest (fun j => match spikeMask j with | true => vScale spike (g j) | false => g j) =
         normSq3 (g i) + compNormSqSum rest g
    rw [hfalse, ih hrest]

/-- Exact Portal 533 NEDO-C4 global free_rms spike witness:
    99 unit vertices + 1 vertex spiked by 10^4 inflates global mean-square RMS
    to 100000099 / 100 > 1000^2 (exact 1000.0x suppression of decoupled components). -/
theorem global_free_rms_spike_witness :
    (99 * (1 : Int) + 1 * (10000 * 10000)) = 100000099 ∧
    (100 : Int) * (1000 * 1000) < 100000099 := by
  constructor
  · rfl
  · show Int.NonNeg (100000099 - (100 * (1000 * 1000) + 1))
    exact Int.NonNeg.mk 98

/-- Exact constructive Pythagorean (3, 4, 5) rotation witness in SO(3) (s = 5):
    R_345 = rotQ(2, 0, 0, 1) has norm s = 5, satisfies IsScaledSO3 R_345 5,
    maps (5, 0, 0) ↦ (15, 20, 0) (3-4-5 diagonal), and separates coordinate-wise
    l_inf box clipping from exact radial norm-preserving scaling (0 defect). -/
def rot345 : Mat3 := rotQ 2 0 0 1

theorem rot345_isScaledSO3 : IsScaledSO3 rot345 5 :=
  rotQ_isScaledSO3 2 0 0 1

theorem rot345_action_and_radial_invariance :
    matVec rot345 ⟨5, 0, 0⟩ = ⟨15, 20, 0⟩ ∧
    normSq3 (matVec rot345 ⟨5, 0, 0⟩) = 25 * normSq3 ⟨5, 0, 0⟩ := by
  constructor
  · rfl
  · exact rotQ_normSq_invariance 2 0 0 1 ⟨5, 0, 0⟩

/-- Coordinate-wise box clamping at threshold T=15 breaks equivariance on rot345:
    clamp_box(R(5,0,0), 15) = (15, 15, 0) ≠ (15, 20, 0) = R(clamp_box((5,0,0), 3)),
    whereas radial scaling commutes with rot345 identically (0 defect). -/
def intGt15 : Int → Bool
  | Int.ofNat k => Nat.blt 15 k
  | Int.negSucc _ => false

def clampBox15 (v : Vec3) : Vec3 :=
  ⟨match intGt15 v.x with | true => 15 | false => v.x,
   match intGt15 v.y with | true => 15 | false => v.y,
   match intGt15 v.z with | true => 15 | false => v.z⟩

theorem cartesian_box_breaks_so3_vs_radial_exact :
    clampBox15 (matVec rot345 ⟨5, 0, 0⟩) ≠ matVec rot345 ⟨5, 0, 0⟩ ∧
    vScale 3 (matVec rot345 ⟨5, 0, 0⟩) = matVec rot345 (vScale 3 ⟨5, 0, 0⟩) := by
  constructor
  · intro h
    have hy : (clampBox15 (matVec rot345 ⟨5, 0, 0⟩)).y = (matVec rot345 ⟨5, 0, 0⟩).y :=
      congrArg Vec3.y h
    have h15 : (15 : Int) = 20 := hy
    have hnat : (15 : Nat) = 20 := Int.ofNat.inj h15
    have hbeq : Nat.beq 15 20 = true := by rw [hnat]; rfl
    exact Bool.noConfusion hbeq
  · exact (matVec_scale rot345 3 ⟨5, 0, 0⟩).symm

end NedoCaelisPrecond
