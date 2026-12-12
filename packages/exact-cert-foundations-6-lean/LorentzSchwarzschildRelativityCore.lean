-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Rational boosts, scattering kinematics and Schwarzschild orbits

Shared integer and polynomial certificates adapted from ArakawaCoriolisFluidCore
in exact-cert-foundations-5-lean.
-/

namespace ExactCert6

/-! ## Integer arithmetic by differences of naturals -/

def ZDiff (p n : Nat) : Int := Int.subNatNat p n

private theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [nat_add_mul_af a 1 b, Nat.one_mul, nat_add_mul_af (a * b) b c, ih]
    rw [nat_add_mul_af a 1 (b * c), Nat.one_mul]

theorem nat_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d)]
  rw [Nat.add_assoc c d b, Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← Nat.add_assoc, hk]

private theorem nat_blt_false_both_eq {a b : Nat} (h1 : Nat.blt a b = false) (h2 : Nat.blt b a = false) : a = b := by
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

private theorem nat_zero_sub_af (m : Nat) : 0 - m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show Nat.pred (0 - m) = 0
    rw [ih]
    rfl

private theorem nat_sub_add_left_af (n k : Nat) : n - (n + k) = 0 := by
  induction n with
  | zero => exact nat_zero_sub_af (0 + k)
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

private theorem nat_add_sub_left_af (n k : Nat) : (n + k) - n = k := by
  induction n with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ n ih =>
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact ih

private theorem zdiff_pos_shift (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  show Int.subNatNat (n + k) n = Int.ofNat k
  unfold Int.subNatNat
  rw [nat_sub_add_left_af n k, nat_add_sub_left_af n k]

private theorem zdiff_pos (k : Nat) : ZDiff k 0 = Int.ofNat k := by
  have h := zdiff_pos_shift k 0
  rw [Nat.zero_add] at h
  exact h

private theorem zdiff_neg_shift (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  show Int.subNatNat p (p + (k + 1)) = Int.negSucc k
  unfold Int.subNatNat
  rw [nat_add_sub_left_af p (k + 1)]

private theorem zdiff_self_zero (p : Nat) : ZDiff p p = 0 := by
  have h := zdiff_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

private theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  show Int.subNatNat (p + 1) (n + 1) = Int.subNatNat p n
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

private theorem zdiff_add_add (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, zdiff_succ_succ, ih]

private theorem zdiff_decomp (p n : Nat) :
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

private theorem zdiff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ZDiff a b = ZDiff c d := by
  have h1 : ZDiff a b = ZDiff (a + d) (b + d) := (zdiff_add_add a b d).symm
  have h2 : ZDiff c d = ZDiff (c + b) (d + b) := (zdiff_add_add c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

private theorem int_as_zdiff (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

private theorem zdiff_add (a b c d : Nat) : ZDiff a b + ZDiff c d = ZDiff (a + c) (b + d) := by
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

private theorem zdiff_neg (a b : Nat) : -(ZDiff a b) = ZDiff b a := by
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

private theorem zdiff_mul (a b c d : Nat) : ZDiff a b * ZDiff c d = ZDiff (a * c + b * d) (a * d + b * c) := by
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
      rw [Int.sub_eq_add_neg, iadd_comm y (-x), ← iadd_assoc, iadd_neg_right, izero_add] at h1
      exact h1
  · intro h
    rcases h with ⟨k, hk⟩
    have h1 : y - x = Int.ofNat k := by
      rw [hk, Int.sub_eq_add_neg, iadd_comm x (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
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
    rw [hk, Int.sub_eq_add_neg, iadd_comm a (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
  rw [h1]
  exact ile_nonneg_ofNat k

theorem imul_cancel_ne_zero_af {k a b : Int} (hk : k ≠ 0) (h : k * a = k * b) : a = b := by
  have hsub : k * (a - b) = 0 := by
    rw [Int.sub_eq_add_neg, imul_add, imul_neg, h, iadd_neg_right]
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
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at hfin
  exact hfin

/-! ## Reflection for polynomial identities over the integers -/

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

private theorem intIsZero_true_eq {c : Int} (h : intIsZero c = true) : c = 0 := by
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

private theorem monoCmp_eq_imp {m1 m2 : List Nat} (h : monoCmp m1 m2 = Ord3.eq) : m1 = m2 := by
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

private theorem evalMono_insert (env : Nat → Int) (x : Nat) (m : List Nat) :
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

private theorem evalMono_mul (env : Nat → Int) (m1 m2 : List Nat) :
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

private theorem evalPoly_insert (env : Nat → Int) (c : Int) (m : List Nat) (p : Poly) :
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

private theorem evalPoly_add (env : Nat → Int) (p q : Poly) :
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

private theorem evalPoly_neg (env : Nat → Int) (p : Poly) :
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

private theorem evalPoly_scaleTerm (env : Nat → Int) (c : Int) (m : List Nat) (p : Poly) :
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

private theorem evalPoly_mul (env : Nat → Int) (p q : Poly) :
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

private theorem evalExpr_eq_norm (env : Nat → Int) (e : PExpr) :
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
    rw [Int.sub_eq_add_neg, evalPoly_add, evalPoly_neg, iha, ihb]
  | neg a iha =>
    show -(evalExpr env a) = evalPoly env (polyNeg (normExpr a))
    rw [evalPoly_neg, iha]
  | mul a b iha ihb =>
    show evalExpr env a * evalExpr env b = evalPoly env (polyMul (normExpr a) (normExpr b))
    rw [evalPoly_mul, iha, ihb]

theorem poly_eq_of_norm (env : Nat → Int) (e1 e2 : PExpr) (h : normExpr e1 = normExpr e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [evalExpr_eq_norm env e1, evalExpr_eq_norm env e2, h]

theorem iadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

theorem imul_four_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, imul_add, imul_neg]

theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_mul, ineg_mul]

theorem iadd_left_cancel {k x y : Int} (h : k + x = k + y) : x = y := by
  have h1 : -k + (k + x) = -k + (k + y) := congrArg (fun t => -k + t) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_neg_left, izero_add, izero_add] at h1
  exact h1

theorem iadd_right_cancel {k x y : Int} (h : x + k = y + k) : x = y := by
  rw [iadd_comm x k, iadd_comm y k] at h
  exact iadd_left_cancel h

theorem isub_self (x : Int) : x - x = 0 := iadd_neg_right x

theorem isub_eq_zero_iff {x y : Int} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : (x - y) + y = 0 + y := congrArg (fun t => t + y) h
    rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact isub_self y

theorem itwo_mul (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, iadd_mul, ione_mul]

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

theorem ile_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  have t := iadd_le_iadd_af h (ile_refl_af a)
  rw [izero_add, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at t
  exact t

theorem imul_le_left {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply ile_of_sub_nonneg
  rw [← imul_sub]
  exact imul_nonneg_af hc (isub_nonneg_of_le h)

theorem imul_le_right {a b c : Int} (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [imul_comm a, imul_comm b]
  exact imul_le_left hc h

theorem ile_total (a b : Int) : a ≤ b ∨ b ≤ a := by
  cases e : b - a with
  | ofNat n =>
    apply Or.inl
    apply ile_of_sub_nonneg
    rw [e]
    exact ile_nonneg_ofNat n
  | negSucc n =>
    apply Or.inr
    apply ile_of_sub_nonneg
    have r : a - b = -(b - a) := by rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
    rw [r, e]
    exact ile_nonneg_ofNat (n + 1)

theorem ile_antisymm {a b : Int} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  obtain ⟨n, hn⟩ := (izdiff_le_iff_nonneg a b).mp hab
  obtain ⟨m, hm⟩ := (izdiff_le_iff_nonneg b a).mp hba
  rw [hm, iadd_assoc] at hn
  have z : Int.ofNat (m + n) = Int.ofNat 0 :=
    iadd_left_cancel (hn.symm.trans (iadd_zero b).symm)
  have h : m = 0 := Nat.eq_zero_of_le_zero (Int.ofNat.inj z ▸ Nat.le_add_right m n)
  rw [h] at hm
  exact hm.trans (iadd_zero b)

instance : Add PExpr := ⟨.add⟩
instance : Sub PExpr := ⟨.sub⟩
instance : Neg PExpr := ⟨.neg⟩
instance : Mul PExpr := ⟨.mul⟩
instance (n : Nat) : OfNat PExpr n := ⟨.lit (.ofNat n)⟩

def values : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => values xs n

/-! ## Finite sums and order bounds used by several modules -/

namespace Finite

variable {I : Type}

def total : List I → (I → Int) → Int
  | [], _ => 0
  | i :: is, f => f i + total is f

variable (is : List I)

theorem total_congr {f g : I → Int} (h : ∀ i, f i = g i) : total is f = total is g := by
  induction is with
  | nil => rfl
  | cons i is ih => exact (congrArg (· + total is f) (h i)).trans (congrArg (g i + ·) ih)

theorem total_zero : total is (fun _ => 0) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => exact (izero_add _).trans ih

theorem total_add (f g : I → Int) :
    total is (fun i => f i + g i) = total is f + total is g := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change f i + g i + total is (fun t => f t + g t) = (f i + total is f) + (g i + total is g)
    rw [ih, iadd_four_swap]

theorem total_scale (a : Int) (f : I → Int) :
    total is (fun i => a * f i) = a * total is f := by
  induction is with
  | nil => exact (imul_zero a).symm
  | cons i is ih =>
    exact (congrArg (a * f i + ·) ih).trans (imul_add a _ _).symm

theorem total_mono {f g : I → Int} (h : ∀ i, f i ≤ g i) : total is f ≤ total is g := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih => exact iadd_le_iadd_af (h i) ih

def dot (u v : I → Int) := total is (fun i => u i * v i)

theorem dot_comm (u v : I → Int) : dot is u v = dot is v u :=
  total_congr is (fun _ => imul_comm _ _)

end Finite

/-! ## Strict inequalities and cancellation by positive integers -/

def sq (x : Int) := x*x

theorem gap_pos {x y : Int} (h : x < y) : 0 < y - x := by
  rcases (ilt_iff_exists_succ x y).mp h with ⟨n, e⟩
  apply (ilt_iff_exists_succ _ _).mpr
  exact ⟨n, by rw [e, Int.sub_eq_add_neg, iadd_comm x, iadd_assoc, iadd_neg_right, iadd_zero, izero_add]⟩

theorem lt_of_gap {x y : Int} (h : 0 < y - x) : x < y := by
  rcases (ilt_iff_exists_succ _ _).mp h with ⟨n, e⟩
  rw [izero_add] at e
  exact (ilt_iff_exists_succ _ _).mpr ⟨n, by
    rw [← e, Int.sub_eq_add_neg, iadd_comm y, ← iadd_assoc, iadd_neg_right, izero_add]⟩

theorem pos_ne {x : Int} (h : 0 < x) : x ≠ 0 := by
  rcases (ilt_iff_exists_succ _ _).mp h with ⟨n, e⟩
  rw [e, izero_add]
  intro eq
  exact Nat.noConfusion (Int.ofNat.inj eq)

theorem pos_nonneg {x : Int} (h : 0 < x) : 0 ≤ x := by
  rcases (ilt_iff_exists_succ _ _).mp h with ⟨n, e⟩
  rw [e, izero_add]
  exact ile_nonneg_ofNat _

theorem exclude_le {x y : Int} (h : x < y) (g : y ≤ x) : False := by
  have e := ile_antisymm (ile_of_sub_nonneg (pos_nonneg (gap_pos h))) g
  exact pos_ne (gap_pos h) (isub_eq_zero_iff.mpr e.symm)

theorem scale_lt {x y a : Int} (ha : 0 < a) (h : x < y) : a*x < a*y := by
  apply lt_of_gap
  rw [← imul_sub]
  exact imul_pos_af ha (gap_pos h)

theorem unscale_lt {x y a : Int} (ha : 0 < a) (h : a*x < a*y) : x < y := by
  apply lt_of_gap
  have hp := gap_pos h
  rw [← imul_sub] at hp
  rcases ile_total (y-x) 0 with he|he
  · have g := imul_le_left (pos_nonneg ha) he
    rw [imul_zero] at g
    exact False.elim (exclude_le hp g)
  · rcases (izdiff_le_iff_nonneg _ _).mp he with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [hn, izero_add] at hp
      change 0 < a*0 at hp
      rw [imul_zero] at hp
      exact False.elim (pos_ne hp rfl)
    | succ n => exact (ilt_iff_exists_succ _ _).mpr ⟨n, hn⟩

end ExactCert6

namespace ExactCert6.Relativity
open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! ## Light-cone coordinates and the collinear Lorentz group -/

def interval (t x : Int) := sq t - sq x

def bt (c s t x : Int) := c*t - s*x

def bx (c s t x : Int) := c*x - s*t

def cc (a b c s : Int) := a*c + b*s

def ss (a b c s : Int) := a*s + b*c

def pair (t x u y : Int) := t*u - x*y

def wedge (t x u y : Int) := t*y - x*u

theorem null_product (t x : Int) :
    interval t x = (t + x)*(t - x) :=
  poly_eq_of_norm (values [t, x])
    (var 0*var 0 - var 1*var 1)
    ((var 0 + var 1)*(var 0 - var 1)) rfl

theorem boost_future (c s t x : Int) :
    bt c s t x + bx c s t x = (c - s)*(t + x) :=
  poly_eq_of_norm (values [c, s, t, x])
    (var 0*var 2 - var 1*var 3 + (var 0*var 3 - var 1*var 2))
    ((var 0 - var 1)*(var 2 + var 3)) rfl

theorem boost_past (c s t x : Int) :
    bt c s t x - bx c s t x = (c + s)*(t - x) :=
  poly_eq_of_norm (values [c, s, t, x])
    (var 0*var 2 - var 1*var 3 - (var 0*var 3 - var 1*var 2))
    ((var 0 + var 1)*(var 2 - var 3)) rfl

theorem boost_norm (c s t x : Int) :
    interval (bt c s t x) (bx c s t x) = interval c s*interval t x :=
  poly_eq_of_norm (values [c, s, t, x])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 2 - var 1*var 3) - (var 0*var 3 - var 1*var 2)*(var 0*var 3
      - var 1*var 2))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 - var 3*var 3)) rfl

theorem boost_pair (c s t x u y : Int) :
    pair (bt c s t x) (bx c s t x) (bt c s u y) (bx c s u y) = interval c s*pair t x u y :=
  poly_eq_of_norm (values [c, s, t, x, u, y])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 4 - var 1*var 5) - (var 0*var 3 - var 1*var 2)*(var 0*var 5
      - var 1*var 4))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 4 - var 3*var 5)) rfl

theorem boost_area (c s t x u y : Int) :
    wedge (bt c s t x) (bx c s t x) (bt c s u y) (bx c s u y) = interval c s*wedge t x u y :=
  poly_eq_of_norm (values [c, s, t, x, u, y])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 5 - var 1*var 4) - (var 0*var 3 - var 1*var 2)*(var 0*var 4
      - var 1*var 5))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 5 - var 3*var 4)) rfl

theorem gram_determinant (t x u y : Int) :
    interval t x*interval u y - sq (pair t x u y) = -sq (wedge t x u y) :=
  poly_eq_of_norm (values [t, x, u, y])
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 - var 3*var 3) - (var 0*var 2 - var 1*var 3)*(var 0*var 2
      - var 1*var 3))
    (-((var 0*var 3 - var 1*var 2)*(var 0*var 3 - var 1*var 2))) rfl

theorem time_inverse (c s t x : Int) :
    bt c (-s) (bt c s t x) (bx c s t x) = interval c s*t :=
  poly_eq_of_norm (values [c, s, t, x])
    (var 0*(var 0*var 2 - var 1*var 3) - -var 1*(var 0*var 3 - var 1*var 2))
    ((var 0*var 0 - var 1*var 1)*var 2) rfl

theorem space_inverse (c s t x : Int) :
    bx c (-s) (bt c s t x) (bx c s t x) = interval c s*x :=
  poly_eq_of_norm (values [c, s, t, x])
    (var 0*(var 0*var 3 - var 1*var 2) - -var 1*(var 0*var 2 - var 1*var 3))
    ((var 0*var 0 - var 1*var 1)*var 3) rfl

theorem compose_time (a b c s t x : Int) :
    bt a b (bt c s t x) (bx c s t x) = bt (cc a b c s) (ss a b c s) t x :=
  poly_eq_of_norm (values [a, b, c, s, t, x])
    (var 0*(var 2*var 4 - var 3*var 5) - var 1*(var 2*var 5 - var 3*var 4))
    ((var 0*var 2 + var 1*var 3)*var 4 - (var 0*var 3 + var 1*var 2)*var 5) rfl

theorem compose_space (a b c s t x : Int) :
    bx a b (bt c s t x) (bx c s t x) = bx (cc a b c s) (ss a b c s) t x :=
  poly_eq_of_norm (values [a, b, c, s, t, x])
    (var 0*(var 2*var 5 - var 3*var 4) - var 1*(var 2*var 4 - var 3*var 5))
    ((var 0*var 2 + var 1*var 3)*var 5 - (var 0*var 3 + var 1*var 2)*var 4) rfl

theorem compose_norm (a b c s : Int) :
    interval (cc a b c s) (ss a b c s) = interval a b*interval c s :=
  poly_eq_of_norm (values [a, b, c, s])
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) - (var 0*var 3 + var 1*var 2)*(var 0*var 3
      + var 1*var 2))
    ((var 0*var 0 - var 1*var 1)*(var 2*var 2 - var 3*var 3)) rfl

theorem cosh_comm (a b c s : Int) :
    cc a b c s = cc c s a b :=
  poly_eq_of_norm (values [a, b, c, s])
    (var 0*var 2 + var 1*var 3)
    (var 2*var 0 + var 3*var 1) rfl

theorem sinh_comm (a b c s : Int) :
    ss a b c s = ss c s a b :=
  poly_eq_of_norm (values [a, b, c, s])
    (var 0*var 3 + var 1*var 2)
    (var 2*var 1 + var 3*var 0) rfl

theorem cosh_assoc (a b c s u v : Int) :
    cc (cc a b c s) (ss a b c s) u v = cc a b (cc c s u v) (ss c s u v) :=
  poly_eq_of_norm (values [a, b, c, s, u, v])
    ((var 0*var 2 + var 1*var 3)*var 4 + (var 0*var 3 + var 1*var 2)*var 5)
    (var 0*(var 2*var 4 + var 3*var 5) + var 1*(var 2*var 5 + var 3*var 4)) rfl

theorem sinh_assoc (a b c s u v : Int) :
    ss (cc a b c s) (ss a b c s) u v = ss a b (cc c s u v) (ss c s u v) :=
  poly_eq_of_norm (values [a, b, c, s, u, v])
    ((var 0*var 2 + var 1*var 3)*var 5 + (var 0*var 3 + var 1*var 2)*var 4)
    (var 0*(var 2*var 5 + var 3*var 4) + var 1*(var 2*var 4 + var 3*var 5)) rfl

theorem rapidity_product (a b c s : Int) :
    cc a b c s + ss a b c s = (a + b)*(c + s) :=
  poly_eq_of_norm (values [a, b, c, s])
    (var 0*var 2 + var 1*var 3 + (var 0*var 3 + var 1*var 2))
    ((var 0 + var 1)*(var 2 + var 3)) rfl

theorem inverse_rapidity (a b c s : Int) :
    cc a b c s - ss a b c s = (a - b)*(c - s) :=
  poly_eq_of_norm (values [a, b, c, s])
    (var 0*var 2 + var 1*var 3 - (var 0*var 3 + var 1*var 2))
    ((var 0 - var 1)*(var 2 - var 3)) rfl

theorem hyperbola_param (p q : Int) :
    interval (sq p + sq q) (2*p*q) = sq (sq p - sq q) :=
  poly_eq_of_norm (values [p, q])
    ((var 0*var 0 + var 1*var 1)*(var 0*var 0 + var 1*var 1) - (2*var 0*var 1)*(2*var 0*var 1))
    ((var 0*var 0 - var 1*var 1)*(var 0*var 0 - var 1*var 1)) rfl

theorem param_forward (p q : Int) :
    sq p + sq q - 2*p*q = sq (p - q) :=
  poly_eq_of_norm (values [p, q])
    (var 0*var 0 + var 1*var 1 - 2*var 0*var 1)
    ((var 0 - var 1)*(var 0 - var 1)) rfl

theorem param_backward (p q : Int) :
    sq p + sq q + 2*p*q = sq (p + q) :=
  poly_eq_of_norm (values [p, q])
    (var 0*var 0 + var 1*var 1 + 2*var 0*var 1)
    ((var 0 + var 1)*(var 0 + var 1)) rfl

theorem param_compose_even (p q u v : Int) :
    cc (sq p + sq q) (2*p*q) (sq u + sq v) (2*u*v) = sq (p*u + q*v) + sq (p*v + q*u) :=
  poly_eq_of_norm (values [p, q, u, v])
    ((var 0*var 0 + var 1*var 1)*(var 2*var 2 + var 3*var 3) + (2*var 0*var 1)*(2*var 2*var 3))
    ((var 0*var 2 + var 1*var 3)*(var 0*var 2 + var 1*var 3) + (var 0*var 3 + var 1*var 2)*(var 0*var 3
      + var 1*var 2)) rfl

theorem param_compose_odd (p q u v : Int) :
    ss (sq p + sq q) (2*p*q) (sq u + sq v) (2*u*v) = 2*(p*u + q*v)*(p*v + q*u) :=
  poly_eq_of_norm (values [p, q, u, v])
    ((var 0*var 0 + var 1*var 1)*(2*var 2*var 3) + (2*var 0*var 1)*(var 2*var 2 + var 3*var 3))
    (2*(var 0*var 2 + var 1*var 3)*(var 0*var 3 + var 1*var 2)) rfl

theorem velocity_defect (u v : Int) :
    sq (1 + u*v) - sq (u + v) = (1 - sq u)*(1 - sq v) :=
  poly_eq_of_norm (values [u, v])
    ((1 + var 0*var 1)*(1 + var 0*var 1) - (var 0 + var 1)*(var 0 + var 1))
    ((1 - var 0*var 0)*(1 - var 1*var 1)) rfl

theorem velocity_shift (u v : Int) :
    u + v - u*(1 + u*v) = v*(1 - sq u) :=
  poly_eq_of_norm (values [u, v])
    (var 0 + var 1 - var 0*(1 + var 0*var 1))
    (var 1*(1 - var 0*var 0)) rfl

theorem velocity_monotone (u w v : Int) :
    (u + w)*(1 + v*w) - (v + w)*(1 + u*w) = (u - v)*(1 - sq w) :=
  poly_eq_of_norm (values [u, w, v])
    ((var 0 + var 1)*(1 + var 2*var 1) - (var 2 + var 1)*(1 + var 0*var 1))
    ((var 0 - var 2)*(1 - var 1*var 1)) rfl

theorem velocity_inverse (u v : Int) :
    u + v - v*(1 + u*v) = u*(1 + u*v - v*(u + v)) :=
  poly_eq_of_norm (values [u, v])
    (var 0 + var 1 - var 1*(1 + var 0*var 1))
    (var 0*(1 + var 0*var 1 - var 1*(var 0 + var 1))) rfl

theorem doppler_aberration (c s z : Int) :
    sq (c - s*z) - sq (c*z - s) = interval c s*(1 - sq z) :=
  poly_eq_of_norm (values [c, s, z])
    ((var 0 - var 1*var 2)*(var 0 - var 1*var 2) - (var 0*var 2 - var 1)*(var 0*var 2 - var 1))
    ((var 0*var 0 - var 1*var 1)*(1 - var 2*var 2)) rfl

theorem aberration_shift (c z s : Int) :
    c*z - s - z*(c - s*z) = s*(sq z - 1) :=
  poly_eq_of_norm (values [c, z, s])
    (var 0*var 1 - var 2 - var 1*(var 0 - var 2*var 1))
    (var 2*(var 1*var 1 - 1)) rfl

theorem transverse_interval (c s t x d y z : Int) :
    interval (bt c s t x) (bx c s t x) - sq (d*y) - sq (d*z) = sq d*(interval t x - sq y - sq z) +
      (interval c s - sq d)*interval t x :=
  poly_eq_of_norm (values [c, s, t, x, d, y, z])
    ((var 0*var 2 - var 1*var 3)*(var 0*var 2 - var 1*var 3) - (var 0*var 3 - var 1*var 2)*(var 0*var 3
      - var 1*var 2) - (var 4*var 5)*(var 4*var 5) - (var 4*var 6)*(var 4*var 6))
    (var 4*var 4*(var 2*var 2 - var 3*var 3 - var 5*var 5 - var 6*var 6) + (var 0*var 0 - var 1*var 1 -
      var 4*var 4)*(var 2*var 2 - var 3*var 3)) rfl

theorem minkowski {c s d : Int} (h : interval c s = sq d) (t x : Int) :
    interval (bt c s t x) (bx c s t x) = sq d * interval t x := by
  rw [boost_norm, h]

theorem minkowski_four {c s d : Int} (h : interval c s = sq d) (t x y z : Int) :
    interval (bt c s t x) (bx c s t x) - sq (d*y) - sq (d*z) =
      sq d * (interval t x - sq y - sq z) := by
  rw [transverse_interval, h, isub_self, izero_mul, iadd_zero]

theorem collinear_commute (a b c s t x : Int) :
    (bt a b (bt c s t x) (bx c s t x), bx a b (bt c s t x) (bx c s t x)) =
    (bt c s (bt a b t x) (bx a b t x), bx c s (bt a b t x) (bx a b t x)) := by
  rw [compose_time, compose_space, compose_time c, compose_space c, cosh_comm, sinh_comm]

theorem boost_composition {a b c s d e : Int} (h : interval a b = sq d) (k : interval c s = sq e) :
    interval (cc a b c s) (ss a b c s) = sq (d*e) := by
  rw [compose_norm, h, k]
  exact imul_four_swap d d e e

theorem timelike_preserved {c s d t x : Int} (h : interval c s = sq d) (hd : d ≠ 0)
    (p : 0 < interval t x) : 0 < interval (bt c s t x) (bx c s t x) := by
  rw [minkowski h]
  exact imul_pos_af (isq_pos_of_ne_zero_af hd) p

theorem null_reflection {c s t x : Int} (h : interval c s ≠ 0) :
    interval (bt c s t x) (bx c s t x) = 0 ↔ interval t x = 0 := by
  rw [boost_norm]
  exact ⟨fun e => imul_cancel_ne_zero_af h (e.trans (imul_zero _).symm),
    fun e => by rw [e, imul_zero]⟩

theorem spacelike_preserved {c s t x : Int} (h : 0 < interval c s) (p : interval t x < 0) :
    interval (bt c s t x) (bx c s t x) < 0 := by
  have e := scale_lt h p
  rw [imul_zero] at e
  rw [boost_norm]
  exact e

/-! ## Scattering in signature (+,−,−,−) -/

def channel (a b c : Int) := sq (a + b) + sq (a - c) + sq (a - (a + b - c))

def shell (e x y z : Int) := sq e - sq x - sq y - sq z

def kallen (x y z : Int) := sq (x - y - z) - 4*y*z

theorem channel_balance (a b c : Int) :
    channel a b c = sq a + sq b + sq c + sq (a + b - c) :=
  poly_eq_of_norm (values [a, b, c])
    ((var 0 + var 1)*(var 0 + var 1) + (var 0 - var 2)*(var 0 - var 2) + (var 0 - (var 0 + var 1 - var
      2))*(var 0 - (var 0 + var 1 - var 2)))
    (var 0*var 0 + var 1*var 1 + var 2*var 2 + (var 0 + var 1 - var 2)*(var 0 + var 1 - var 2)) rfl

theorem sum_shell (t u x y : Int) :
    interval (t + u) (x + y) = interval t x + interval u y + 2*pair t x u y :=
  poly_eq_of_norm (values [t, u, x, y])
    ((var 0 + var 1)*(var 0 + var 1) - (var 2 + var 3)*(var 2 + var 3))
    (var 0*var 0 - var 2*var 2 + (var 1*var 1 - var 3*var 3) + 2*(var 0*var 1 - var 2*var 3)) rfl

theorem transfer_shell (t u x y : Int) :
    interval (t - u) (x - y) = interval t x + interval u y - 2*pair t x u y :=
  poly_eq_of_norm (values [t, u, x, y])
    ((var 0 - var 1)*(var 0 - var 1) - (var 2 - var 3)*(var 2 - var 3))
    (var 0*var 0 - var 2*var 2 + (var 1*var 1 - var 3*var 3) - 2*(var 0*var 1 - var 2*var 3)) rfl

theorem exchange_gap (t u x y : Int) :
    interval (t + u) (x + y) - interval (t - u) (x - y) = 4*pair t x u y :=
  poly_eq_of_norm (values [t, u, x, y])
    ((var 0 + var 1)*(var 0 + var 1) - (var 2 + var 3)*(var 2 + var 3) - ((var 0 - var 1)*(var 0 - var
      1) - (var 2 - var 3)*(var 2 - var 3)))
    (4*(var 0*var 1 - var 2*var 3)) rfl

theorem elastic_transfer (e p q : Int) :
    interval (e - e) (p - q) = -sq (p - q) :=
  poly_eq_of_norm (values [e, p, q])
    ((var 0 - var 0)*(var 0 - var 0) - (var 1 - var 2)*(var 1 - var 2))
    (-((var 1 - var 2)*(var 1 - var 2))) rfl

theorem lab_invariant (e m p : Int) :
    interval (e + m) p = interval e p + sq m + 2*m*e :=
  poly_eq_of_norm (values [e, m, p])
    ((var 0 + var 1)*(var 0 + var 1) - var 2*var 2)
    (var 0*var 0 - var 2*var 2 + var 1*var 1 + 2*var 1*var 0) rfl

theorem target_recoil (m t p : Int) :
    interval (m + t) p - sq m = t*(2*m + t) - sq p :=
  poly_eq_of_norm (values [m, t, p])
    ((var 0 + var 1)*(var 0 + var 1) - var 2*var 2 - var 0*var 0)
    (var 1*(2*var 0 + var 1) - var 2*var 2) rfl

theorem incoming_flux (t u x y : Int) :
    kallen (interval (t + u) (x + y)) (interval t x) (interval u y) = 4*sq (wedge t x u y) :=
  poly_eq_of_norm (values [t, u, x, y])
    ((((var 0 + var 1)*(var 0 + var 1) - (var 2 + var 3)*(var 2 + var 3)) - (var 0*var 0 - var 2*var 2)
      - (var 1*var 1 - var 3*var 3))*(((var 0 + var 1)*(var 0 + var 1) - (var 2 + var 3)*(var 2 + var
      3)) - (var 0*var 0 - var 2*var 2) - (var 1*var 1 - var 3*var 3)) - 4*(var 0*var 0 - var 2*var
      2)*(var 1*var 1 - var 3*var 3))
    (4*((var 0*var 3 - var 2*var 1)*(var 0*var 3 - var 2*var 1))) rfl

theorem kallen_threshold (s m n : Int) :
    kallen s (sq m) (sq n) = (s - sq (m + n))*(s - sq (m - n)) :=
  poly_eq_of_norm (values [s, m, n])
    ((var 0 - (var 1*var 1) - (var 2*var 2))*(var 0 - (var 1*var 1) - (var 2*var 2)) - 4*(var 1*var
      1)*(var 2*var 2))
    ((var 0 - (var 1 + var 2)*(var 1 + var 2))*(var 0 - (var 1 - var 2)*(var 1 - var 2))) rfl

theorem kallen_exchange (x y z : Int) :
    kallen x y z = kallen y x z :=
  poly_eq_of_norm (values [x, y, z])
    ((var 0 - var 1 - var 2)*(var 0 - var 1 - var 2) - 4*var 1*var 2)
    ((var 1 - var 0 - var 2)*(var 1 - var 0 - var 2) - 4*var 0*var 2) rfl

theorem kallen_cyclic (x y z : Int) :
    kallen x y z = kallen y z x :=
  poly_eq_of_norm (values [x, y, z])
    ((var 0 - var 1 - var 2)*(var 0 - var 1 - var 2) - 4*var 1*var 2)
    ((var 1 - var 2 - var 0)*(var 1 - var 2 - var 0) - 4*var 2*var 0) rfl

theorem kallen_homogeneous (k x y z : Int) :
    kallen (k*x) (k*y) (k*z) = sq k*kallen x y z :=
  poly_eq_of_norm (values [k, x, y, z])
    (((var 0*var 1) - (var 0*var 2) - (var 0*var 3))*((var 0*var 1) - (var 0*var 2) - (var 0*var 3)) -
      4*(var 0*var 2)*(var 0*var 3))
    (var 0*var 0*((var 1 - var 2 - var 3)*(var 1 - var 2 - var 3) - 4*var 2*var 3)) rfl

theorem kallen_root_separation (m n : Int) :
    sq (m + n) - sq (m - n) = 4*m*n :=
  poly_eq_of_norm (values [m, n])
    ((var 0 + var 1)*(var 0 + var 1) - (var 0 - var 1)*(var 0 - var 1))
    (4*var 0*var 1) rfl

theorem decay_energy (s x y : Int) :
    sq (s + x - y) - kallen s x y = 4*s*x :=
  poly_eq_of_norm (values [s, x, y])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - ((var 0 - var 1 - var 2)*(var 0 - var 1 - var 2)
      - 4*var 1*var 2))
    (4*var 0*var 1) rfl

theorem decay_energy_balance (s x y : Int) :
    s + x - y + (s + y - x) = 2*s :=
  poly_eq_of_norm (values [s, x, y])
    (var 0 + var 1 - var 2 + (var 0 + var 2 - var 1))
    (2*var 0) rfl

theorem decay_energy_asymmetry (s x y : Int) :
    s + x - y - (s + y - x) = 2*(x - y) :=
  poly_eq_of_norm (values [s, x, y])
    (var 0 + var 1 - var 2 - (var 0 + var 2 - var 1))
    (2*(var 1 - var 2)) rfl

theorem decay_scalar_product (s x y : Int) :
    (s + x - y)*(s + y - x) + kallen s x y = 2*s*(s - x - y) :=
  poly_eq_of_norm (values [s, x, y])
    ((var 0 + var 1 - var 2)*(var 0 + var 2 - var 1) + ((var 0 - var 1 - var 2)*(var 0 - var 1 - var 2)
      - 4*var 1*var 2))
    (2*var 0*(var 0 - var 1 - var 2)) rfl

theorem massless_decay (s x : Int) :
    kallen s x 0 = sq (s - x) :=
  poly_eq_of_norm (values [s, x])
    ((var 0 - var 1 - 0)*(var 0 - var 1 - 0) - 4*var 1*0)
    ((var 0 - var 1)*(var 0 - var 1)) rfl

theorem equal_mass_decay (s x : Int) :
    kallen s x x = s*(s - 4*x) :=
  poly_eq_of_norm (values [s, x])
    ((var 0 - var 1 - var 1)*(var 0 - var 1 - var 1) - 4*var 1*var 1)
    (var 0*(var 0 - 4*var 1)) rfl

theorem cm_threshold (a b p : Int) :
    kallen (sq (a + b)) (sq a - sq p) (sq b - sq p) = 4*sq (a + b)*sq p :=
  poly_eq_of_norm (values [a, b, p])
    ((((var 0 + var 1)*(var 0 + var 1)) - (var 0*var 0 - var 2*var 2) - (var 1*var 1 - var 2*var
      2))*(((var 0 + var 1)*(var 0 + var 1)) - (var 0*var 0 - var 2*var 2) - (var 1*var 1 - var 2*var
      2)) - 4*(var 0*var 0 - var 2*var 2)*(var 1*var 1 - var 2*var 2))
    (4*((var 0 + var 1)*(var 0 + var 1))*(var 2*var 2)) rfl

theorem cm_angular_sum (p z : Int) :
    -2*sq p*(1 - z) - 2*sq p*(1 + z) = -4*sq p :=
  poly_eq_of_norm (values [p, z])
    (-2*(var 0*var 0)*(1 - var 1) - 2*(var 0*var 0)*(1 + var 1))
    (-4*(var 0*var 0)) rfl

theorem cm_transverse (p z : Int) :
    (-2*sq p*(1-z))*(-2*sq p*(1+z)) = 4*sq p*sq p*(1-sq z) :=
  poly_eq_of_norm (values [p, z])
    ((-2*(var 0*var 0)*(1-var 1))*(-2*(var 0*var 0)*(1+var 1)))
    (4*(var 0*var 0)*(var 0*var 0)*(1-var 1*var 1)) rfl

theorem mandelstam_cancel (a b c d x y z w : Int) :
    (a + b + c + d) - (x + y + z + w) =
      (a-x) + (b-y) + (c-z) + (d-w) := by
  rw [Int.sub_eq_add_neg, ineg_add, ineg_add, ineg_add, iadd_four_swap,
      iadd_four_swap (a+b), iadd_four_swap a]
  rfl

/-- Incoming four-momenta a,b and outgoing c,d, with d eliminated by conservation.
    Each channel collects the s, t and u contributions from one coordinate. -/
theorem mandelstam_sum (a b c x y z p q r i j k : Int) :
    channel a b c - channel x y z - channel p q r - channel i j k =
      shell a x p i + shell b y q j + shell c z r k +
      shell (a+b-c) (x+y-z) (p+q-r) (i+j-k) := by
  rw [channel_balance, channel_balance, channel_balance, channel_balance,
      mandelstam_cancel, mandelstam_cancel, mandelstam_cancel]
  rfl

/-! ## Compton recoil. Frequencies in energy units and z the scattering cosine -/

def recoil (a b z : Int) := sq (a - b*z) + sq b*(1 - sq z)

def compton (m a b z : Int) := m*(a - b) - a*b*(1 - z)

def denom (m a z : Int) := m + a*(1 - z)

theorem photon_transfer (a b z : Int) :
    recoil a b z = sq (a - b) + 2*a*b*(1 - z) :=
  poly_eq_of_norm (values [a, b, z])
    ((var 0 - var 1*var 2)*(var 0 - var 1*var 2) + var 1*var 1*(1 - var 2*var 2))
    ((var 0 - var 1)*(var 0 - var 1) + 2*var 0*var 1*(1 - var 2)) rfl

theorem compton_residual (m a b z : Int) :
    sq (m + a - b) - recoil a b z - sq m = 2*compton m a b z :=
  poly_eq_of_norm (values [m, a, b, z])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - ((var 1 - var 2*var 3)*(var 1 - var 2*var 3) +
      var 2*var 2*(1 - var 3*var 3)) - var 0*var 0)
    (2*(var 0*(var 1 - var 2) - var 1*var 2*(1 - var 3))) rfl

theorem compton_frequency (m a b z : Int) :
    compton m a b z = a*m - b*denom m a z :=
  poly_eq_of_norm (values [m, a, b, z])
    (var 0*(var 1 - var 2) - var 1*var 2*(1 - var 3))
    (var 1*var 0 - var 2*(var 0 + var 1*(1 - var 3))) rfl

theorem compton_forward (m a b : Int) :
    compton m a b 1 = m*(a - b) :=
  poly_eq_of_norm (values [m, a, b])
    (var 0*(var 1 - var 2) - var 1*var 2*(1 - 1))
    (var 0*(var 1 - var 2)) rfl

theorem compton_backscatter (m a b : Int) :
    compton m a b (-1) = a*m - b*(m + 2*a) :=
  poly_eq_of_norm (values [m, a, b])
    (var 0*(var 1 - var 2) - var 1*var 2*(1 - -1))
    (var 1*var 0 - var 2*(var 0 + 2*var 1)) rfl

theorem compton_edge (a m : Int) :
    a*denom m a (-1) - a*m = 2*sq a :=
  poly_eq_of_norm (values [a, m])
    (var 0*(var 1 + var 0*(1 - -1)) - var 0*var 1)
    (2*(var 0*var 0)) rfl

theorem compton_monotonicity (a m z w : Int) :
    a*m*denom m a z - a*m*denom m a w = sq a*m*(w - z) :=
  poly_eq_of_norm (values [a, m, z, w])
    (var 0*var 1*(var 1 + var 0*(1 - var 2)) - var 0*var 1*(var 1 + var 0*(1 - var 3)))
    (var 0*var 0*var 1*(var 3 - var 2)) rfl

theorem compton_recoil_energy (a m z : Int) :
    a*denom m a z - a*m = sq a*(1 - z) :=
  poly_eq_of_norm (values [a, m, z])
    (var 0*(var 1 + var 0*(1 - var 2)) - var 0*var 1)
    (var 0*var 0*(1 - var 2)) rfl

theorem compton_double_shift (m a z w : Int) :
    denom m a z*m + a*m*(1 - w) = m*(m + a*(2 - z - w)) :=
  poly_eq_of_norm (values [m, a, z, w])
    ((var 0 + var 1*(1 - var 2))*var 0 + var 1*var 0*(1 - var 3))
    (var 0*(var 0 + var 1*(2 - var 2 - var 3))) rfl

theorem thomson_numerator (a b z : Int) :
    sq a + sq b - a*b*(1 - sq z) = sq (a - b) + a*b*(1 + sq z) :=
  poly_eq_of_norm (values [a, b, z])
    (var 0*var 0 + var 1*var 1 - var 0*var 1*(1 - var 2*var 2))
    ((var 0 - var 1)*(var 0 - var 1) + var 0*var 1*(1 + var 2*var 2)) rfl

theorem compton_law {m a b z : Int} (h : sq (m+a-b) - recoil a b z = sq m) :
    m*(a-b) = a*b*(1-z) := by
  have q := compton_residual m a b z
  rw [h, isub_self] at q
  apply isub_eq_zero_iff.mp
  exact imul_cancel_ne_zero_af (k := 2) (by decide) (q.symm.trans (imul_zero _).symm)

theorem backscatter_edge {m a b : Int} (h : compton m a b (-1) = 0) :
    (a-b)*(m+2*a) = 2*sq a := by
  rw [compton_backscatter] at h
  have e := compton_edge a m
  have d : denom m a (-1) = m + 2*a := by
    change m + a * 2 = _
    rw [imul_comm a]
  rw [d, isub_eq_zero_iff.mp h, ← isub_mul] at e
  exact e

/-! ## Endothermic threshold. A and X are incident and target rest energies -/

def labS (A X T : Int) := sq (A + X) + 2*X*T

def rel (A X Q : Int) := sq (A + X - Q) - sq (A + X)

def nr (A X Q : Int) := -2*Q*(A + X)

theorem threshold_defect (A X T Q : Int) :
    labS A X T - sq (A + X - Q) = 2*X*T - rel A X Q :=
  poly_eq_of_norm (values [A, X, T, Q])
    ((var 0 + var 1)*(var 0 + var 1) + 2*var 1*var 2 - (var 0 + var 1 - var 3)*(var 0 + var 1 - var 3))
    (2*var 1*var 2 - ((var 0 + var 1 - var 3)*(var 0 + var 1 - var 3) - (var 0 + var 1)*(var 0 + var
      1))) rfl

theorem threshold_factor (A X Q : Int) :
    rel A X Q = -Q*(2*(A + X) - Q) :=
  poly_eq_of_norm (values [A, X, Q])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1))
    (-var 2*(2*(var 0 + var 1) - var 2)) rfl

theorem threshold_excess (A X Q : Int) :
    rel A X Q - nr A X Q = sq Q :=
  poly_eq_of_norm (values [A, X, Q])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1) - -2*var 2*(var
      0 + var 1))
    (var 2*var 2) rfl

theorem threshold_additivity (A X Q R : Int) :
    rel A X (Q + R) - rel A X Q - rel A X R = 2*Q*R :=
  poly_eq_of_norm (values [A, X, Q, R])
    ((var 0 + var 1 - (var 2 + var 3))*(var 0 + var 1 - (var 2 + var 3)) - (var 0 + var 1)*(var 0 + var
      1) - ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1)) - ((var
      0 + var 1 - var 3)*(var 0 + var 1 - var 3) - (var 0 + var 1)*(var 0 + var 1)))
    (2*var 2*var 3) rfl

theorem threshold_cascade (A X Q R : Int) :
    rel A X (Q + R) = rel A X Q + rel (A - Q) X R :=
  poly_eq_of_norm (values [A, X, Q, R])
    ((var 0 + var 1 - (var 2 + var 3))*(var 0 + var 1 - (var 2 + var 3)) - (var 0 + var 1)*(var 0 + var
      1))
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1) + (((var 0 - var
      2) + var 1 - var 3)*((var 0 - var 2) + var 1 - var 3) - ((var 0 - var 2) + var 1)*((var 0 - var
      2) + var 1))) rfl

theorem threshold_sensitivity (A X Q R : Int) :
    rel A X Q - rel A X R = (R - Q)*(2*(A + X) - Q - R) :=
  poly_eq_of_norm (values [A, X, Q, R])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1) - ((var 0 + var
      1 - var 3)*(var 0 + var 1 - var 3) - (var 0 + var 1)*(var 0 + var 1)))
    ((var 3 - var 2)*(2*(var 0 + var 1) - var 2 - var 3)) rfl

theorem threshold_reverse (A X Q : Int) :
    rel A X Q + rel A X (-Q) = 2*sq Q :=
  poly_eq_of_norm (values [A, X, Q])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1) + ((var 0 + var
      1 - -var 2)*(var 0 + var 1 - -var 2) - (var 0 + var 1)*(var 0 + var 1)))
    (2*(var 2*var 2)) rfl

theorem threshold_target (A Y Q X : Int) :
    rel A Y Q - rel A X Q = 2*Q*(X - Y) :=
  poly_eq_of_norm (values [A, Y, Q, X])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) - (var 0 + var 1)*(var 0 + var 1) - ((var 0 + var
      3 - var 2)*(var 0 + var 3 - var 2) - (var 0 + var 3)*(var 0 + var 3)))
    (2*var 2*(var 3 - var 1)) rfl

theorem nr_mass_split (A X Q : Int) :
    nr A X Q = -Q*(2*X) + -2*Q*A :=
  poly_eq_of_norm (values [A, X, Q])
    (-2*var 2*(var 0 + var 1))
    (-var 2*(2*var 1) + -2*var 2*var 0) rfl

theorem lab_energy_excess (A X T U : Int) :
    labS A X T - labS A X U = 2*X*(T - U) :=
  poly_eq_of_norm (values [A, X, T, U])
    ((var 0 + var 1)*(var 0 + var 1) + 2*var 1*var 2 - ((var 0 + var 1)*(var 0 + var 1) + 2*var 1*var
      3))
    (2*var 1*(var 2 - var 3)) rfl

theorem threshold_mass_units (a c x q : Int) :
    rel (a*sq c) (x*sq c) (q*sq c) = sq (sq c)*rel a x q :=
  poly_eq_of_norm (values [a, c, x, q])
    (((var 0*(var 1*var 1)) + (var 2*(var 1*var 1)) - (var 3*(var 1*var 1)))*((var 0*(var 1*var 1)) +
      (var 2*(var 1*var 1)) - (var 3*(var 1*var 1))) - ((var 0*(var 1*var 1)) + (var 2*(var 1*var
      1)))*((var 0*(var 1*var 1)) + (var 2*(var 1*var 1))))
    ((var 1*var 1)*(var 1*var 1)*((var 0 + var 2 - var 3)*(var 0 + var 2 - var 3) - (var 0 + var
      2)*(var 0 + var 2))) rfl

theorem threshold_iff (A X Q T : Int) :
    labS A X T = sq (A+X-Q) ↔ 2*X*T = rel A X Q := by
  have e := threshold_defect A X T Q
  exact Iff.trans isub_eq_zero_iff.symm (Iff.trans (Iff.of_eq (congrArg (· = 0) e)) isub_eq_zero_iff)

theorem excess_positive (A X : Int) {Q : Int} (h : Q ≠ 0) :
    nr A X Q < rel A X Q := by
  apply lt_of_gap
  rw [threshold_excess]
  exact isq_pos_of_ne_zero_af h

theorem excess_exact {A X Q T U : Int} (t : labS A X T = sq (A+X-Q)) (u : 2*X*U = nr A X Q) :
    2*X*(T-U) = sq Q := by
  rw [imul_sub, (threshold_iff _ _ _ _).mp t, u, threshold_excess]

theorem endothermic_excess {A m c Q T U : Int} (hm : 0 < m) (hc : c ≠ 0) (hq : Q < 0)
    (t : labS A (m*sq c) T = sq (A+m*sq c-Q)) (u : 2*(m*sq c)*U = nr A (m*sq c) Q) :
    2*(m*sq c)*(T-U) = sq Q ∧ U < T := by
  refine ⟨excess_exact t u, ?_⟩
  apply unscale_lt (imul_pos_af (a := 2) (by decide) (imul_pos_af hm (isq_pos_of_ne_zero_af hc)))
  change 2*(m*sq c)*U < 2*(m*sq c)*T
  rw [u, (threshold_iff _ _ _ _).mp t]
  apply excess_positive
  intro h
  rw [h] at hq
  exact pos_ne hq rfl

/-! ## Ingoing Eddington–Finkelstein coordinates in signature (−,+,+,+) -/

def lapse (m r : Int) := r - 2*m

def ef (m r v u : Int) := -lapse m r*sq v + 2*r*v*u

def metricDet (a b c : Int) := a*c - sq b

theorem ef_determinant (f : Int) :
    metricDet (-f) 1 0 = -1 :=
  poly_eq_of_norm (values [f])
    (-var 0*0 - 1*1)
    (-1) rfl

theorem ef_scaled_det (m r : Int) :
    metricDet (-lapse m r) r 0 = -sq r :=
  poly_eq_of_norm (values [m, r])
    (-(var 1 - 2*var 0)*0 - var 1*var 1)
    (-(var 1*var 1)) rfl

theorem ef_radial_factor (m r v u : Int) :
    ef m r v u = v*(2*r*u - lapse m r*v) :=
  poly_eq_of_norm (values [m, r, v, u])
    (-(var 1 - 2*var 0)*(var 2*var 2) + 2*var 1*var 2*var 3)
    (var 2*(2*var 1*var 3 - (var 1 - 2*var 0)*var 2)) rfl

theorem ef_outgoing_null (m r : Int) :
    ef m r (2*r) (lapse m r) = 0 :=
  poly_eq_of_norm (values [m, r])
    (-(var 1 - 2*var 0)*((2*var 1)*(2*var 1)) + 2*var 1*(2*var 1)*(var 1 - 2*var 0))
    (0) rfl

theorem ef_ingoing_null (m r u : Int) :
    ef m r 0 u = 0 :=
  poly_eq_of_norm (values [m, r, u])
    (-(var 1 - 2*var 0)*(0*0) + 2*var 1*0*var 2)
    (0) rfl

theorem ef_diagonal_change (m r t u : Int) :
    lapse m r*ef m r (lapse m r*t + r*u) (lapse m r*u) = sq (lapse m r)*(sq (r*u) - sq (lapse m r*t))
      :=
  poly_eq_of_norm (values [m, r, t, u])
    ((var 1 - 2*var 0)*(-(var 1 - 2*var 0)*(((var 1 - 2*var 0)*var 2 + var 1*var 3)*((var 1 - 2*var
      0)*var 2 + var 1*var 3)) + 2*var 1*((var 1 - 2*var 0)*var 2 + var 1*var 3)*((var 1 - 2*var 0)*var
      3)))
    ((var 1 - 2*var 0)*(var 1 - 2*var 0)*((var 1*var 3)*(var 1*var 3) - ((var 1 - 2*var 0)*var 2)*((var
      1 - 2*var 0)*var 2))) rfl

theorem ef_horizon (m v u : Int) :
    ef m (2*m) v u = 4*m*v*u :=
  poly_eq_of_norm (values [m, v, u])
    (-((2*var 0) - 2*var 0)*(var 1*var 1) + 2*(2*var 0)*var 1*var 2)
    (4*var 0*var 1*var 2) rfl

theorem ef_killing (m r : Int) :
    ef m r 1 0 = 2*m - r :=
  poly_eq_of_norm (values [m, r])
    (-(var 1 - 2*var 0)*(1*1) + 2*var 1*1*0)
    (2*var 0 - var 1) rfl

theorem ef_angular_det (f r s : Int) :
    metricDet (-f) 1 0*sq r*sq r*sq s = -sq (sq r*s) :=
  poly_eq_of_norm (values [f, r, s])
    ((-var 0*0 - 1*1)*(var 1*var 1)*(var 1*var 1)*(var 2*var 2))
    (-((var 1*var 1*var 2)*(var 1*var 1*var 2))) rfl

theorem redshift_comparison (r m x : Int) :
    r*lapse m x - x*lapse m r = 2*m*(x - r) :=
  poly_eq_of_norm (values [r, m, x])
    (var 0*(var 2 - 2*var 1) - var 2*(var 0 - 2*var 1))
    (2*var 1*(var 2 - var 0)) rfl

theorem killing_inside {m r : Int} (h : r < 2*m) : 0 < ef m r 1 0 := by
  rw [ef_killing]
  exact gap_pos h

theorem killing_exterior {m r : Int} (h : 2*m < r) : ef m r 1 0 < 0 := by
  rw [ef_killing]
  apply lt_of_gap
  rw [Int.sub_eq_add_neg, izero_add, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  exact gap_pos h

theorem killing_horizon (m : Int) : ef m (2*m) 1 0 = 0 := by
  rw [ef_killing, isub_self]

theorem horizon_sign_flip {m r : Int} (hr : 0 < r) (h : r < 2*m) :
    0 < r*(2*m-r) := imul_pos_af hr (gap_pos h)

/-! ## Effective potential with fixed squared angular momentum l

V = pot / r³. Its first three derivatives have numerators slope, curvature
and jerk over r⁴, r⁵ and r⁶ respectively. Energy e also denotes a square.
Use a common multiplier r(r−3m) when comparing circular states. -/

def cube (r : Int) := r*sq r

def pot (m r l : Int) := lapse m r*(sq r + l)

def radial (m r e l : Int) := e*cube r - pot m r l

def slope (m r l : Int) := 2*(m*sq r - (r - 3*m)*l)

def curvature (m r l : Int) := -4*m*sq r + 6*(r - 4*m)*l

def jerk (m r l : Int) := 12*m*sq r - 24*(r - 5*m)*l

def lnum (m r : Int) := m*sq r

def lden (m r : Int) := r - 3*m

def enum (m r : Int) := sq (lapse m r)

def eden (m r : Int) := r*lden m r

def stable (m r : Int) := 2*m*(r - 6*m)

theorem potential_expansion (m r l : Int) :
    pot m r l = cube r - 2*m*sq r + l*r - 2*m*l :=
  poly_eq_of_norm (values [m, r, l])
    ((var 1 - 2*var 0)*(var 1*var 1 + var 2))
    (var 1*(var 1*var 1) - 2*var 0*(var 1*var 1) + var 2*var 1 - 2*var 0*var 2) rfl

theorem potential_horizon (m l : Int) :
    pot m (2*m) l = 0 :=
  poly_eq_of_norm (values [m, l])
    (((2*var 0) - 2*var 0)*((2*var 0)*(2*var 0) + var 1))
    (0) rfl

theorem radial_infall (m r : Int) :
    radial m r 1 0 = 2*m*sq r :=
  poly_eq_of_norm (values [m, r])
    (1*(var 1*(var 1*var 1)) - (var 1 - 2*var 0)*(var 1*var 1 + 0))
    (2*var 0*(var 1*var 1)) rfl

theorem radial_homothety (k m r e l : Int) :
    radial (k*m) (k*r) e (sq k*l) = cube k*radial m r e l :=
  poly_eq_of_norm (values [k, m, r, e, l])
    (var 3*((var 0*var 2)*((var 0*var 2)*(var 0*var 2))) - ((var 0*var 2) - 2*(var 0*var 1))*((var
      0*var 2)*(var 0*var 2) + (var 0*var 0*var 4)))
    (var 0*(var 0*var 0)*(var 3*(var 2*(var 2*var 2)) - (var 2 - 2*var 1)*(var 2*var 2 + var 4))) rfl

theorem turning_point_split (m x e l r : Int) :
    radial m x e l - radial m r e l = (x - r)*((e - 1)*(sq x + x*r + sq r) + 2*m*(x + r) - l) :=
  poly_eq_of_norm (values [m, x, e, l, r])
    (var 2*(var 1*(var 1*var 1)) - (var 1 - 2*var 0)*(var 1*var 1 + var 3) - (var 2*(var 4*(var 4*var
      4)) - (var 4 - 2*var 0)*(var 4*var 4 + var 3)))
    ((var 1 - var 4)*((var 2 - 1)*(var 1*var 1 + var 1*var 4 + var 4*var 4) + 2*var 0*(var 1 + var 4) -
      var 3)) rfl

theorem slope_quotient (r m l : Int) :
    r*(3*sq r - 4*m*r + l) - 3*pot m r l = slope m r l :=
  poly_eq_of_norm (values [r, m, l])
    (var 0*(3*(var 0*var 0) - 4*var 1*var 0 + var 2) - 3*((var 0 - 2*var 1)*(var 0*var 0 + var 2)))
    (2*(var 1*(var 0*var 0) - (var 0 - 3*var 1)*var 2)) rfl

theorem curvature_quotient (r m l : Int) :
    r*(4*m*r - 2*l) - 4*slope m r l = curvature m r l :=
  poly_eq_of_norm (values [r, m, l])
    (var 0*(4*var 1*var 0 - 2*var 2) - 4*(2*(var 1*(var 0*var 0) - (var 0 - 3*var 1)*var 2)))
    (-4*var 1*(var 0*var 0) + 6*(var 0 - 4*var 1)*var 2) rfl

theorem jerk_quotient (r m l : Int) :
    r*(-8*m*r + 6*l) - 5*curvature m r l = jerk m r l :=
  poly_eq_of_norm (values [r, m, l])
    (var 0*(-8*var 1*var 0 + 6*var 2) - 5*(-4*var 1*(var 0*var 0) + 6*(var 0 - 4*var 1)*var 2))
    (12*var 1*(var 0*var 0) - 24*(var 0 - 5*var 1)*var 2) rfl

theorem potential_secant (m x l r : Int) :
    pot m x l*cube r - pot m r l*cube x = (x - r)*(2*m*sq x*sq r - l*x*r*(x + r) + 2*m*l*(sq x + x*r +
      sq r)) :=
  poly_eq_of_norm (values [m, x, l, r])
    ((var 1 - 2*var 0)*(var 1*var 1 + var 2)*(var 3*(var 3*var 3)) - (var 3 - 2*var 0)*(var 3*var 3 +
      var 2)*(var 1*(var 1*var 1)))
    ((var 1 - var 3)*(2*var 0*(var 1*var 1)*(var 3*var 3) - var 2*var 1*var 3*(var 1 + var 3) + 2*var
      0*var 2*(var 1*var 1 + var 1*var 3 + var 3*var 3))) rfl

theorem slope_at_light_ring (m l : Int) :
    slope m (3*m) l = 18*cube m :=
  poly_eq_of_norm (values [m, l])
    (2*(var 0*((3*var 0)*(3*var 0)) - ((3*var 0) - 3*var 0)*var 1))
    (18*(var 0*(var 0*var 0))) rfl

theorem slope_stationary (m r l : Int) :
    slope m r l = 2*(lnum m r - lden m r*l) :=
  poly_eq_of_norm (values [m, r, l])
    (2*(var 0*(var 1*var 1) - (var 1 - 3*var 0)*var 2))
    (2*(var 0*(var 1*var 1) - (var 1 - 3*var 0)*var 2)) rfl

theorem circular_eliminate (m r e l : Int) :
    lden m r*radial m r e l = sq r*(eden m r*e - enum m r) + lapse m r*(lnum m r - lden m r*l) :=
  poly_eq_of_norm (values [m, r, e, l])
    ((var 1 - 3*var 0)*(var 2*(var 1*(var 1*var 1)) - (var 1 - 2*var 0)*(var 1*var 1 + var 3)))
    (var 1*var 1*(var 1*(var 1 - 3*var 0)*var 2 - (var 1 - 2*var 0)*(var 1 - 2*var 0)) + (var 1 - 2*var
      0)*(var 0*(var 1*var 1) - (var 1 - 3*var 0)*var 3)) rfl

theorem circular_curvature (m r l : Int) :
    lden m r*curvature m r l = sq r*stable m r + 6*(r - 4*m)*(lden m r*l - lnum m r) :=
  poly_eq_of_norm (values [m, r, l])
    ((var 1 - 3*var 0)*(-4*var 0*(var 1*var 1) + 6*(var 1 - 4*var 0)*var 2))
    (var 1*var 1*(2*var 0*(var 1 - 6*var 0)) + 6*(var 1 - 4*var 0)*((var 1 - 3*var 0)*var 2 - var
      0*(var 1*var 1))) rfl

theorem stationary_discriminant (m r l : Int) :
    sq (2*m*r - l) - l*(l - 12*sq m) = 2*m*slope m r l :=
  poly_eq_of_norm (values [m, r, l])
    ((2*var 0*var 1 - var 2)*(2*var 0*var 1 - var 2) - var 2*(var 2 - 12*(var 0*var 0)))
    (2*var 0*(2*(var 0*(var 1*var 1) - (var 1 - 3*var 0)*var 2))) rfl

theorem stationary_branch (m x l r : Int) :
    slope m x l - slope m r l = 2*(x - r)*(m*(x + r) - l) :=
  poly_eq_of_norm (values [m, x, l, r])
    (2*(var 0*(var 1*var 1) - (var 1 - 3*var 0)*var 2) - 2*(var 0*(var 3*var 3) - (var 3 - 3*var 0)*var
      2))
    (2*(var 1 - var 3)*(var 0*(var 1 + var 3) - var 2)) rfl

theorem extremum_coalescence (m r : Int) :
    slope m r (12*sq m) = 2*m*sq (r - 6*m) :=
  poly_eq_of_norm (values [m, r])
    (2*(var 0*(var 1*var 1) - (var 1 - 3*var 0)*(12*(var 0*var 0))))
    (2*var 0*((var 1 - 6*var 0)*(var 1 - 6*var 0))) rfl

theorem isco_slope (m : Int) :
    slope m (6*m) (12*sq m) = 0 :=
  poly_eq_of_norm (values [m])
    (2*(var 0*((6*var 0)*(6*var 0)) - ((6*var 0) - 3*var 0)*(12*(var 0*var 0))))
    (0) rfl

theorem isco_inflection (m : Int) :
    curvature m (6*m) (12*sq m) = 0 :=
  poly_eq_of_norm (values [m])
    (-4*var 0*((6*var 0)*(6*var 0)) + 6*((6*var 0) - 4*var 0)*(12*(var 0*var 0)))
    (0) rfl

theorem isco_cubic (m : Int) :
    jerk m (6*m) (12*sq m) = 144*cube m :=
  poly_eq_of_norm (values [m])
    (12*var 0*((6*var 0)*(6*var 0)) - 24*((6*var 0) - 5*var 0)*(12*(var 0*var 0)))
    (144*(var 0*(var 0*var 0))) rfl

theorem isco_energy (m : Int) :
    9*enum m (6*m) = 8*eden m (6*m) :=
  poly_eq_of_norm (values [m])
    (9*(((6*var 0) - 2*var 0)*((6*var 0) - 2*var 0)))
    (8*((6*var 0)*((6*var 0) - 3*var 0))) rfl

theorem isco_momentum (m : Int) :
    lnum m (6*m) = 12*sq m*lden m (6*m) :=
  poly_eq_of_norm (values [m])
    (var 0*((6*var 0)*(6*var 0)))
    (12*(var 0*var 0)*((6*var 0) - 3*var 0)) rfl

theorem isco_radial (r m : Int) :
    8*cube r - 9*pot m r (12*sq m) = -cube (r - 6*m) :=
  poly_eq_of_norm (values [r, m])
    (8*(var 0*(var 0*var 0)) - 9*((var 0 - 2*var 1)*(var 0*var 0 + (12*(var 1*var 1)))))
    (-((var 0 - 6*var 1)*((var 0 - 6*var 1)*(var 0 - 6*var 1)))) rfl

theorem isco_energy_gap (m r : Int) :
    9*enum m r - 8*eden m r = sq (r - 6*m) :=
  poly_eq_of_norm (values [m, r])
    (9*((var 1 - 2*var 0)*(var 1 - 2*var 0)) - 8*(var 1*(var 1 - 3*var 0)))
    ((var 1 - 6*var 0)*(var 1 - 6*var 0)) rfl

theorem isco_angular_gap (m r : Int) :
    lnum m r - 12*sq m*lden m r = m*sq (r - 6*m) :=
  poly_eq_of_norm (values [m, r])
    (var 0*(var 1*var 1) - 12*(var 0*var 0)*(var 1 - 3*var 0))
    (var 0*((var 1 - 6*var 0)*(var 1 - 6*var 0))) rfl

theorem mbco_energy (m : Int) :
    enum m (4*m) = eden m (4*m) :=
  poly_eq_of_norm (values [m])
    (((4*var 0) - 2*var 0)*((4*var 0) - 2*var 0))
    ((4*var 0)*((4*var 0) - 3*var 0)) rfl

theorem mbco_momentum (m : Int) :
    lnum m (4*m) = 16*sq m*lden m (4*m) :=
  poly_eq_of_norm (values [m])
    (var 0*((4*var 0)*(4*var 0)))
    (16*(var 0*var 0)*((4*var 0) - 3*var 0)) rfl

theorem mbco_curvature (m : Int) :
    curvature m (4*m) (16*sq m) = -64*cube m :=
  poly_eq_of_norm (values [m])
    (-4*var 0*((4*var 0)*(4*var 0)) + 6*((4*var 0) - 4*var 0)*(16*(var 0*var 0)))
    (-64*(var 0*(var 0*var 0))) rfl

theorem mbco_radial (m r : Int) :
    radial m r 1 (16*sq m) = 2*m*sq (r - 4*m) :=
  poly_eq_of_norm (values [m, r])
    (1*(var 1*(var 1*var 1)) - (var 1 - 2*var 0)*(var 1*var 1 + (16*(var 0*var 0))))
    (2*var 0*((var 1 - 4*var 0)*(var 1 - 4*var 0))) rfl

theorem mbco_angular_gap (m r : Int) :
    lnum m r - 16*sq m*lden m r = m*(r - 4*m)*(r - 12*m) :=
  poly_eq_of_norm (values [m, r])
    (var 0*(var 1*var 1) - 16*(var 0*var 0)*(var 1 - 3*var 0))
    (var 0*(var 1 - 4*var 0)*(var 1 - 12*var 0)) rfl

theorem binding_energy (m r : Int) :
    eden m r - enum m r = m*(r - 4*m) :=
  poly_eq_of_norm (values [m, r])
    (var 1*(var 1 - 3*var 0) - (var 1 - 2*var 0)*(var 1 - 2*var 0))
    (var 0*(var 1 - 4*var 0)) rfl

theorem newton_momentum (m r : Int) :
    lnum m r - m*r*lden m r = 3*sq m*r :=
  poly_eq_of_norm (values [m, r])
    (var 0*(var 1*var 1) - var 0*var 1*(var 1 - 3*var 0))
    (3*(var 0*var 0)*var 1) rfl

theorem newton_binding (r m : Int) :
    r*(eden m r - enum m r) - m*eden m r = -sq m*r :=
  poly_eq_of_norm (values [r, m])
    (var 0*(var 0*(var 0 - 3*var 1) - (var 0 - 2*var 1)*(var 0 - 2*var 1)) - var 1*(var 0*(var 0 -
      3*var 1)))
    (-(var 1*var 1)*var 0) rfl

theorem four_velocity (r m : Int) :
    sq r*lden m r - lapse m r*sq r + lnum m r = 0 :=
  poly_eq_of_norm (values [r, m])
    (var 0*var 0*(var 0 - 3*var 1) - (var 0 - 2*var 1)*(var 0*var 0) + var 1*(var 0*var 0))
    (0) rfl

/-- Substituting the two circular fractions in Ω² = (r−2m)² L²/(E² r⁶) gives m/r³. -/
theorem kepler_ratio (m r : Int) :
    sq (lapse m r)*lnum m r*eden m r = m*r*enum m r*lden m r*r*r :=
  poly_eq_of_norm (values [m, r])
    ((var 1 - 2*var 0)*(var 1 - 2*var 0)*(var 0*(var 1*var 1))*(var 1*(var 1 - 3*var 0)))
    (var 0*var 1*((var 1 - 2*var 0)*(var 1 - 2*var 0))*(var 1 - 3*var 0)*var 1*var 1) rfl

theorem angular_secant (m x r : Int) :
    lnum m x*lden m r - lnum m r*lden m x = m*(x - r)*(x*r - 3*m*(x + r)) :=
  poly_eq_of_norm (values [m, x, r])
    (var 0*(var 1*var 1)*(var 2 - 3*var 0) - var 0*(var 2*var 2)*(var 1 - 3*var 0))
    (var 0*(var 1 - var 2)*(var 1*var 2 - 3*var 0*(var 1 + var 2))) rfl

theorem energy_secant (m x r : Int) :
    enum m x*eden m r - enum m r*eden m x = m*(x - r)*(x*r - 4*m*(x + r) + 12*sq m) :=
  poly_eq_of_norm (values [m, x, r])
    ((var 1 - 2*var 0)*(var 1 - 2*var 0)*(var 2*(var 2 - 3*var 0)) - (var 2 - 2*var 0)*(var 2 - 2*var
      0)*(var 1*(var 1 - 3*var 0)))
    (var 0*(var 1 - var 2)*(var 1*var 2 - 4*var 0*(var 1 + var 2) + 12*(var 0*var 0))) rfl

theorem circular_radial_root (m r x : Int) :
    enum m r*cube x - lapse m x*(sq x*eden m r + r*lnum m r) = m*sq (x - r)*((4*m - r)*x + 2*m*r) :=
  poly_eq_of_norm (values [m, r, x])
    ((var 1 - 2*var 0)*(var 1 - 2*var 0)*(var 2*(var 2*var 2)) - (var 2 - 2*var 0)*(var 2*var 2*(var
      1*(var 1 - 3*var 0)) + var 1*(var 0*(var 1*var 1))))
    (var 0*((var 2 - var 1)*(var 2 - var 1))*((4*var 0 - var 1)*var 2 + 2*var 0*var 1)) rfl

theorem circular_momentum {m r l : Int} (h : slope m r l = 0) :
    (r-3*m)*l = m*sq r := by
  rw [slope_stationary] at h
  exact (isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (k := 2) (by decide)
    (h.trans (imul_zero _).symm))).symm

theorem circular_energy {m r l e : Int} (hr : r ≠ 0) (h : slope m r l = 0)
    (turn : radial m r e l = 0) : r*(r-3*m)*e = sq (r-2*m) := by
  have u : lden m r*l = lnum m r := circular_momentum h
  have a := circular_eliminate m r e l
  rw [turn, imul_zero, u, isub_self, imul_zero, iadd_zero] at a
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af (pos_ne (isq_pos_of_ne_zero_af hr))
    (a.symm.trans (imul_zero _).symm))

theorem circular_converse {m r l e : Int} (d : lden m r ≠ 0) (u : lden m r*l = lnum m r)
    (v : eden m r*e = enum m r) : slope m r l = 0 ∧ radial m r e l = 0 := by
  constructor
  · rw [slope_stationary, u, isub_self, imul_zero]
  · apply imul_cancel_ne_zero_af d
    rw [circular_eliminate, u, v, isub_self, isub_self, imul_zero, imul_zero, imul_zero, iadd_zero]

theorem curvature_at_orbit {m r l : Int} (h : slope m r l = 0) :
    lden m r*curvature m r l = sq r*stable m r := by
  have u : lden m r*l = lnum m r := circular_momentum h
  rw [circular_curvature, u, isub_self, imul_zero, iadd_zero]

theorem angular_floor {m r : Int} (hm : 0 ≤ m) :
    12*sq m*lden m r ≤ lnum m r := by
  apply ile_of_sub_nonneg
  rw [isco_angular_gap]
  exact imul_nonneg_af hm (isq_nonneg_af _)

theorem energy_floor (m r : Int) : 8*eden m r ≤ 9*enum m r := by
  apply ile_of_sub_nonneg
  rw [isco_energy_gap]
  exact isq_nonneg_af _

theorem energy_unique_min {m r : Int} (h : r ≠ 6*m) : 8*eden m r < 9*enum m r := by
  apply lt_of_gap
  rw [isco_energy_gap]
  exact isq_pos_of_ne_zero_af (fun e => h (isub_eq_zero_iff.mp e))

theorem bound_orbit {m r : Int} (hm : 0 < m) (h : 4*m < r) : enum m r < eden m r := by
  apply lt_of_gap
  rw [binding_energy]
  exact imul_pos_af hm (gap_pos h)

theorem unbound_orbit {m r : Int} (hm : 0 < m) (h : r < 4*m) : eden m r < enum m r := by
  apply lt_of_gap
  have a := imul_pos_af hm (gap_pos h)
  rw [imul_sub] at a
  have d : enum m r - eden m r = m*(4*m) - m*r :=
    poly_eq_of_norm (values [m,r])
      ((var 1-2*var 0)*(var 1-2*var 0)-var 1*(var 1-3*var 0))
      (var 0*(4*var 0)-var 0*var 1) rfl
  rw [d]
  exact a

theorem orbit_mass_pos {m r : Int} (lo : 3*m < r) (hi : r < 6*m) :
    0 < m := by
  have p := ilt_add_pos_nonneg (gap_pos lo) (pos_nonneg (gap_pos hi))
  have d : r - 3*m + (6*m-r) = 3*m :=
    poly_eq_of_norm (values [m,r]) (var 1-3*var 0+(6*var 0-var 1)) (3*var 0) rfl
  rw [d] at p
  apply unscale_lt (a := 3) (by decide)
  rw [imul_zero]
  exact p

/-- The open interval already forces positive mass. -/
theorem sub_isco {m r : Int} (lo : 3*m < r) (hi : r < 6*m) :
    2*m*(r-6*m) < 0 := by
  have hm := orbit_mass_pos lo hi
  have e := scale_lt (imul_pos_af (a := 2) (by decide) hm) hi
  apply lt_of_gap
  rw [imul_sub, Int.sub_eq_add_neg, izero_add, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  exact gap_pos e

theorem circular_instability {m r l : Int} (lo : 3*m < r) (hi : r < 6*m) (h : slope m r l = 0) :
    curvature m r l < 0 := by
  have pr : 0 < r := by
    have q := orbit_mass_pos lo hi
    have f := ilt_add_pos_nonneg (imul_pos_af (a := 3) (by decide) q) (pos_nonneg (gap_pos lo))
    rw [Int.sub_eq_add_neg, iadd_comm r, ← iadd_assoc, iadd_neg_right, izero_add] at f
    exact f
  have pd : 0 < lden m r := gap_pos lo
  apply unscale_lt pd
  rw [curvature_at_orbit h, imul_zero]
  have q := scale_lt (isq_pos_of_ne_zero_af (pos_ne pr)) (sub_isco lo hi)
  rw [imul_zero] at q
  exact q

theorem circular_stability {m r l : Int} (hm : 0 < m) (hi : 6*m < r) (h : slope m r l = 0) :
    0 < curvature m r l := by
  have a := imul_pos_af (a := 3) (by decide) hm
  have b := gap_pos hi
  have pd : 0 < lden m r := by
    have d : lden m r = 3*m+(r-6*m) :=
      poly_eq_of_norm (values [m,r]) (var 1-3*var 0) (3*var 0+(var 1-6*var 0)) rfl
    rw [d]
    exact ilt_add_pos_nonneg a (pos_nonneg b)
  have pr : 0 < r := by
    have f := ilt_add_pos_nonneg (imul_pos_af (a := 6) (by decide) hm) (pos_nonneg b)
    rw [Int.sub_eq_add_neg, iadd_comm r, ← iadd_assoc, iadd_neg_right, izero_add] at f
    exact f
  apply unscale_lt pd
  rw [imul_zero, curvature_at_orbit h]
  exact imul_pos_af (isq_pos_of_ne_zero_af (pos_ne pr))
    (imul_pos_af (imul_pos_af (a := 2) (by decide) hm) b)

/-! ## Null radial potential and capture

B is squared impact parameter. At a turning point B = r³/(r−2m).
The cubic below compares the turning condition to the incoming energy. -/

def light (m r B : Int) := cube r - B*lapse m r

def critical (m : Int) := 27*sq m

theorem light_slope (r m : Int) :
    3*sq r*lapse m r - cube r = 2*sq r*(r - 3*m) :=
  poly_eq_of_norm (values [r, m])
    (3*(var 0*var 0)*(var 0 - 2*var 1) - var 0*(var 0*var 0))
    (2*(var 0*var 0)*(var 0 - 3*var 1)) rfl

theorem photon_sphere (m : Int) :
    light m (3*m) (critical m) = 0 :=
  poly_eq_of_norm (values [m])
    ((3*var 0)*((3*var 0)*(3*var 0)) - (27*(var 0*var 0))*((3*var 0) - 2*var 0))
    (0) rfl

theorem capture_boundary (m r : Int) :
    light m r (critical m) = sq (r - 3*m)*(r + 6*m) :=
  poly_eq_of_norm (values [m, r])
    (var 1*(var 1*var 1) - (27*(var 0*var 0))*(var 1 - 2*var 0))
    ((var 1 - 3*var 0)*(var 1 - 3*var 0)*(var 1 + 6*var 0)) rfl

theorem light_gap_sum (m r B : Int) :
    light m r B = light m r (critical m) + (critical m - B)*lapse m r :=
  poly_eq_of_norm (values [m, r, B])
    (var 1*(var 1*var 1) - var 2*(var 1 - 2*var 0))
    (var 1*(var 1*var 1) - (27*(var 0*var 0))*(var 1 - 2*var 0) + (27*(var 0*var 0) - var 2)*(var 1 -
      2*var 0)) rfl

theorem sphere_barrier (m B : Int) :
    light m (3*m) B = m*(critical m - B) :=
  poly_eq_of_norm (values [m, B])
    ((3*var 0)*((3*var 0)*(3*var 0)) - var 1*((3*var 0) - 2*var 0))
    (var 0*(27*(var 0*var 0) - var 1)) rfl

theorem sphere_double_root (m : Int) :
    3*sq (3*m) - critical m = 0 :=
  poly_eq_of_norm (values [m])
    (3*((3*var 0)*(3*var 0)) - 27*(var 0*var 0))
    (0) rfl

/-- For the null potential (r−2m)/r³ the second derivative has denominator r⁵. -/
def photonCurvature (m r : Int) := -2*r + 8*(r-3*m)

theorem sphere_curvature {m : Int} (h : 0 < m) : photonCurvature m (3*m) < 0 := by
  have e : photonCurvature m (3*m) = -(6*m) :=
    poly_eq_of_norm (values [m])
      (-2*(3*var 0) + 8*(3*var 0 - 3*var 0)) (-(6*var 0)) rfl
  apply lt_of_gap
  rw [e, Int.sub_eq_add_neg, izero_add, ineg_neg]
  exact imul_pos_af (by decide) h

theorem light_horizon (m B : Int) :
    light m (2*m) B = 8*cube m :=
  poly_eq_of_norm (values [m, B])
    ((2*var 0)*((2*var 0)*(2*var 0)) - var 1*((2*var 0) - 2*var 0))
    (8*(var 0*(var 0*var 0))) rfl

theorem light_scaling (k m r B : Int) :
    light (k*m) (k*r) (sq k*B) = cube k*light m r B :=
  poly_eq_of_norm (values [k, m, r, B])
    ((var 0*var 2)*((var 0*var 2)*(var 0*var 2)) - (var 0*var 0*var 3)*((var 0*var 2) - 2*(var 0*var
      1)))
    (var 0*(var 0*var 0)*(var 2*(var 2*var 2) - var 3*(var 2 - 2*var 1))) rfl

theorem light_secant (m x B r : Int) :
    light m x B - light m r B = (x - r)*(sq x + x*r + sq r - B) :=
  poly_eq_of_norm (values [m, x, B, r])
    (var 1*(var 1*var 1) - var 2*(var 1 - 2*var 0) - (var 3*(var 3*var 3) - var 2*(var 3 - 2*var 0)))
    ((var 1 - var 3)*(var 1*var 1 + var 1*var 3 + var 3*var 3 - var 2)) rfl

theorem light_discriminant (B m : Int) :
    4*cube B - 27*sq (2*m*B) = 4*sq B*(B - critical m) :=
  poly_eq_of_norm (values [B, m])
    (4*(var 0*(var 0*var 0)) - 27*((2*var 1*var 0)*(2*var 1*var 0)))
    (4*(var 0*var 0)*(var 0 - 27*(var 1*var 1))) rfl

theorem null_inverse (u m v : Int) :
    sq u - 2*m*cube u - sq v + 2*m*cube v = (u - v)*(u + v - 2*m*(sq u + u*v + sq v)) :=
  poly_eq_of_norm (values [u, m, v])
    (var 0*var 0 - 2*var 1*(var 0*(var 0*var 0)) - var 2*var 2 + 2*var 1*(var 2*(var 2*var 2)))
    ((var 0 - var 2)*(var 0 + var 2 - 2*var 1*(var 0*var 0 + var 0*var 2 + var 2*var 2))) rfl

theorem null_inverse_peak (m u : Int) :
    1 - critical m*(sq u - 2*m*cube u) = sq (1 - 3*m*u)*(1 + 6*m*u) :=
  poly_eq_of_norm (values [m, u])
    (1 - 27*(var 0*var 0)*(var 1*var 1 - 2*var 0*(var 1*(var 1*var 1))))
    ((1 - 3*var 0*var 1)*(1 - 3*var 0*var 1)*(1 + 6*var 0*var 1)) rfl

theorem light_impact_secant (x m r : Int) :
    cube x*lapse m r - cube r*lapse m x = (x - r)*(x*r*(x + r) - 2*m*(sq x + x*r + sq r)) :=
  poly_eq_of_norm (values [x, m, r])
    (var 0*(var 0*var 0)*(var 2 - 2*var 1) - var 2*(var 2*var 2)*(var 0 - 2*var 1))
    ((var 0 - var 2)*(var 0*var 2*(var 0 + var 2) - 2*var 1*(var 0*var 0 + var 0*var 2 + var 2*var 2)))
      rfl

theorem critical_minimum {m r : Int} (hm : 0 ≤ m) (hr : 0 ≤ r) : critical m*lapse m r ≤ cube r := by
  apply ile_of_sub_nonneg
  change 0 ≤ light m r (critical m)
  rw [capture_boundary]
  exact imul_nonneg_af (isq_nonneg_af _)
    (ile_add_nonneg hr (imul_nonneg_af (a := 6) (by decide) hm))

theorem photon_capture {m r B : Int} (hm : 0 ≤ m) (hr : 2*m < r) (h : B < critical m) :
    0 < light m r B := by
  have p := ile_add_nonneg (imul_nonneg_af (a := 2) (by decide) hm) (pos_nonneg (gap_pos hr))
  rw [Int.sub_eq_add_neg, iadd_comm r, ← iadd_assoc, iadd_neg_right, izero_add] at p
  have t := light_gap_sum m r B
  rw [t]
  exact ilt_add_nonneg_pos (isub_nonneg_of_le (critical_minimum hm p))
    (imul_pos_af (gap_pos h) (gap_pos hr))

theorem photon_barrier {m B : Int} (hm : 0 < m) (h : critical m < B) : light m (3*m) B < 0 := by
  rw [sphere_barrier]
  have q := scale_lt hm h
  rw [imul_sub]
  apply lt_of_gap
  rw [Int.sub_eq_add_neg, izero_add, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  exact gap_pos q

/-! ## Bound orbits in reciprocal radius u

The Binet polynomial is the squared radial velocity for unit mass.
For turning points a and b, the third root satisfies 2m(a+b+c)=1. -/

def binet (m u e l : Int) := e - (1 - 2*m*u)*(1 + l*sq u)

theorem binet_radial (r m u e l : Int) :
    cube r*binet m u e l - radial m r e l = (r*u - 1)*(2*m*sq r + l*(2*m*(sq (r*u) + r*u + 1) - r*(r*u
      + 1))) :=
  poly_eq_of_norm (values [r, m, u, e, l])
    (var 0*(var 0*var 0)*(var 3 - (1 - 2*var 1*var 2)*(1 + var 4*(var 2*var 2))) - (var 3*(var 0*(var
      0*var 0)) - (var 0 - 2*var 1)*(var 0*var 0 + var 4)))
    ((var 0*var 2 - 1)*(2*var 1*(var 0*var 0) + var 4*(2*var 1*((var 0*var 2)*(var 0*var 2) + var 0*var
      2 + 1) - var 0*(var 0*var 2 + 1)))) rfl

theorem binet_apsides (m a e l b : Int) :
    binet m a e l - binet m b e l = (a - b)*(2*m - l*(a + b) + 2*m*l*(sq a + a*b + sq b)) :=
  poly_eq_of_norm (values [m, a, e, l, b])
    (var 2 - (1 - 2*var 0*var 1)*(1 + var 3*(var 1*var 1)) - (var 2 - (1 - 2*var 0*var 4)*(1 + var
      3*(var 4*var 4))))
    ((var 1 - var 4)*(2*var 0 - var 3*(var 1 + var 4) + 2*var 0*var 3*(var 1*var 1 + var 1*var 4 + var
      4*var 4))) rfl

theorem binet_secant (m l a b c : Int) :
    2*m - l*(a + b) + 2*m*l*(sq a + a*b + sq b) - (2*m - l*(a + c) + 2*m*l*(sq a + a*c + sq c)) = (b -
      c)*l*(2*m*(a + b + c) - 1) :=
  poly_eq_of_norm (values [m, l, a, b, c])
    (2*var 0 - var 1*(var 2 + var 3) + 2*var 0*var 1*(var 2*var 2 + var 2*var 3 + var 3*var 3) - (2*var
      0 - var 1*(var 2 + var 4) + 2*var 0*var 1*(var 2*var 2 + var 2*var 4 + var 4*var 4)))
    ((var 3 - var 4)*var 1*(2*var 0*(var 2 + var 3 + var 4) - 1)) rfl

theorem binet_circular (m l a : Int) :
    2*m - l*(a + a) + 2*m*l*(sq a + a*a + sq a) = 2*(m - l*a*(1 - 3*m*a)) :=
  poly_eq_of_norm (values [m, l, a])
    (2*var 0 - var 1*(var 2 + var 2) + 2*var 0*var 1*(var 2*var 2 + var 2*var 2 + var 2*var 2))
    (2*(var 0 - var 1*var 2*(1 - 3*var 0*var 2))) rfl

theorem binet_rest (m u : Int) :
    binet m u 1 (16*sq m) = 2*m*u*sq (1 - 4*m*u) :=
  poly_eq_of_norm (values [m, u])
    (1 - (1 - 2*var 0*var 1)*(1 + (16*(var 0*var 0))*(var 1*var 1)))
    (2*var 0*var 1*((1 - 4*var 0*var 1)*(1 - 4*var 0*var 1))) rfl

theorem binet_isco (m u : Int) :
    8 - 9*(1 - 2*m*u)*(1 + 12*sq m*sq u) = -cube (1 - 6*m*u) :=
  poly_eq_of_norm (values [m, u])
    (8 - 9*(1 - 2*var 0*var 1)*(1 + 12*(var 0*var 0)*(var 1*var 1)))
    (-((1 - 6*var 0*var 1)*((1 - 6*var 0*var 1)*(1 - 6*var 0*var 1)))) rfl

theorem apsides_mean (z : Int) :
    sq (1 + z) + (1 + z)*(1 - z) + sq (1 - z) = 3 + sq z :=
  poly_eq_of_norm (values [z])
    ((1 + var 0)*(1 + var 0) + (1 + var 0)*(1 - var 0) + (1 - var 0)*(1 - var 0))
    (3 + var 0*var 0) rfl

theorem eccentric_energy (p z : Int) :
    sq (p - 2) - 4*sq z = (p - 2 - 2*z)*(p - 2 + 2*z) :=
  poly_eq_of_norm (values [p, z])
    ((var 0 - 2)*(var 0 - 2) - 4*(var 1*var 1))
    ((var 0 - 2 - 2*var 1)*(var 0 - 2 + 2*var 1)) rfl

theorem eccentric_binding (p z : Int) :
    p*(p - 3 - sq z) - (sq (p - 2) - 4*sq z) = (1 - sq z)*(p - 4) :=
  poly_eq_of_norm (values [p, z])
    (var 0*(var 0 - 3 - var 1*var 1) - ((var 0 - 2)*(var 0 - 2) - 4*(var 1*var 1)))
    ((1 - var 1*var 1)*(var 0 - 4)) rfl

theorem eccentric_separatrix (p z : Int) :
    p - 2*(1 + z) - 2*(1 - z) - 2*(1 + z) = p - 6 - 2*z :=
  poly_eq_of_norm (values [p, z])
    (var 0 - 2*(1 + var 1) - 2*(1 - var 1) - 2*(1 + var 1))
    (var 0 - 6 - 2*var 1) rfl

theorem eccentric_turning (p z : Int) :
    sq (p - 2) - 4*sq z - (p - 2*(1 + z))*(p - 3 - sq z + sq (1 + z)) = 0 :=
  poly_eq_of_norm (values [p, z])
    ((var 0 - 2)*(var 0 - 2) - 4*(var 1*var 1) - (var 0 - 2*(1 + var 1))*(var 0 - 3 - var 1*var 1 + (1
      + var 1)*(1 + var 1)))
    (0) rfl

theorem eccentric_momentum (p z : Int) :
    sq p - 12*(p - 3 - sq z) = sq (p - 6) + 12*sq z :=
  poly_eq_of_norm (values [p, z])
    (var 0*var 0 - 12*(var 0 - 3 - var 1*var 1))
    ((var 0 - 6)*(var 0 - 6) + 12*(var 1*var 1)) rfl

theorem eccentric_isco_gap (p z : Int) :
    9*(sq (p - 2) - 4*sq z) - 8*p*(p - 3 - sq z) = sq (p - 6) + 4*sq z*(2*p - 9) :=
  poly_eq_of_norm (values [p, z])
    (9*((var 0 - 2)*(var 0 - 2) - 4*(var 1*var 1)) - 8*var 0*(var 0 - 3 - var 1*var 1))
    ((var 0 - 6)*(var 0 - 6) + 4*(var 1*var 1)*(2*var 0 - 9)) rfl

theorem third_root {m l a b c : Int} (d : b ≠ c) (hl : l ≠ 0)
    (u : 2*m-l*(a+b)+2*m*l*(sq a+a*b+sq b) = 0)
    (v : 2*m-l*(a+c)+2*m*l*(sq a+a*c+sq c) = 0) :
    2*m*(a+b+c) = 1 := by
  have t := binet_secant m l a b c
  rw [u, v, isub_self, imul_assoc (b-c)] at t
  have h := imul_cancel_ne_zero_af (fun z => d (isub_eq_zero_iff.mp z))
    (t.symm.trans (imul_zero _).symm)
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hl (h.trans (imul_zero _).symm))

end ExactCert6.Relativity
