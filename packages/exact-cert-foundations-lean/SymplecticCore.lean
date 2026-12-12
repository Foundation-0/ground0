-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Symplectic maps over the integers

A common denominator turns a rational map into an integer matrix. Its
determinant and the pullback of a quadratic form both pick up the square
of that denominator. Keeping that factor explicit lets us iterate the map
without choosing reduced fractions.

The arithmetic and polynomial normaliser below adapt the proofs in
`NedoCaelisPrecond` and `QhwCayleySchurZeroPi` in this repository.
-/

namespace ExactCert

/-! ## Integer arithmetic by differences of naturals -/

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

theorem iadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

theorem imul_four_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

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

theorem isub_self (x : Int) : x - x = 0 := iadd_neg_right x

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
  rw [izero_add, isub_eq, iadd_assoc, iadd_neg_left, iadd_zero] at t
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
    have r : a - b = -(b - a) := by rw [isub_eq, isub_eq, ineg_add, ineg_neg, iadd_comm]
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

namespace Symplectic

open PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

structure Vec where
  q : Int
  p : Int

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def plus (x y : Vec) : Vec := ⟨x.q + y.q, x.p + y.p⟩
def dot (x y : Vec) := x.q*y.q + x.p*y.p
def area (x y : Vec) := x.q*y.p - x.p*y.q
def act (s : Mat) (x : Vec) : Vec := ⟨s.a*x.q + s.b*x.p, s.c*x.q + s.d*x.p⟩
def tr (s : Mat) : Int := s.a + s.d
def det (s : Mat) : Int := s.a*s.d - s.b*s.c
def trans (s : Mat) : Mat := ⟨s.a, s.c, s.b, s.d⟩
def adj (s : Mat) : Mat := ⟨s.d, -s.b, -s.c, s.a⟩
def scale (r : Int) (s : Mat) : Mat := ⟨r*s.a, r*s.b, r*s.c, r*s.d⟩
def add (s t : Mat) : Mat := ⟨s.a+t.a, s.b+t.b, s.c+t.c, s.d+t.d⟩
def neg (s : Mat) : Mat := ⟨-s.a, -s.b, -s.c, -s.d⟩
def mul (s t : Mat) : Mat :=
  ⟨s.a*t.a + s.b*t.c, s.a*t.b + s.b*t.d, s.c*t.a + s.d*t.c, s.c*t.b + s.d*t.d⟩
def eye : Mat := ⟨1,0,0,1⟩
def zero : Mat := ⟨0,0,0,0⟩
def J : Mat := ⟨0,1,-1,0⟩
def Sp (s : Mat) := det s = 1

theorem vec_ext {x y : Vec} (a : x.q = y.q) (b : x.p = y.p) : x = y := by
  cases x; cases y; cases a; cases b; rfl

theorem mat_ext {s t : Mat} (a : s.a = t.a) (b : s.b = t.b)
    (c : s.c = t.c) (d : s.d = t.d) : s = t := by
  cases s; cases t; cases a; cases b; cases c; cases d; rfl

theorem dot_comm (x y : Vec) : dot x y = dot y x := by
  unfold dot; rw [imul_comm x.q, imul_comm x.p]

theorem dot_plus (x y z : Vec) : dot x (plus y z) = dot x y + dot x z := by
  change x.q * (y.q + z.q) + x.p * (y.p + z.p) = _
  rw [imul_add, imul_add, iadd_four_swap]; rfl

theorem dot_trans (s : Mat) (x y : Vec) : dot (act s x) y = dot x (act (trans s) y) :=
  poly_eq_of_norm (values [s.a,s.b,s.c,s.d,x.q,x.p,y.q,y.p])
    ((var 0 * var 4 + var 1 * var 5)*var 6 + (var 2 * var 4 + var 3 * var 5)*var 7)
    (var 4*(var 0 * var 6 + var 2 * var 7) + var 5*(var 1 * var 6 + var 3 * var 7)) rfl

theorem act_mul (s t : Mat) (x : Vec) : act (mul s t) x = act s (act t x) := by
  apply vec_ext <;> change (_ * _ + _ * _ : Int) = _ <;>
    simp only [act, mul, iadd_mul, imul_add, imul_assoc] <;> exact iadd_four_swap _ _ _ _

theorem act_add (s t : Mat) (x : Vec) : act (add s t) x = plus (act s x) (act t x) := by
  apply vec_ext <;> simp only [act, add, plus, iadd_mul] <;> exact iadd_four_swap _ _ _ _

theorem act_plus (s : Mat) (x y : Vec) : act s (plus x y) = plus (act s x) (act s y) := by
  apply vec_ext <;> simp only [act, plus, imul_add] <;> exact iadd_four_swap _ _ _ _

def e : Vec := ⟨1,0⟩
def f : Vec := ⟨0,1⟩

theorem act_ext {s t : Mat} (h : ∀ x, act s x = act t x) : s = t := by
  have a := h e
  have b := h f
  simp only [act, e, f, imul_zero, imul_one, iadd_zero, izero_add] at a b
  exact mat_ext (congrArg Vec.q a) (congrArg Vec.q b) (congrArg Vec.p a) (congrArg Vec.p b)

theorem mul_assoc (s t r : Mat) : mul (mul s t) r = mul s (mul t r) := by
  apply act_ext; intro x; rw [act_mul, act_mul, act_mul, act_mul]

theorem mul_eye (s : Mat) : mul s eye = s := by
  conv => lhs; simp only [mul, eye, imul_zero, imul_one, iadd_zero, izero_add]

theorem eye_mul (s : Mat) : mul eye s = s := by
  conv => lhs; simp only [mul, eye, izero_mul, ione_mul, iadd_zero, izero_add]

/-- Pulling the alternating form back by any matrix multiplies it by its determinant. -/
theorem area_transform (s : Mat) (x y : Vec) : area (act s x) (act s y) = det s * area x y :=
  poly_eq_of_norm (values [s.a,s.b,s.c,s.d,x.q,x.p,y.q,y.p])
    ((var 0*var 4 + var 1*var 5)*(var 2*var 6 + var 3*var 7) -
     (var 2*var 4 + var 3*var 5)*(var 0*var 6 + var 1*var 7))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem det_columns (s : Mat) : det s = area (act s e) (act s f) := by
  rw [area_transform]; exact (imul_one _).symm

theorem det_mul (s t : Mat) : det (mul s t) = det s * det t := by
  rw [det_columns, act_mul, act_mul, area_transform, ← det_columns]

theorem symplectic_mul {s t : Mat} (hs : Sp s) (ht : Sp t) : Sp (mul s t) := by
  unfold Sp at *; rw [det_mul, hs, ht]; rfl

theorem symplectic_transpose {s : Mat} (hs : Sp s) : Sp (trans s) := by
  change s.a*s.d - s.c*s.b = 1
  rw [imul_comm s.c]; exact hs

theorem symplectic_inverse {s : Mat} (hs : Sp s) : Sp (adj s) := by
  change s.d*s.a - -s.b * -s.c = 1
  rw [imul_comm s.d, ineg_mul, imul_neg, ineg_neg]; exact hs

theorem area_invariant {s : Mat} (hs : Sp s) (x y : Vec) :
    area (act s x) (act s y) = area x y := by
  rw [area_transform, show det s = 1 from hs, ione_mul]

theorem form_matrix (x y : Vec) : dot x (act J y) = area x y := by
  conv => lhs; simp only [dot, act, J, izero_mul, ione_mul, ineg_mul, imul_neg, izero_add, iadd_zero]
  rfl

theorem dot_ext {x y : Vec} (h : ∀ z, dot z x = dot z y) : x = y := by
  have a := h e
  have b := h f
  simp only [dot, e, f, izero_mul, ione_mul, iadd_zero, izero_add] at a b
  exact vec_ext a b

theorem symplectic_iff_det (s : Mat) : mul (mul (trans s) J) s = J ↔ det s = 1 := by
  constructor
  · intro h
    rw [det_columns, ← form_matrix, dot_trans, ← act_mul, ← act_mul, h]; rfl
  · intro h
    apply act_ext; intro x; apply dot_ext; intro y
    rw [act_mul, act_mul, ← dot_trans, form_matrix, form_matrix]
    exact area_invariant h y x

theorem adjugate_mul (s : Mat) : mul (adj s) s = scale (det s) eye := by
  apply mat_ext <;> simp only [mul, adj, scale, det, eye, imul_one, imul_zero, ineg_mul, isub_eq]
  · rw [imul_comm s.d]
  · rw [imul_comm s.d, iadd_neg_right]
  · rw [imul_comm s.c, iadd_neg_left]
  · rw [imul_comm s.c, iadd_comm]

theorem inverse_left {s : Mat} (hs : Sp s) : mul (adj s) s = eye := by
  rw [adjugate_mul, show det s = 1 from hs]; rfl

theorem inverse_right {s : Mat} (hs : Sp s) : mul s (adj s) = eye := by
  have h := inverse_left (symplectic_inverse hs)
  have inv : adj (adj s) = s := by conv => lhs; simp only [adj, ineg_neg]
  rw [inv] at h
  exact h

theorem trace_cyclic (s t : Mat) : tr (mul s t) = tr (mul t s) := by
  unfold tr
  simp only [mul]
  rw [imul_comm s.a, imul_comm s.b, imul_comm s.c, imul_comm s.d,
      iadd_comm (t.c*s.b) (t.d*s.d), iadd_comm (t.b*s.c) (t.d*s.d), iadd_four_swap,
      iadd_four_swap (t.a*s.a) (t.b*s.c), iadd_comm (t.c*s.b)]

theorem trace_conjugate {s : Mat} (hs : Sp s) (t : Mat) : tr (mul (mul s t) (adj s)) = tr t := by
  rw [trace_cyclic, ← mul_assoc, inverse_left hs, eye_mul]

theorem cayley_hamilton_general (s : Mat) :
    add (add (mul s s) (neg (scale (tr s) s))) (scale (det s) eye) = zero := by
  let v := values [s.a,s.b,s.c,s.d]
  let t := var 0 + var 3
  let d := var 0 * var 3 - var 1 * var 2
  apply mat_ext
  · exact poly_eq_of_norm v (var 0*var 0 + var 1*var 2 + -(t*var 0) + d*1) 0 rfl
  · exact poly_eq_of_norm v (var 0*var 1 + var 1*var 3 + -(t*var 1) + d*0) 0 rfl
  · exact poly_eq_of_norm v (var 2*var 0 + var 3*var 2 + -(t*var 2) + d*0) 0 rfl
  · exact poly_eq_of_norm v (var 2*var 1 + var 3*var 3 + -(t*var 3) + d*1) 0 rfl

theorem cayley_hamilton {s : Mat} (hs : Sp s) :
    add (add (mul s s) (neg (scale (tr s) s))) eye = zero := by
  have h := cayley_hamilton_general s
  rw [show det s = 1 from hs] at h
  exact h


/-! ## Two canonical pairs

The symplectic adjoint is `-J₄ Sᵀ J₄`. We prove the right inverse law from
the left one using a trace identity for self-adjoint block projections.
-/

structure Phase4 where
  q : Vec
  p : Vec

structure Block where
  a : Mat
  b : Mat
  c : Mat
  d : Mat

def eye4 : Block := ⟨eye,zero,zero,eye⟩
def J4 : Block := ⟨zero,eye,neg eye,zero⟩
def neg4 (s : Block) : Block := ⟨neg s.a, neg s.b, neg s.c, neg s.d⟩
def trans4 (s : Block) : Block := ⟨trans s.a, trans s.c, trans s.b, trans s.d⟩
def dual (s : Block) : Block := ⟨trans s.d, neg (trans s.b), neg (trans s.c), trans s.a⟩
def mul4 (s t : Block) : Block :=
  ⟨add (mul s.a t.a) (mul s.b t.c), add (mul s.a t.b) (mul s.b t.d),
   add (mul s.c t.a) (mul s.d t.c), add (mul s.c t.b) (mul s.d t.d)⟩
def act4 (s : Block) (x : Phase4) : Phase4 :=
  ⟨plus (act s.a x.q) (act s.b x.p), plus (act s.c x.q) (act s.d x.p)⟩
def bracket (x y : Phase4) := dot x.q y.p - dot x.p y.q
def Sp4 (s : Block) := mul4 (dual s) s = eye4

theorem J4_skew : trans4 J4 = neg4 J4 := rfl
theorem J4_square : mul4 J4 J4 = neg4 eye4 := rfl

theorem block_ext {s t : Block} (a : s.a = t.a) (b : s.b = t.b)
    (c : s.c = t.c) (d : s.d = t.d) : s = t := by
  cases s; cases t; cases a; cases b; cases c; cases d; rfl

theorem plus_swap (a b c d : Vec) :
    plus (plus a b) (plus c d) = plus (plus a c) (plus b d) :=
  vec_ext (iadd_four_swap _ _ _ _) (iadd_four_swap _ _ _ _)

theorem phase_ext {x y : Phase4} (a : x.q = y.q) (b : x.p = y.p) : x = y := by
  cases x; cases y; cases a; cases b; rfl

theorem act4_mul (s t : Block) (x : Phase4) :
    act4 (mul4 s t) x = act4 s (act4 t x) := by
  simp only [act4, mul4, act_add, act_mul, act_plus]
  exact phase_ext (plus_swap _ _ _ _) (plus_swap _ _ _ _)

theorem act4_ext {s t : Block} (h : ∀ x, act4 s x = act4 t x) : s = t := by
  have l (x : Vec) : (Phase4.mk (act s.a x) (act s.c x)) = ⟨act t.a x, act t.c x⟩ := by
    have e := h ⟨x, ⟨0,0⟩⟩
    simp only [act4, act, plus, imul_zero, iadd_zero] at e
    exact e
  have r (x : Vec) : (Phase4.mk (act s.b x) (act s.d x)) = ⟨act t.b x, act t.d x⟩ := by
    have e := h ⟨⟨0,0⟩, x⟩
    simp only [act4, act, plus, imul_zero, iadd_zero, izero_add] at e
    exact e
  exact block_ext (act_ext fun x => congrArg Phase4.q (l x))
    (act_ext fun x => congrArg Phase4.q (r x))
    (act_ext fun x => congrArg Phase4.p (l x))
    (act_ext fun x => congrArg Phase4.p (r x))

theorem act4_eye (x : Phase4) : act4 eye4 x = x := by
  conv => lhs; simp only [act4, eye4, act, plus, eye, zero, ione_mul, izero_mul, iadd_zero, izero_add]

theorem mul4_assoc (s t r : Block) : mul4 (mul4 s t) r = mul4 s (mul4 t r) := by
  apply act4_ext; intro x; rw [act4_mul, act4_mul, act4_mul, act4_mul]

theorem mul4_eye (s : Block) : mul4 s eye4 = s := by
  apply act4_ext; intro x; rw [act4_mul, act4_eye]

theorem eye4_mul (s : Block) : mul4 eye4 s = s := by
  apply act4_ext; intro x; rw [act4_mul, act4_eye]

theorem dual_dual (s : Block) : dual (dual s) = s := by
  conv => lhs; simp only [dual, neg, trans, ineg_neg]

theorem dot_neg_act (s : Mat) (x y : Vec) :
    dot x (act (neg s) y) = -dot x (act s y) := by
  conv => lhs; simp only [act, dot, neg, ineg_mul, imul_add, imul_neg]
  conv => rhs; simp only [act, dot, imul_add, ineg_add]

theorem dot_plus_left (x y z : Vec) : dot (plus x y) z = dot x z + dot y z := by
  rw [dot_comm, dot_plus, dot_comm z x, dot_comm z y]

theorem bracket_dual (s : Block) (x y : Phase4) :
    bracket (act4 s x) y = bracket x (act4 (dual s) y) := by
  simp only [act4, bracket, dual, dot_plus_left, dot_trans, dot_plus, dot_neg_act]
  exact poly_eq_of_norm (values [dot x.q (act (trans s.a) y.p), dot x.p (act (trans s.b) y.p),
      dot x.q (act (trans s.c) y.q), dot x.p (act (trans s.d) y.q)])
    (var 0 + var 1 - (var 2 + var 3)) (-var 2 + var 0 - (var 3 + -var 1)) rfl

theorem bracket_ext {x y : Phase4} (h : ∀ z, bracket z x = bracket z y) : x = y := by
  have a : x.q = y.q := by
    apply dot_ext; intro z
    have u := congrArg Neg.neg (h ⟨⟨0,0⟩,z⟩)
    simp only [bracket, dot, izero_mul, iadd_zero, isub_eq, izero_add, ineg_neg] at u
    exact u
  have b : x.p = y.p := by
    apply dot_ext; intro z
    have u := h ⟨z,⟨0,0⟩⟩
    simp only [bracket, dot, izero_mul, iadd_zero, isub_eq, ineg_zero] at u
    exact u
  exact phase_ext a b

theorem dual_mul (s t : Block) : dual (mul4 s t) = mul4 (dual t) (dual s) := by
  apply act4_ext; intro x; apply bracket_ext; intro y
  rw [← bracket_dual, act4_mul, bracket_dual s, bracket_dual t, act4_mul]

theorem symplectic4_mul {s t : Block} (hs : Sp4 s) (ht : Sp4 t) : Sp4 (mul4 s t) := by
  unfold Sp4 at *
  rw [dual_mul, mul4_assoc, ← mul4_assoc (dual s), hs, eye4_mul, ht]

theorem bracket_invariant {s : Block} (hs : Sp4 s) (x y : Phase4) :
    bracket (act4 s x) (act4 s y) = bracket x y := by
  unfold Sp4 at hs
  rw [bracket_dual, ← act4_mul, hs, act4_eye]

theorem symplectic4_iff_bracket (s : Block) :
    Sp4 s ↔ ∀ x y, bracket (act4 s x) (act4 s y) = bracket x y := by
  refine ⟨fun h => bracket_invariant h, ?_⟩
  intro h; apply act4_ext; intro y; apply bracket_ext; intro x
  rw [act4_eye, act4_mul, ← bracket_dual, h]

theorem symplectic4_iff_matrix (s : Block) :
    Sp4 s ↔ mul4 (mul4 (trans4 s) J4) s = J4 := by
  have eq : mul4 (trans4 s) J4 = mul4 J4 (dual s) := by
    conv => lhs; simp only [mul4, trans4, J4, neg, trans, mul, add, zero, eye,
      imul_neg, imul_zero, imul_one, ineg_zero, izero_add, iadd_zero]
    conv => rhs; simp only [mul4, dual, J4, neg, trans, mul, add, zero, eye,
      ineg_mul, izero_mul, ione_mul, ineg_zero, ineg_neg, izero_add, iadd_zero]
  rw [eq, mul4_assoc]
  constructor
  · intro h; unfold Sp4 at h; rw [h, mul4_eye]
  · intro h
    have u := congrArg (mul4 (neg4 J4)) h
    rw [← mul4_assoc, show mul4 (neg4 J4) J4 = eye4 from rfl, eye4_mul] at u
    exact u

theorem neg_fixed_zero {x : Int} (h : -x = x) : x = 0 := by
  apply imul_cancel_ne_zero_af (k := 2) (by intro e; cases e)
  rw [imul_zero, itwo_mul]
  exact (congrArg (fun t => x + t) h.symm).trans (iadd_neg_right x)

theorem skew_form {s : Mat} (h : neg (trans s) = s) : s = ⟨0, s.b, -s.b, 0⟩ :=
  mat_ext (neg_fixed_zero (congrArg Mat.a h)) rfl
    (congrArg Mat.c h).symm (neg_fixed_zero (congrArg Mat.d h))

theorem dual_trace (s : Block) : tr (mul4 s (dual s)).a = tr (mul4 (dual s) s).a := by
  have u (a b : Mat) : tr (mul a (neg (trans b))) = tr (mul (neg (trans a)) b) := by
    simp only [tr, mul, neg, trans, imul_neg, ineg_mul]
    exact iadd_four_swap _ _ _ _
  have v (a b : Mat) : tr (add a b) = tr a + tr b := iadd_four_swap _ _ _ _
  change tr (add (mul s.a (trans s.d)) (mul s.b (neg (trans s.c)))) =
    tr (add (mul (trans s.d) s.a) (mul (neg (trans s.b)) s.c))
  rw [v, v, u, trace_cyclic s.a]

/-- In dimension four a self-adjoint idempotent of full trace is the identity. -/
theorem full_projection {s : Block} (hd : dual s = s) (hp : mul4 s s = s) (ht : tr s.a = 2) :
    s = eye4 := by
  have b := skew_form (s := s.b) (congrArg Block.b hd)
  have c := skew_form (s := s.c) (congrArg Block.c hd)
  have d : s.d = trans s.a := (congrArg Block.d hd).symm
  let t := mul4 s s
  have hb : t.b.b = s.b.b := congrArg (fun m => m.b.b) hp
  have hc : t.c.b = s.c.b := congrArg (fun m => m.c.b) hp
  have u (x y z : Int) (e : x + z = 2) (f : x*y + y*z = y) : y = 0 := by
    rw [imul_comm y, ← iadd_mul, e, itwo_mul] at f
    exact iadd_left_cancel (f.trans (iadd_zero _).symm)
  have bz : s.b.b = 0 := by
    apply u s.a.a _ s.a.d ht
    unfold t mul4 at hb
    rw [b, d] at hb
    simp only [add, mul, trans, izero_mul, imul_zero, iadd_zero, izero_add] at hb
    exact hb
  have cz : s.c.b = 0 := by
    apply u s.a.a _ s.a.d ht
    unfold t mul4 at hc
    rw [c, d] at hc
    simp only [add, mul, trans, izero_mul, imul_zero, iadd_zero, izero_add] at hc
    rw [iadd_comm]; exact hc
  rw [bz] at b
  rw [cz] at c
  have ha : add (mul s.a s.a) (mul s.b s.c) = s.a := congrArg Block.a hp
  rw [b,c] at ha
  have ha' : mul s.a s.a = s.a := by
    change add (mul s.a s.a) zero = s.a at ha
    simp only [add, zero, iadd_zero] at ha
    exact ha
  have h : add (neg s.a) (scale (det s.a) eye) = zero := by
    have w := cayley_hamilton_general s.a
    rw [ha', ht] at w
    have p (a : Int) : a + -(2*a) = -a := by
      rw [itwo_mul, ineg_add, ← iadd_assoc, iadd_neg_right, izero_add]
    simp only [add, neg, scale, p] at w
    exact w
  have diag : s.a = scale (det s.a) eye := by
    have z (x y : Int) (e : -x + y = 0) : x = y := iadd_left_cancel ((iadd_neg_left x).trans e.symm)
    exact mat_ext (z _ _ (congrArg Mat.a h)) (z _ _ (congrArg Mat.b h))
      (z _ _ (congrArg Mat.c h)) (z _ _ (congrArg Mat.d h))
  have one : det s.a = 1 := by
    rw [diag] at ht
    simp only [tr, scale, eye, imul_one] at ht
    apply imul_cancel_ne_zero_af (k := 2) (by intro e; cases e)
    rw [imul_one, itwo_mul, ht]
  rw [one] at diag
  rw [diag] at d
  exact block_ext diag b c d

theorem symplectic4_inverse {s : Block} (hs : Sp4 s) : Sp4 (dual s) := by
  unfold Sp4 at *
  rw [dual_dual]
  apply full_projection
  · rw [dual_mul, dual_dual]
  · rw [mul4_assoc, ← mul4_assoc (dual s), hs, eye4_mul]
  · rw [dual_trace, hs]; rfl

theorem inverse4_right {s : Block} (hs : Sp4 s) : mul4 s (dual s) = eye4 := by
  have h := symplectic4_inverse hs
  unfold Sp4 at h
  rw [dual_dual] at h
  exact h

theorem symplectic_rotation : Sp4 J4 := rfl

theorem symplectic4_transpose {s : Block} (hs : Sp4 s) : Sp4 (trans4 s) := by
  have p := symplectic4_mul (symplectic4_mul symplectic_rotation (symplectic4_inverse hs))
    (symplectic4_inverse symplectic_rotation)
  have t : mul4 (mul4 J4 (dual s)) (dual J4) = trans4 s := by
    conv => lhs; simp only [mul4, J4, dual, trans, mul, add, neg, eye, zero, ineg_mul, imul_neg,
      imul_one, imul_zero, ione_mul, izero_mul, iadd_zero, izero_add, ineg_zero, ineg_neg]
    rfl
  rw [t] at p; exact p

def shear (b : Mat) : Block := ⟨eye,b,zero,eye⟩
def lift (s : Mat) : Block := ⟨s,zero,zero,trans (adj s)⟩

theorem shear_symplectic {b : Mat} (h : trans b = b) : Sp4 (shear b) := by
  unfold Sp4
  have hb : b.c = b.b := congrArg Mat.b h
  conv => lhs; simp only [mul4, dual, shear, hb, mul, add, neg, trans, eye, zero,
    imul_one, imul_zero, ione_mul, izero_mul, iadd_zero, izero_add, ineg_zero, iadd_neg_right]
  rfl

theorem lower_shear_symplectic {c : Mat} (h : trans c = c) : Sp4 ⟨eye,zero,c,eye⟩ := by
  have a := symplectic4_transpose (shear_symplectic h)
  change Sp4 ⟨eye,zero,trans c,eye⟩ at a
  rw [h] at a; exact a

/-- The cotangent lift of any invertible integer matrix. A left inverse
suffices, including for matrices of determinant minus one. -/
theorem cotangent_lift {s t : Mat} (h : mul t s = eye) :
    Sp4 ⟨s,zero,zero,trans t⟩ := by
  apply (symplectic4_iff_bracket _).mpr
  intro x y
  have l (z : Phase4) : act4 ⟨s,zero,zero,trans t⟩ z = ⟨act s z.q, act (trans t) z.p⟩ := by
    conv => lhs; simp only [act4, plus, zero, act, izero_mul, izero_add, iadd_zero]
    rfl
  have u (a b : Vec) : dot (act s a) (act (trans t) b) = dot a b := by
    rw [← dot_trans, ← act_mul, h]
    have v : act eye a = a := by
      conv => lhs; simp only [act, eye, ione_mul, izero_mul, iadd_zero, izero_add]
    rw [v]
  rw [l, l]
  change dot (act s x.q) (act (trans t) y.p) - dot (act (trans t) x.p) (act s y.q) = _
  rw [u, dot_comm (act _ x.p), u, dot_comm y.q]; rfl

theorem scaling_symplectic {s : Mat} (h : Sp s) : Sp4 (lift s) :=
  cotangent_lift (inverse_left h)

/-- The real block form of a two-dimensional complex rotation. -/
def rotation4 (a b : Mat) : Block := ⟨a,b,neg b,a⟩

theorem rotation4_product (a b c d : Mat) :
    mul4 (rotation4 a b) (rotation4 c d) =
      rotation4 (add (mul a c) (neg (mul b d))) (add (mul a d) (mul b c)) := by
  have swap (x y : Mat) : add x y = add y x := by
    unfold add; rw [iadd_comm x.a, iadd_comm x.b, iadd_comm x.c, iadd_comm x.d]
  apply block_ext
  · conv => lhs; simp only [rotation4, mul4, mul, add, neg, imul_neg]
    conv => rhs; simp only [rotation4, mul, add, neg, ineg_add]
  · rfl
  · change add (mul (neg b) c) (mul a (neg d)) = neg (add (mul a d) (mul b c))
    rw [swap]
    conv => lhs; simp only [mul, add, neg, ineg_mul, imul_neg]
    conv => rhs; simp only [mul, add, neg, ineg_add]
  · change add (mul (neg b) d) (mul a c) = _
    rw [swap]
    conv => lhs; simp only [mul, add, neg, ineg_mul]
    conv => rhs; simp only [rotation4, mul, add, neg, ineg_add]

theorem rotation4_adjoint (a b : Mat) :
    dual (rotation4 a b) = trans4 (rotation4 a b) := by
  conv => lhs; simp only [rotation4, dual, neg, trans, ineg_neg]
  rfl

theorem rotation4_symplectic {a b : Mat}
    (norm : add (mul (trans a) a) (mul (trans b) b) = eye)
    (cross : mul (trans a) b = mul (trans b) a) :
    Sp4 (rotation4 a b) := by
  have neg_mul (t u : Mat) : mul (neg t) u = neg (mul t u) := by
    conv => lhs; simp only [mul, neg, ineg_mul]
    conv => rhs; simp only [neg, mul, ineg_add]
  have inv (t : Mat) : neg (neg t) = t := by
    conv => lhs; simp only [neg, ineg_neg]
  have vanish (t : Mat) : add t (neg t) = zero := by
    conv => lhs; simp only [add, neg, iadd_neg_right]
    rfl
  unfold Sp4
  rw [rotation4_adjoint]
  have trn : trans4 (rotation4 a b) = rotation4 (trans a) (neg (trans b)) := by
    change Block.mk (trans a) (neg (trans b)) (trans b) (trans a) =
      ⟨trans a, neg (trans b), neg (neg (trans b)), trans a⟩
    rw [inv]
  rw [trn, rotation4_product, neg_mul, neg_mul, inv, norm, cross, vanish]
  rfl

/-! ## Exact time stepping

For a step with numerator matrix `S` and denominator `d`, the state after
`n` steps has numerator `iterate S n x` and denominator `power d n`.
-/

def power (d : Int) : Nat → Int
  | 0 => 1
  | n+1 => d * power d n

def iterate (s : Mat) : Nat → Vec → Vec
  | 0, x => x
  | n+1, x => act s (iterate s n x)

def osc (a h u v : Int) : Mat := ⟨a,h*v,-(h*u),a⟩
def energy (u v : Int) (x : Vec) := u*x.q*x.q + v*x.p*x.p

theorem power_positive {d : Int} (h : 0 < d) (n : Nat) : 0 < power d n := by
  induction n with
  | zero => exact Int.NonNeg.mk 0
  | succ n ih => exact imul_pos_af h ih

theorem oscillator_det (a h u v : Int) :
    det (osc a h u v) = a*a + h*h*u*v :=
  poly_eq_of_norm (values [a,h,u,v])
    (var 0*var 0 - var 1*var 3 * -(var 1*var 2))
    (var 0*var 0 + var 1*var 1*var 2*var 3) rfl

theorem oscillator_energy (a h u v : Int) (x : Vec) :
    energy u v (act (osc a h u v) x) = det (osc a h u v) * energy u v x := by
  let q := var 0*var 4 + var 1*var 3*var 5
  let p := -(var 1*var 2)*var 4 + var 0*var 5
  rw [oscillator_det]
  exact poly_eq_of_norm (values [a,h,u,v,x.q,x.p])
    (var 2*q*q + var 3*p*p)
    ((var 0*var 0 + var 1*var 1*var 2*var 3)*(var 2*var 4*var 4 + var 3*var 5*var 5)) rfl

theorem area_steps {s : Mat} {d : Int} (h : det s = d*d) (x y : Vec) (n : Nat) :
    area (iterate s n x) (iterate s n y) = power d n * power d n * area x y := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [iterate, iterate, area_transform, h, ih, ← imul_assoc, imul_four_swap d d]
    rfl

theorem energy_steps {a h u v d : Int} (hd : det (osc a h u v) = d*d) (x : Vec) (n : Nat) :
    energy u v (iterate (osc a h u v) n x) = power d n * power d n * energy u v x := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [iterate, oscillator_energy, hd, ih, ← imul_assoc, imul_four_swap d d]
    rfl

def stiffness (h k : Int) := k*(4 - h*h*k)
def verlet (h k : Int) := osc (4 - 2*h*h*k) h (stiffness h k) 4
def modified (h k : Int) := energy (stiffness h k) 4

/-- Eliminate the intermediate momentum of the half kick, drift, half kick. -/
theorem verlet_update (h k : Int) (x : Vec) :
    let y := act (verlet h k) x
    y.q = 4*x.q + 4*h*x.p - 2*h*h*k*x.q ∧
    2*y.p = 8*x.p - h*k*(4*x.q + y.q) := by
  let env := values [h,k,x.q,x.p]
  let a := 4 - 2*var 0*var 0*var 1
  let q := a*var 2 + var 0*4*var 3
  let p := -(var 0*(var 1*(4-var 0*var 0*var 1)))*var 2 + a*var 3
  exact ⟨poly_eq_of_norm env q (4*var 2 + 4*var 0*var 3 - 2*var 0*var 0*var 1*var 2) rfl,
    poly_eq_of_norm env (2*p) (8*var 3 - var 0*var 1*(4*var 2 + q)) rfl⟩

theorem verlet_det (h k : Int) : det (verlet h k) = 4*4 := by
  unfold verlet
  rw [oscillator_det]
  let a := 4 - 2*var 0*var 0*var 1
  exact poly_eq_of_norm (values [h,k])
    (a*a + var 0*var 0*(var 1*(4-var 0*var 0*var 1))*4) (4*4) rfl

theorem verlet_area (h k : Int) (x y : Vec) :
    area (act (verlet h k) x) (act (verlet h k) y) = 16 * area x y := by
  rw [area_transform, verlet_det]; rfl

theorem verlet_energy (h k : Int) (x : Vec) :
    modified h k (act (verlet h k) x) = 16 * modified h k x := by
  exact energy_steps (verlet_det h k) x 1

theorem verlet_area_steps (h k : Int) (x y : Vec) (n : Nat) :
    area (iterate (verlet h k) n x) (iterate (verlet h k) n y) =
      power 4 n * power 4 n * area x y :=
  area_steps (verlet_det h k) x y n

theorem verlet_energy_steps (h k : Int) (x : Vec) (n : Nat) :
    modified h k (iterate (verlet h k) n x) = power 4 n * power 4 n * modified h k x :=
  energy_steps (verlet_det h k) x n

def midDen (h k : Int) := 4 + h*h*k
def midpoint (h k : Int) := osc (4 - h*h*k) (4*h) k 1

theorem midpoint_den_pos (h : Int) {k : Int} (hk : 0 ≤ k) : 0 < midDen h k :=
  ilt_add_pos_nonneg (a := 4) (Int.NonNeg.mk 3) (imul_nonneg_af (isq_nonneg_af h) hk)

/-- Both implicit midpoint equations after multiplication by twice the denominator. -/
theorem midpoint_update (h k : Int) (x : Vec) :
    let y := act (midpoint h k) x
    let d := midDen h k
    2*(y.q - d*x.q) = h*(y.p + d*x.p) ∧
    2*(y.p - d*x.p) = -(h*k)*(y.q + d*x.q) := by
  let env := values [h,k,x.q,x.p]
  let a := 4 - var 0*var 0*var 1
  let d := 4 + var 0*var 0*var 1
  let q := a*var 2 + 4*var 0*1*var 3
  let p := -(4*var 0*var 1)*var 2 + a*var 3
  exact ⟨poly_eq_of_norm env (2*(q - d*var 2)) (var 0*(p + d*var 3)) rfl,
    poly_eq_of_norm env (2*(p - d*var 3)) (-(var 0*var 1)*(q + d*var 2)) rfl⟩

theorem midpoint_det (h k : Int) : det (midpoint h k) = midDen h k * midDen h k := by
  unfold midpoint; rw [oscillator_det]
  let a := 4 - var 0*var 0*var 1
  let d := 4 + var 0*var 0*var 1
  exact poly_eq_of_norm (values [h,k]) (a*a + 4*var 0*(4*var 0)*var 1*1) (d*d) rfl

theorem midpoint_area (h k : Int) (x y : Vec) :
    area (act (midpoint h k) x) (act (midpoint h k) y) =
      midDen h k * midDen h k * area x y := by
  rw [area_transform, midpoint_det]

theorem midpoint_energy (h k : Int) (x : Vec) :
    energy k 1 (act (midpoint h k) x) = midDen h k * midDen h k * energy k 1 x := by
  have e := energy_steps (midpoint_det h k) x 1
  change energy k 1 (act (midpoint h k) x) = (midDen h k * 1) * (midDen h k * 1) * energy k 1 x at e
  rw [imul_one] at e
  exact e

theorem midpoint_area_steps (h k : Int) (x y : Vec) (n : Nat) :
    area (iterate (midpoint h k) n x) (iterate (midpoint h k) n y) =
      power (midDen h k) n * power (midDen h k) n * area x y :=
  area_steps (midpoint_det h k) x y n

theorem midpoint_energy_steps (h k : Int) (x : Vec) (n : Nat) :
    energy k 1 (iterate (midpoint h k) n x) =
      power (midDen h k) n * power (midDen h k) n * energy k 1 x :=
  energy_steps (midpoint_det h k) x n

def euler (h w : Int) := osc 1 h (w*w) 1

theorem euler_det (h w : Int) : det (euler h w) = 1 + h*h*(w*w) := by
  unfold euler; rw [oscillator_det, imul_one, imul_one]

theorem euler_area (h w : Int) (x y : Vec) :
    area (act (euler h w) x) (act (euler h w) y) = (1 + h*h*(w*w))*area x y := by
  rw [area_transform, euler_det]

theorem euler_growth {h w : Int} (hw : h*w ≠ 0) : 1 < det (euler h w) := by
  rw [euler_det, imul_four_swap h h]
  obtain ⟨n, hn⟩ := (ilt_iff_exists_succ _ _).mp (isq_pos_of_ne_zero_af hw)
  rw [izero_add] at hn
  exact (ilt_iff_exists_succ _ _).mpr ⟨n, congrArg (fun t => 1 + t) hn⟩

theorem euler_not_symplectic {h w : Int} (hw : h*w ≠ 0) : ¬ Sp (euler h w) := by
  intro he
  have t := euler_growth hw
  unfold Sp at he
  rw [he] at t
  have z : Int.NonNeg (-1) := t
  cases z

end Symplectic
end ExactCert
