-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Orthogonal maps with integer certificates

The arithmetic, polynomial normaliser and plane matrix lemmas adapt
SymplecticCore, NedoCaelisPrecond and QhwCayleySchurZeroPi.
The local development keeps all proofs independent of quotient laws.
-/

namespace ExactCert2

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

namespace Cayley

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
def scale (r : Int) (s : Mat) : Mat := ⟨r*s.a, r*s.b, r*s.c, r*s.d⟩
def add (s t : Mat) : Mat := ⟨s.a+t.a, s.b+t.b, s.c+t.c, s.d+t.d⟩
def mul (s t : Mat) : Mat :=
  ⟨s.a*t.a + s.b*t.c, s.a*t.b + s.b*t.d, s.c*t.a + s.d*t.c, s.c*t.b + s.d*t.d⟩
def eye : Mat := ⟨1,0,0,1⟩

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

/-! ## Complex multiplication as an oriented plane similarity -/

def rot (a b : Int) : Mat := ⟨a,-b,b,a⟩
def dil (d : Int) (v : Vec) : Vec := ⟨d*v.q,d*v.p⟩

theorem scale_act (d : Int) (s : Mat) (x : Vec) : act (scale d s) x = dil d (act s x) := by
  apply vec_ext <;> simp only [act, scale, dil, imul_add, imul_assoc, -eq_self] <;> rfl

theorem scale_eye_act (d : Int) (x : Vec) : act (scale d eye) x = dil d x := by
  rw [scale_act]
  simp only [act, eye, ione_mul, izero_mul, izero_add, iadd_zero, -eq_self] <;> rfl

theorem dil_dot (d : Int) (x y : Vec) : dot x (dil d y) = d * dot x y := by
  unfold dil dot
  rw [imul_add, ← imul_assoc, ← imul_assoc x.p, imul_comm x.q d, imul_comm x.p d,
      imul_assoc, imul_assoc]

theorem rot_product (a b c d : Int) :
    mul (rot a b) (rot c d) = rot (a*c-b*d) (a*d+b*c) := by
  apply mat_ext <;> simp only [rot, mul, ineg_mul, imul_neg, Int.sub_eq_add_neg, ineg_add, -eq_self]
  · rfl
  · rfl
  · rw [iadd_comm]
  · rw [iadd_comm]

theorem rot_commute (a b c d : Int) : mul (rot a b) (rot c d) = mul (rot c d) (rot a b) := by
  rw [rot_product, rot_product, imul_comm a c, imul_comm b d, imul_comm a d, imul_comm b c,
    iadd_comm]

theorem rot_transpose (a b : Int) : trans (rot a b) = rot a (-b) := by
  unfold trans rot
  rw [ineg_neg]

theorem rot_det (a b : Int) : det (rot a b) = a*a + b*b := by
  change a*a - -b*b = _
  rw [ineg_mul, Int.sub_eq_add_neg, ineg_neg]

theorem rot_gram (a b : Int) : mul (trans (rot a b)) (rot a b) = scale (a*a+b*b) eye := by
  rw [rot_transpose, rot_product, ineg_mul, ineg_mul, Int.sub_eq_add_neg, ineg_neg, imul_comm b a,
      iadd_neg_right]
  simp only [rot, scale, eye, imul_zero, imul_one, Int.neg_zero, -eq_self] <;> rfl

theorem rot_rows (a b : Int) : mul (rot a b) (trans (rot a b)) = scale (a*a+b*b) eye := by
  rw [rot_transpose, rot_commute, ← rot_transpose, rot_gram]

theorem gram_dot {s : Mat} {k : Int} (h : mul (trans s) s = scale k eye) (x y : Vec) :
    dot (act s x) (act s y) = k * dot x y := by
  rw [dot_trans, ← act_mul, h, scale_eye_act, dil_dot]

theorem rot_dot (a b : Int) (x y : Vec) :
    dot (act (rot a b) x) (act (rot a b) y) = (a*a+b*b) * dot x y :=
  gram_dot (rot_gram a b) x y

theorem rot_area (a b : Int) (x y : Vec) :
    area (act (rot a b) x) (act (rot a b) y) = (a*a+b*b) * area x y := by
  rw [area_transform, rot_det]

/-- The first argument is the tangent numerator, the second its denominator. -/
def cay (p q : Int) := rot (q*q-p*p) (2*p*q)
def den (p q : Int) := q*q+p*p

theorem circle (t : Int) : (1-t*t)*(1-t*t) + (2*t)*(2*t) = (1+t*t)*(1+t*t) :=
  poly_eq_of_norm (values [t])
    ((1-var 0*var 0)*(1-var 0*var 0) + (2*var 0)*(2*var 0))
    ((1+var 0*var 0)*(1+var 0*var 0)) rfl

theorem rational_circle (p q : Int) :
    (q*q-p*p)*(q*q-p*p) + (2*p*q)*(2*p*q) = den p q * den p q :=
  poly_eq_of_norm (values [p,q])
    ((var 1*var 1-var 0*var 0)*(var 1*var 1-var 0*var 0) + (2*var 0*var 1)*(2*var 0*var 1))
    ((var 1*var 1+var 0*var 0)*(var 1*var 1+var 0*var 0)) rfl

theorem den_positive (p : Int) {q : Int} (h : q ≠ 0) : 0 < den p q :=
  ilt_add_pos_nonneg (isq_pos_of_ne_zero_af h) (isq_nonneg_af p)

theorem cay_gram (p q : Int) : mul (trans (cay p q)) (cay p q) =
    scale ((q*q+p*p)*(q*q+p*p)) eye := by
  unfold cay
  rw [rot_gram, rational_circle]; rfl

theorem cay_rows (p q : Int) :
    mul (cay p q) (trans (cay p q)) = scale (den p q * den p q) eye := by
  unfold cay
  rw [rot_rows, rational_circle]

theorem cay_det (p q : Int) : det (cay p q) = den p q * den p q := by
  unfold cay
  rw [rot_det, rational_circle]

theorem cay_dot (p q : Int) (x y : Vec) :
    dot (act (cay p q) x) (act (cay p q) y) = den p q * den p q * dot x y :=
  gram_dot (cay_gram p q) x y

theorem cay_norm (p q : Int) (v : Vec) :
    dot (act (cay p q) v) (act (cay p q) v) = den p q * den p q * dot v v :=
  cay_dot p q v v

theorem cay_area (p q : Int) (x y : Vec) :
    area (act (cay p q) x) (act (cay p q) y) = den p q * den p q * area x y := by
  rw [area_transform, cay_det]

theorem cay_negative (p q : Int) : cay (-p) q = trans (cay p q) := by
  unfold cay
  rw [rot_transpose, imul_neg, ineg_mul, ineg_neg, imul_neg, ineg_mul]

theorem cay_cancel (p q : Int) (x : Vec) :
    act (cay (-p) q) (act (cay p q) x) = dil (den p q * den p q) x := by
  rw [cay_negative, ← act_mul, cay_gram, scale_eye_act]; rfl

theorem cay_commute (p q r s : Int) : mul (cay p q) (cay r s) = mul (cay r s) (cay p q) :=
  rot_commute _ _ _ _

theorem tangent_den (p q r s : Int) :
    den (p*s+q*r) (q*s-p*r) = den p q * den r s :=
  poly_eq_of_norm (values [p,q,r,s])
    ((var 1*var 3-var 0*var 2)*(var 1*var 3-var 0*var 2) +
     (var 0*var 3+var 1*var 2)*(var 0*var 3+var 1*var 2))
    ((var 1*var 1+var 0*var 0)*(var 3*var 3+var 2*var 2)) rfl

theorem tangent_cos (p q r s : Int) :
    (q*q-p*p)*(s*s-r*r) - (2*p*q)*(2*r*s) =
    (q*s-p*r)*(q*s-p*r) - (p*s+q*r)*(p*s+q*r) :=
  poly_eq_of_norm (values [p,q,r,s])
    ((var 1*var 1-var 0*var 0)*(var 3*var 3-var 2*var 2) - (2*var 0*var 1)*(2*var 2*var 3))
    ((var 1*var 3-var 0*var 2)*(var 1*var 3-var 0*var 2) -
     (var 0*var 3+var 1*var 2)*(var 0*var 3+var 1*var 2)) rfl

theorem tangent_sin (p q r s : Int) :
    (q*q-p*p)*(2*r*s) + (2*p*q)*(s*s-r*r) = 2*(p*s+q*r)*(q*s-p*r) :=
  poly_eq_of_norm (values [p,q,r,s])
    ((var 1*var 1-var 0*var 0)*(2*var 2*var 3) + (2*var 0*var 1)*(var 3*var 3-var 2*var 2))
    (2*(var 0*var 3+var 1*var 2)*(var 1*var 3-var 0*var 2)) rfl

theorem tangent_add (p q r s : Int) :
    mul (cay p q) (cay r s) = cay (p*s+q*r) (q*s-p*r) := by
  unfold cay
  rw [rot_product, tangent_cos, tangent_sin]

theorem tangent_action (p q r s : Int) (x : Vec) :
    act (cay p q) (act (cay r s) x) = act (cay (p*s+q*r) (q*s-p*r)) x := by
  rw [← act_mul, tangent_add]

def block (a b : Mat) (x : Vec × Vec) : Vec × Vec := (act a x.1, act b x.2)

theorem block_product (a b c d : Mat) (x : Vec × Vec) :
    block a b (block c d x) = block (mul a c) (mul b d) x := by
  simp only [block, act_mul, -eq_self] <;> rfl

theorem block_merge (p q r s t u v w : Int) (x : Vec × Vec) :
    block (cay p q) (cay r s) (block (cay t u) (cay v w) x) =
    block (cay (p*u+q*t) (q*u-p*t)) (cay (r*w+s*v) (s*w-r*v)) x := by
  rw [block_product, tangent_add, tangent_add]

theorem block_commute (p q r s t u v w : Int) (x : Vec × Vec) :
    block (cay p q) (cay r s) (block (cay t u) (cay v w) x) =
    block (cay t u) (cay v w) (block (cay p q) (cay r s) x) := by
  rw [block_product, block_product, cay_commute p, cay_commute r]

/-! ## The polar certificate

The multiplier is supplied as a Gram factorisation H = B Bᵀ.
All feasible matrices have the same column Gram matrix.
-/

theorem trans_mul (s t : Mat) : trans (mul s t) = mul (trans t) (trans s) := by
  apply mat_ext <;> simp only [trans, mul] <;> (congr 1 <;> exact imul_comm _ _)

theorem trace_cycle (s t : Mat) : tr (mul s t) = tr (mul t s) := by
  unfold tr
  simp only [mul]
  rw [imul_comm s.a, imul_comm s.b, imul_comm s.c, imul_comm s.d,
      iadd_comm (t.c*s.b) (t.d*s.d), iadd_comm (t.b*s.c) (t.d*s.d), iadd_four_swap,
      iadd_four_swap (t.a*s.a) (t.b*s.c), iadd_comm (t.c*s.b)]

def inner (s t : Mat) : Int := tr (mul (trans s) t)
def diff (s t : Mat) : Mat := ⟨s.a-t.a,s.b-t.b,s.c-t.c,s.d-t.d⟩

theorem inner_symm (s t : Mat) : inner s t = inner t s := by
  simp only [inner, tr, mul, trans]
  rw [imul_comm s.a, imul_comm s.c, imul_comm s.b, imul_comm s.d]

theorem inner_nonnegative (s : Mat) : 0 ≤ inner s s :=
  ile_add_nonneg (ile_add_nonneg (isq_nonneg_af s.a) (isq_nonneg_af s.c))
    (ile_add_nonneg (isq_nonneg_af s.b) (isq_nonneg_af s.d))

theorem inner_diff (s t u : Mat) : inner (diff s t) u = inner s u - inner t u := by
  simp only [inner, tr, mul, trans, diff, Int.sub_eq_add_neg, iadd_mul, ineg_mul, ineg_add]
  rw [iadd_four_swap (s.a*u.a), iadd_four_swap (s.b*u.b), iadd_four_swap]

theorem frobenius_distance (a b : Mat) :
    inner (diff a b) (diff a b) = (inner a a - inner b a) + (inner b b - inner b a) := by
  rw [inner_diff, inner_symm a, inner_symm b (diff a b), inner_diff, inner_diff,
      inner_symm a b, @Int.sub_eq_add_neg _ (inner b b), @Int.sub_eq_add_neg _ (_ + _), ineg_add, ineg_neg,
      iadd_comm (-(inner b a))]; rfl

theorem inner_right (a b c : Mat) :
    inner (mul a c) (mul b c) = inner a (mul b (mul c (trans c))) := by
  unfold inner
  rw [trans_mul, mul_assoc, trace_cycle, mul_assoc, mul_assoc]

theorem common_gram {s t : Mat} (h : mul (trans s) s = mul (trans t) t) (b : Mat) :
    inner (mul s b) (mul s b) = inner (mul t b) (mul t b) := by
  rw [inner_right, inner_right]
  unfold inner
  rw [← mul_assoc, h, mul_assoc]

theorem polar_stationarity {u x b : Mat} {k : Int}
    (hu : mul (trans u) u = scale k eye) (hx : x = mul u (mul b (trans b))) :
    mul (trans u) x = scale k (mul b (trans b)) := by
  rw [hx, ← mul_assoc, hu]
  apply act_ext; intro v
  rw [act_mul, scale_eye_act, scale_act]

theorem polar_multiplier_symmetric (b : Mat) : trans (mul b (trans b)) = mul b (trans b) := by
  rw [trans_mul]; rfl

theorem polar_multiplier_psd (b : Mat) (x : Vec) : 0 ≤ dot x (act (mul b (trans b)) x) := by
  rw [act_mul]
  change 0 ≤ dot x (act (trans (trans b)) (act (trans b) x))
  rw [← dot_trans]
  exact ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem polar_gap {u v x b : Mat} (h : mul (trans u) u = mul (trans v) v)
    (hx : x = mul u (mul b (trans b))) :
    2 * (inner u x - inner v x) = inner (diff (mul u b) (mul v b)) (diff (mul u b) (mul v b)) := by
  rw [frobenius_distance, ← common_gram h, inner_right, inner_right, ← hx, itwo_mul]

/-- Global trace optimality from the polar KKT equations, allowing singular factors. -/
theorem procrustes_kkt {u v x b : Mat} {d : Int}
    (hu : mul (trans u) u = scale (d*d) eye) (hv : mul (trans v) v = scale (d*d) eye)
    (hx : x = mul u (mul b (trans b))) :
    tr (mul (trans v) x) ≤ tr (mul (trans u) x) := by
  apply ile_of_sub_nonneg
  have nn := inner_nonnegative (diff (mul u b) (mul v b))
  rw [← polar_gap (hu.trans hv.symm) hx, itwo_mul] at nn
  change 0 ≤ inner u x - inner v x
  have half : ∀ t : Int, 0 ≤ t+t → 0 ≤ t := by
    intro t ht
    cases ile_total 0 t with
    | inl h => exact h
    | inr h =>
      have h' := iadd_le_iadd_af (ile_refl_af t) h
      rw [iadd_zero] at h'
      exact ile_trans_af ht h'
  exact half _ nn

/-! ## Three dimensions

Columns are stored explicitly. The cross product of the first two
Rodrigues columns certifies orientation as well as the determinant.
-/

structure V3 where
  x : Int
  y : Int
  z : Int

structure M3 where
  u : V3
  v : V3
  w : V3

def dot3 (a b : V3) := a.x*b.x + a.y*b.y + a.z*b.z
def cross (a b : V3) : V3 :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
def dil3 (k : Int) (a : V3) : V3 := ⟨k*a.x,k*a.y,k*a.z⟩
def transpose3 (m : M3) : M3 :=
  ⟨⟨m.u.x,m.v.x,m.w.x⟩,⟨m.u.y,m.v.y,m.w.y⟩,⟨m.u.z,m.v.z,m.w.z⟩⟩
def act3 (m : M3) (x : V3) : V3 :=
  ⟨dot3 (transpose3 m).u x, dot3 (transpose3 m).v x, dot3 (transpose3 m).w x⟩
def mul3 (m n : M3) : M3 := ⟨act3 m n.u, act3 m n.v, act3 m n.w⟩
def det3 (m : M3) := dot3 (cross m.u m.v) m.w
def diag3 (k : Int) : M3 := ⟨⟨k,0,0⟩,⟨0,k,0⟩,⟨0,0,k⟩⟩
def scale3 (k : Int) (m : M3) : M3 := ⟨dil3 k m.u,dil3 k m.v,dil3 k m.w⟩
def shiftSkew (s : Int) (a : V3) : M3 :=
  ⟨⟨s,a.z,-a.y⟩,⟨-a.z,s,a.x⟩,⟨a.y,-a.x,s⟩⟩

theorem dot3_symm (a b : V3) : dot3 a b = dot3 b a := by
  unfold dot3; rw [imul_comm a.x, imul_comm a.y, imul_comm a.z]

theorem dot3_dil (k : Int) (a b : V3) : dot3 (dil3 k a) b = k * dot3 a b := by
  simp only [dot3, dil3, imul_add, imul_assoc, -eq_self] <;> rfl

theorem cross_orthogonal (a b : V3) : dot3 (cross a b) a = 0 :=
  poly_eq_of_norm (values [a.x,a.y,a.z,b.x,b.y,b.z])
    ((var 1*var 5-var 2*var 4)*var 0 + (var 2*var 3-var 0*var 5)*var 1 +
     (var 0*var 4-var 1*var 3)*var 2) 0 rfl

theorem skew_cross (a b : V3) : act3 (shiftSkew 0 a) b = cross a b := by
  simp only [act3, transpose3, shiftSkew, dot3, cross, izero_mul, izero_add, iadd_zero, ineg_mul, Int.sub_eq_add_neg]
  rw [iadd_comm (-(a.z*b.y)), iadd_comm (-(a.y*b.x))]

theorem skew_transpose (a : V3) : transpose3 (shiftSkew 0 a) = scale3 (-1) (shiftSkew 0 a) := by
  simp only [transpose3, shiftSkew, scale3, dil3, ineg_mul, ione_mul, ineg_neg, Int.neg_zero, -eq_self] <;> rfl

theorem act3_diag (k : Int) (x : V3) : act3 (diag3 k) x = dil3 k x := by
  simp only [act3, transpose3, diag3, dil3, dot3, izero_mul, izero_add, iadd_zero, -eq_self] <;> rfl

theorem dot3_transpose (m : M3) (x y : V3) : dot3 (act3 m x) y = dot3 x (act3 (transpose3 m) y) :=
  poly_eq_of_norm (values [m.u.x,m.u.y,m.u.z,m.v.x,m.v.y,m.v.z,m.w.x,m.w.y,m.w.z,
    x.x,x.y,x.z,y.x,y.y,y.z])
    ((var 0*var 9+var 3*var 10+var 6*var 11)*var 12 +
     (var 1*var 9+var 4*var 10+var 7*var 11)*var 13 +
     (var 2*var 9+var 5*var 10+var 8*var 11)*var 14)
    (var 9*(var 0*var 12+var 1*var 13+var 2*var 14) +
     var 10*(var 3*var 12+var 4*var 13+var 5*var 14) +
     var 11*(var 6*var 12+var 7*var 13+var 8*var 14)) rfl

theorem row_action (r x : V3) (m : M3) :
    dot3 ⟨dot3 r m.u, dot3 r m.v, dot3 r m.w⟩ x = dot3 r (act3 m x) := by
  rw [dot3_symm r (act3 m x), dot3_transpose, dot3_symm x]
  change dot3 ⟨dot3 r m.u, dot3 r m.v, dot3 r m.w⟩ x =
    dot3 ⟨dot3 m.u r, dot3 m.v r, dot3 m.w r⟩ x
  rw [dot3_symm r m.u, dot3_symm r m.v, dot3_symm r m.w]

theorem v3_ext {u v : V3} (a : u.x = v.x) (b : u.y = v.y) (c : u.z = v.z) : u = v := by
  cases u; cases v; cases a; cases b; cases c; rfl

theorem act3_product (m n : M3) (x : V3) :
    act3 (mul3 m n) x = act3 m (act3 n x) := by
  exact v3_ext (row_action (transpose3 m).u x n) (row_action (transpose3 m).v x n) (row_action (transpose3 m).w x n)

def denom3 (s : Int) (a : V3) := s*s + a.x*a.x + a.y*a.y + a.z*a.z

/-- Homogeneous Rodrigues matrix for scalar part s and vector part a. -/
def rod (s : Int) (a : V3) : M3 :=
  let x := a.x
  let y := a.y
  let z := a.z
  ⟨⟨s*s+x*x-y*y-z*z, 2*(x*y+s*z), 2*(x*z-s*y)⟩,
   ⟨2*(x*y-s*z), s*s-x*x+y*y-z*z, 2*(y*z+s*x)⟩,
   ⟨2*(x*z+s*y), 2*(y*z-s*x), s*s-x*x-y*y+z*z⟩⟩

theorem denom3_pos {s : Int} (h : s ≠ 0) (a : V3) : 0 < denom3 s a :=
  ilt_add_pos_nonneg (ilt_add_pos_nonneg (ilt_add_pos_nonneg
    (isq_pos_of_ne_zero_af h) (isq_nonneg_af _)) (isq_nonneg_af _)) (isq_nonneg_af _)

theorem rod_transpose (s : Int) (a : V3) : transpose3 (rod s a) = rod (-s) a := by
  simp only [transpose3, rod, ineg_mul, imul_neg, ineg_neg, Int.sub_eq_add_neg, -eq_self] <;> rfl

theorem rod_uu (s : Int) (a : V3) :
    dot3 (rod s a).u (rod s a).u = denom3 s a * denom3 s a :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3)*(var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3) +
     (2*(var 1*var 2+var 0*var 3))*(2*(var 1*var 2+var 0*var 3)) +
     (2*(var 1*var 3-var 0*var 2))*(2*(var 1*var 3-var 0*var 2)))
    ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)) rfl

theorem rod_vv (s : Int) (a : V3) :
    dot3 (rod s a).v (rod s a).v = denom3 s a * denom3 s a :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((2*(var 1*var 2-var 0*var 3))*(2*(var 1*var 2-var 0*var 3)) +
     (var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3)*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3) +
     (2*(var 2*var 3+var 0*var 1))*(2*(var 2*var 3+var 0*var 1)))
    ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)) rfl

theorem rod_ww (s : Int) (a : V3) :
    dot3 (rod s a).w (rod s a).w = denom3 s a * denom3 s a :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((2*(var 1*var 3+var 0*var 2))*(2*(var 1*var 3+var 0*var 2)) +
     (2*(var 2*var 3-var 0*var 1))*(2*(var 2*var 3-var 0*var 1)) +
     (var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3)*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3))
    ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)) rfl

theorem rod_uv (s : Int) (a : V3) :
    dot3 (rod s a).u (rod s a).v = 0 :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3)*(2*(var 1*var 2-var 0*var 3)) +
     (2*(var 1*var 2+var 0*var 3))*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3) +
     (2*(var 1*var 3-var 0*var 2))*(2*(var 2*var 3+var 0*var 1)))
    (0) rfl

theorem rod_uw (s : Int) (a : V3) :
    dot3 (rod s a).u (rod s a).w = 0 :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3)*(2*(var 1*var 3+var 0*var 2)) +
     (2*(var 1*var 2+var 0*var 3))*(2*(var 2*var 3-var 0*var 1)) +
     (2*(var 1*var 3-var 0*var 2))*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3))
    (0) rfl

theorem rod_vw (s : Int) (a : V3) :
    dot3 (rod s a).v (rod s a).w = 0 :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((2*(var 1*var 2-var 0*var 3))*(2*(var 1*var 3+var 0*var 2)) +
     (var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3)*(2*(var 2*var 3-var 0*var 1)) +
     (2*(var 2*var 3+var 0*var 1))*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3))
    (0) rfl

theorem rod_gram (s : Int) (a : V3) :
    mul3 (transpose3 (rod s a)) (rod s a) = diag3 (denom3 s a * denom3 s a) := by
  let m := rod s a
  change M3.mk ⟨dot3 m.u m.u,dot3 m.v m.u,dot3 m.w m.u⟩
    ⟨dot3 m.u m.v,dot3 m.v m.v,dot3 m.w m.v⟩ ⟨dot3 m.u m.w,dot3 m.v m.w,dot3 m.w m.w⟩ = _
  rw [dot3_symm m.v m.u, dot3_symm m.w m.u, dot3_symm m.w m.v]
  unfold m
  rw [rod_uu, rod_uv, rod_uw, rod_vv, rod_vw, rod_ww]; rfl

theorem rod_rows (s : Int) (a : V3) :
    mul3 (rod s a) (transpose3 (rod s a)) = diag3 (denom3 s a * denom3 s a) := by
  have h := rod_gram (-s) a
  rw [rod_transpose, ineg_neg] at h
  rw [rod_transpose]
  unfold denom3 at *
  rw [ineg_mul, imul_neg, ineg_neg] at h
  exact h

theorem rod_dot (s : Int) (a x y : V3) :
    dot3 (act3 (rod s a) x) (act3 (rod s a) y) = denom3 s a * denom3 s a * dot3 x y := by
  rw [dot3_transpose, ← act3_product, rod_gram, act3_diag, dot3_symm x, dot3_dil, dot3_symm y]

theorem rod_norm (s : Int) (a x : V3) :
    dot3 (act3 (rod s a) x) (act3 (rod s a) x) = denom3 s a * denom3 s a * dot3 x x :=
  rod_dot s a x x

theorem rod_orientation (s : Int) (a : V3) :
    cross (rod s a).u (rod s a).v = dil3 (denom3 s a) (rod s a).w := by
  apply v3_ext
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((2*(var 1*var 2+var 0*var 3))*(2*(var 2*var 3+var 0*var 1)) -
       (2*(var 1*var 3-var 0*var 2))*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(2*(var 1*var 3+var 0*var 2))) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((2*(var 1*var 3-var 0*var 2))*(2*(var 1*var 2-var 0*var 3)) -
       (var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3)*(2*(var 2*var 3+var 0*var 1)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(2*(var 2*var 3-var 0*var 1))) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3)*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3) -
       (2*(var 1*var 2+var 0*var 3))*(2*(var 1*var 2-var 0*var 3)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3)) rfl

theorem rod_det (s : Int) (a : V3) :
    det3 (rod s a) = denom3 s a * (denom3 s a * denom3 s a) := by
  unfold det3
  rw [rod_orientation, dot3_dil, rod_ww]

theorem skew_det (s : Int) (a : V3) : det3 (shiftSkew s a) = s * denom3 s a :=
  poly_eq_of_norm (values [s,a.x,a.y,a.z])
    ((var 3*var 1 - -var 2*var 0)*var 2 + (-var 2 * -var 3-var 0*var 1)* -var 1 +
      (var 0*var 0-var 3 * -var 3)*var 0)
    (var 0*(var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)) rfl

/-- Multiplication by sI minus the skew matrix clears the Cayley inverse. -/
theorem rod_cayley (s : Int) (a : V3) :
    mul3 (transpose3 (shiftSkew s a)) (rod s a) = scale3 (denom3 s a) (shiftSkew s a) := by
  unfold mul3 scale3
  congr 1 <;> apply v3_ext
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 0)*(var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3) +
       (var 3)*(2*(var 1*var 2+var 0*var 3)) +
       (-var 2)*(2*(var 1*var 3-var 0*var 2)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((-var 3)*(var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3) +
       (var 0)*(2*(var 1*var 2+var 0*var 3)) +
       (var 1)*(2*(var 1*var 3-var 0*var 2)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 3)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 2)*(var 0*var 0+var 1*var 1-var 2*var 2-var 3*var 3) +
       (-var 1)*(2*(var 1*var 2+var 0*var 3)) +
       (var 0)*(2*(var 1*var 3-var 0*var 2)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(-var 2)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 0)*(2*(var 1*var 2-var 0*var 3)) +
       (var 3)*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3) +
       (-var 2)*(2*(var 2*var 3+var 0*var 1)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(-var 3)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((-var 3)*(2*(var 1*var 2-var 0*var 3)) +
       (var 0)*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3) +
       (var 1)*(2*(var 2*var 3+var 0*var 1)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 2)*(2*(var 1*var 2-var 0*var 3)) +
       (-var 1)*(var 0*var 0-var 1*var 1+var 2*var 2-var 3*var 3) +
       (var 0)*(2*(var 2*var 3+var 0*var 1)))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 1)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 0)*(2*(var 1*var 3+var 0*var 2)) +
       (var 3)*(2*(var 2*var 3-var 0*var 1)) +
       (-var 2)*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 2)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((-var 3)*(2*(var 1*var 3+var 0*var 2)) +
       (var 0)*(2*(var 2*var 3-var 0*var 1)) +
       (var 1)*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(-var 1)) rfl
  · exact poly_eq_of_norm (values [s,a.x,a.y,a.z])
      ((var 2)*(2*(var 1*var 3+var 0*var 2)) +
       (-var 1)*(2*(var 2*var 3-var 0*var 1)) +
       (var 0)*(var 0*var 0-var 1*var 1-var 2*var 2+var 3*var 3))
      ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 0)) rfl

/-! ## Holonomy of two perpendicular quarter turns -/

def turnX : M3 := rod 1 ⟨1,0,0⟩
def turnY : M3 := rod 1 ⟨0,1,0⟩

theorem quarter_turns_SO :
    (mul3 (transpose3 turnX) turnX = diag3 4 ∧ det3 turnX = 8) ∧
    (mul3 (transpose3 turnY) turnY = diag3 4 ∧ det3 turnY = 8) :=
  ⟨⟨rod_gram 1 ⟨1,0,0⟩, rod_det 1 ⟨1,0,0⟩⟩,
   ⟨rod_gram 1 ⟨0,1,0⟩, rod_det 1 ⟨0,1,0⟩⟩⟩

theorem quarter_turns_noncommuting : mul3 turnX turnY ≠ mul3 turnY turnX := by
  intro h
  have clash : (4 : Int) = 0 := congrArg (fun m => m.u.y) h
  exact Nat.noConfusion (Int.ofNat.inj clash)

/-- The commutator sends the first basis vector to the positive third axis. -/
def loop3 : M3 := mul3 (mul3 turnX turnY) (mul3 (transpose3 turnX) (transpose3 turnY))

theorem commutator_obstruction : loop3 ≠ diag3 16 := by
  intro h
  have clash : (0 : Int) = 16 := congrArg (fun m => m.u.x) h
  exact Nat.noConfusion (Int.ofNat.inj clash)

end Cayley
end ExactCert2
