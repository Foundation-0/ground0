-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Asymmetric cache groups, orthogonal rotations and codebooks

The initial arithmetic and polynomial checker are adapted from
MixedPrecisionBitnetQloraCore in the preceding package. All subsequent
results use integer coordinates and explicitly cleared denominators.
-/

namespace ExactCert10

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

theorem exchange {V W : Type} (vs : List V) (us : List W) (f : V → W → Int) :
    total vs (fun i => total us (f i)) = total us (fun j => total vs (fun i => f i j)) := by
  induction vs with
  | nil => exact (total_zero us).symm
  | cons i vs ih =>
    change total us (f i)+total vs (fun k => total us (f k)) =
      total us (fun j => f i j+total vs (fun k => f k j))
    rw [ih,total_add us]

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

end ExactCert10

namespace ExactCert10.Quant

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Order and distance for scalar reconstruction -/

private theorem weak {x y : Int} (h : x < y) : x ≤ y :=
  ile_of_sub_nonneg (pos_nonneg (gap_pos h))

private theorem reverse {x y : Int} (h : ¬ x ≤ y) : y ≤ x :=
  (ile_total x y).resolve_left h

private theorem plus {x y : Int} (h : 0 ≤ y) : x ≤ x+y := by
  have k := iadd_le_iadd_af (ile_refl_af x) h
  rw [iadd_zero] at k
  exact k

private theorem cancel_add {x y a : Int} (h : a+x ≤ a+y) : x ≤ y := by
  have k := iadd_le_iadd_af (ile_refl_af (-a)) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_neg_left, izero_add, izero_add] at k
  exact k

private theorem minus_order {x y : Int} (h : x ≤ y) : -y ≤ -x := by
  apply ile_of_sub_nonneg
  rw [show -x - -y = y-x from poly_eq_of_norm (values [x, y])
      (-var 0 - (-var 1))
      (var 1 - var 0) rfl]
  exact isub_nonneg_of_le h

def mag (x : Int) := if 0 ≤ x then x else -x

theorem mag_of_pos {x : Int} (h : 0 ≤ x) : mag x = x := ite_eq_left h

theorem mag_of_neg {x : Int} (h : x ≤ 0) : mag x = -x := by
  by_cases k : 0 ≤ x
  · rw [ile_antisymm h k]
    rfl
  · exact ite_eq_right k

theorem mag_upper (x : Int) : x ≤ mag x := by
  rcases ile_total 0 x with h|h
  · rw [mag_of_pos h]
    exact ile_refl_af _
  · rw [mag_of_neg h]
    exact ile_trans_af h (minus_order h)

theorem mag_lower (x : Int) : -x ≤ mag x := by
  rcases ile_total 0 x with h|h
  · rw [mag_of_pos h]
    exact ile_trans_af (minus_order h) h
  · rw [mag_of_neg h]
    exact ile_refl_af _

theorem mag_nonnegative (x : Int) : 0 ≤ mag x := by
  rcases ile_total 0 x with h|h
  · exact ile_trans_af h (mag_upper x)
  · exact ile_trans_af (minus_order h) (mag_lower x)

theorem mag_bound {x r : Int} (h : x ≤ r) (k : -x ≤ r) : mag x ≤ r := by
  rcases ile_total 0 x with e|e
  · rw [mag_of_pos e]; exact h
  · rw [mag_of_neg e]; exact k

theorem mag_even (x : Int) : mag (-x) = mag x := by
  apply ile_antisymm
  · apply mag_bound (mag_lower _)
    rw [ineg_neg]; exact mag_upper _
  · have h := mag_lower (-x)
    rw [ineg_neg] at h
    exact mag_bound h (mag_upper _)

theorem distance_symmetry (x y : Int) : mag (x-y) = mag (y-x) := by
  rw [show x-y = -(y-x) from poly_eq_of_norm (values [x, y])
      (var 0 - var 1)
      (-(var 1 - var 0)) rfl, mag_even]

theorem mag_triangle (x y : Int) : mag (x+y) ≤ mag x + mag y := by
  apply mag_bound (iadd_le_iadd_af (mag_upper _) (mag_upper _))
  rw [ineg_add]
  exact iadd_le_iadd_af (mag_lower _) (mag_lower _)

theorem mag_strict {x : Int} (h : x ≠ 0) : 0 < mag x := by
  rcases (izdiff_le_iff_nonneg _ _).mp (mag_nonnegative x) with ⟨n, hn⟩
  cases n with
  | zero =>
    have u := mag_upper x
    have v := mag_lower x
    rw [hn] at u v
    have g := minus_order v
    rw [ineg_neg] at g
    exact False.elim (h (ile_antisymm u g))
  | succ n => exact (ilt_iff_exists_succ _ _).mpr ⟨n, hn⟩

theorem mag_square (x : Int) : sq (mag x) = sq x := by
  rcases ile_total 0 x with h|h
  · rw [mag_of_pos h]
  · rw [mag_of_neg h]
    exact poly_eq_of_norm (values [x])
      (-var 0*(-var 0))
      (var 0*var 0) rfl

/-! ## KIVI two-bit affine grids

Each lane is translated by the minimum l. The step s is one third
of the range, so one can multiply all samples by three to avoid any
divisibility condition. Threshold ties select the lower index.
-/

inductive Code where
  | low | innerLow | innerHigh | high

def digit : Code → Int
  | .low => 0
  | .innerLow => 1
  | .innerHigh => 2
  | .high => 3

def encode (s x : Int) :=
  if 2*x ≤ s then Code.low else
  if 2*x ≤ 3*s then Code.innerLow else
  if 2*x ≤ 5*s then Code.innerHigh else Code.high

def decode (l s : Int) (c : Code) := l + s*digit c

def quant (l s x : Int) := decode l s (encode s (x-l))

def err (l s x : Int) := mag (x - quant l s x)

def keep (recent : Bool) (l s x : Int) := if recent then x else quant l s x

theorem digit_bounds (c : Code) : 0 ≤ digit c ∧ digit c ≤ 3 := by
  cases c <;> decide

theorem distinct_levels {c d : Code} (h : digit c = digit d) : c = d := by
  cases c <;> cases d <;> first | rfl | contradiction

theorem lower_endpoint (l s : Int) : decode l s .low = l := by
  change l+s*0 = l
  rw [imul_zero, iadd_zero]

theorem grid_width (l s : Int) : decode l s .high - decode l s .low = 3*s :=
  poly_eq_of_norm (values [l, s])
    (var 0 + (var 1*3) - (var 0 + (var 1*0)))
    (3*var 1) rfl

theorem code_separation (l s : Int) (c d : Code) :
    decode l s c - decode l s d = s*(digit c-digit d) := by
  exact (show ∀ u v : Int, l+s*u-(l+s*v) = s*(u-v) from fun u v =>
    poly_eq_of_norm (values [l, s, u, v])
      (var 0 + (var 1*var 2) - (var 0 + (var 1*var 3)))
      (var 1*(var 2 - var 3)) rfl) _ _

theorem no_collision {l s : Int} {c d : Code} (hs : s ≠ 0)
    (h : decode l s c = decode l s d) : c = d :=
  distinct_levels (imul_cancel_ne_zero_af hs (iadd_left_cancel h))

theorem decode_in_group {s : Int} (hs : 0 ≤ s) (l : Int) (c : Code) :
    l ≤ decode l s c ∧ decode l s c ≤ l+3*s := by
  have h := digit_bounds c
  unfold decode
  rw [imul_comm 3]
  exact ⟨plus (imul_nonneg_af hs h.1), iadd_le_iadd_af (ile_refl_af _) (imul_le_left hs h.2)⟩

theorem code_order {s : Int} (hs : 0 < s) (l : Int) {c d : Code}
    (h : digit c < digit d) : decode l s c < decode l s d := by
  apply lt_of_gap
  rw [code_separation]
  exact imul_pos_af hs (gap_pos h)

theorem origin_shift (t l s x : Int) : quant (l+t) s (x+t) = quant l s x + t := by
  unfold quant decode
  rw [show x+t-(l+t) = x-l from poly_eq_of_norm (values [x, t, l])
      (var 0 + var 1 - (var 2 + var 1))
      (var 0 - var 2) rfl, iadd_assoc, iadd_comm t, iadd_assoc]

theorem offset_error (t l s x : Int) : err (l+t) s (x+t) = err l s x := by
  unfold err
  rw [origin_shift, show ∀ y : Int, x+t-(y+t)=x-y from fun y => poly_eq_of_norm (values [x, t, y])
        (var 0 + var 1 - (var 2 + var 1))
        (var 0 - var 2) rfl]

theorem constant_group (l x : Int) : quant l 0 x = l := by
  unfold quant decode
  rw [izero_mul, iadd_zero]

def affine (s z q : Int) := s*(q - z)

theorem zero_point_exact (s z : Int) :
    affine s z z = 0 :=
  poly_eq_of_norm (values [s, z])
    (var 0*(var 1 - var 1))
    0 rfl

theorem point_floor (s z : Int) :
    affine s z 0 = -s*z :=
  poly_eq_of_norm (values [s, z])
    (var 0*(0 - var 1))
    (-var 0*var 1) rfl

theorem point_ceiling (s z : Int) :
    affine s z 3 = 3*s - (s*z) :=
  poly_eq_of_norm (values [s, z])
    (var 0*(3 - var 1))
    (3*var 0 - (var 0*var 1)) rfl

theorem asymmetric_range (s z : Int) :
    affine s z 3 - affine s z 0 = 3*s :=
  poly_eq_of_norm (values [s, z])
    (var 0*(3 - var 1) - (var 0*(0 - var 1)))
    (3*var 0) rfl

theorem change_zero_point (s z h q : Int) :
    affine s (z + h) q - affine s z q = -s*h :=
  poly_eq_of_norm (values [s, z, h, q])
    (var 0*(var 3 - (var 1 + var 2)) - (var 0*(var 3 - var 1)))
    (-var 0*var 2) rfl

theorem co_shift_zero (s z h q : Int) :
    affine s (z + h) (q + h) = affine s z q :=
  poly_eq_of_norm (values [s, z, h, q])
    (var 0*(var 3 + var 2 - (var 1 + var 2)))
    (var 0*(var 3 - var 1)) rfl

theorem affine_distance (s z q r : Int) :
    affine s z q - affine s z r = s*(q - r) :=
  poly_eq_of_norm (values [s, z, q, r])
    (var 0*(var 2 - var 1) - (var 0*(var 3 - var 1)))
    (var 0*(var 2 - var 3)) rfl

theorem mirrored_code (s z q : Int) :
    affine s (3 - z) (3 - q) = -(affine s z q) :=
  poly_eq_of_norm (values [s, z, q])
    (var 0*(3 - var 2 - (3 - var 1)))
    (-(var 0*(var 2 - var 1))) rfl

theorem asymmetric_dot (s z q t w r : Int) :
    affine s z q*affine t w r = s*t*(q*r - (z*r) - (w*q) + (z*w)) :=
  poly_eq_of_norm (values [s, z, q, t, w, r])
    (var 0*(var 2 - var 1)*(var 3*(var 5 - var 4)))
    (var 0*var 3*(var 2*var 5 - (var 1*var 5) - (var 4*var 2) + (var 1*var 4))) rfl

theorem zero_bias_product (s z q t w r : Int) :
    affine s z q*affine t w r - (s*t*q*r) = s*t*(z*w - (z*r) - (w*q)) :=
  poly_eq_of_norm (values [s, z, q, t, w, r])
    (var 0*(var 2 - var 1)*(var 3*(var 5 - var 4)) - (var 0*var 3*var 2*var 5))
    (var 0*var 3*(var 1*var 4 - (var 1*var 5) - (var 4*var 2))) rfl

theorem calibration_residual (s h z k q : Int) :
    affine (s + h) (z + k) q - affine s z q = h*(q - z) - ((s + h)*k) :=
  poly_eq_of_norm (values [s, h, z, k, q])
    ((var 0 + var 1)*(var 4 - (var 2 + var 3)) - (var 0*(var 4 - var 2)))
    (var 1*(var 4 - var 2) - ((var 0 + var 1)*var 3)) rfl

theorem affine_grid (s z : Int) (c : Code) :
    affine s z (digit c) = decode (affine s z 0) s c := by
  exact (show ∀ q : Int, affine s z q = affine s z 0 + s*q from fun q =>
    poly_eq_of_norm (values [s, z, q])
      (var 0*(var 2 - var 1))
      (var 0*(0 - var 1) + (var 0*var 2)) rfl) _

theorem affine_extrema {s : Int} (hs : 0 ≤ s) (z : Int) (c : Code) :
    affine s z 0 ≤ affine s z (digit c) ∧ affine s z (digit c) ≤ affine s z 3 := by
  rw [affine_grid, show affine s z 3 = affine s z 0+3*s from
    poly_eq_of_norm (values [s, z])
      (var 0*(3 - var 1))
      (var 0*(0 - var 1) + (3*var 0)) rfl]
  exact decode_in_group hs _ _

theorem lower_cell {s x : Int} (h : 2*x ≤ s) : encode s x = .low := ite_eq_left h

theorem upper_cell {s x : Int} (h : 5*s < 2*x) (hs : 0 ≤ s) : encode s x = .high := by
  have e : s ≤ 3*s := by
    have t := imul_le_right hs (by decide : (1 : Int) ≤ 3)
    rw [ione_mul] at t
    exact t
  have k := imul_le_right hs (by decide : (3 : Int) ≤ 5)
  unfold encode
  rw [ite_eq_right (fun g => exclude_le h (ile_trans_af g (ile_trans_af e k))),
      ite_eq_right (fun g => exclude_le h (ile_trans_af g k)), ite_eq_right (exclude_le h)]

theorem min_preserved {s : Int} (hs : 0 ≤ s) (l : Int) : quant l s l = l := by
  unfold quant
  rw [isub_self, lower_cell (by rw [imul_zero]; exact hs), lower_endpoint]

theorem max_preserved {s : Int} (hs : 0 < s) (l : Int) : quant l s (l+3*s) = l+3*s := by
  have h : 5*s < 2*(l+3*s-l) := by
    apply lt_of_gap
    rw [show 2*(l+3*s-l)-5*s = s from poly_eq_of_norm (values [l, s])
        (2*(var 0 + (3*var 1) - var 0) - (5*var 1))
        (var 1) rfl]
    exact hs
  unfold quant
  rw [upper_cell h (pos_nonneg hs)]
  exact congrArg (l + ·) (imul_comm s 3)

private theorem cell_distance {s x q : Int} (h : 2*x ≤ 2*(s*q)+s)
    (k : 2*(s*q) ≤ 2*x+s) : 2*mag (x-s*q) ≤ s := by
  have h1 : 2*(x-s*q) ≤ s := by
    apply cancel_add (a := 2*(s*q))
    rw [show 2*(s*q)+2*(x-s*q) = 2*x from poly_eq_of_norm (values [s, q, x])
        (2*(var 0*var 1) + (2*(var 2 - (var 0*var 1))))
        (2*var 2) rfl]
    exact h
  have h2 : 2*(-(x-s*q)) ≤ s := by
    apply cancel_add (a := 2*x)
    rw [show 2*x+2*(-(x-s*q)) = 2*(s*q) from poly_eq_of_norm (values [x, s, q])
        (2*var 0 + (2*(-(var 0 - (var 1*var 2)))))
        (2*(var 1*var 2)) rfl]
    exact k
  rcases ile_total 0 (x-s*q) with e|e
  · rw [mag_of_pos e]; exact h1
  · rw [mag_of_neg e]; exact h2

theorem two_bit_radius {s x : Int} (hl : 0 ≤ x) (hu : x ≤ 3*s) :
    2*mag (x-s*digit (encode s x)) ≤ s := by
  have hs : 0 ≤ s := by
    have h := ile_trans_af hl hu
    have e : s ≤ 0 ∨ 0 ≤ s := ile_total _ _
    rcases e with g|g
    · have a := iadd_le_iadd_af g g
      have b := iadd_le_iadd_af (ile_refl_af s) a
      rw [show s+(s+s)=3*s from poly_eq_of_norm (values [s])
          (var 0 + (var 0 + var 0))
          (3*var 0) rfl, iadd_zero, iadd_zero] at b
      exact ile_trans_af h b
    · exact g
  unfold encode
  by_cases a : 2*x ≤ s
  · rw [ite_eq_left a]
    apply cell_distance
    change 2*x ≤ 2*(s*0)+s
    rw [imul_zero, imul_zero, izero_add]
    exact a
    change 2*(s*0) ≤ 2*x+s
    rw [imul_zero, imul_zero]
    exact ile_add_nonneg (imul_nonneg_af (by decide) hl) hs
  rw [ite_eq_right a]
  by_cases b : 2*x ≤ 3*s
  · rw [ite_eq_left b]
    apply cell_distance
    change 2*x ≤ 2*(s*1)+s
    rw [show 2*(s*1)+s = 3*s from poly_eq_of_norm (values [s])
        (2*(var 0*1) + var 0)
        (3*var 0) rfl]
    exact b
    change 2*(s*1) ≤ 2*x+s
    rw [show 2*(s*1) = 1*s+s from poly_eq_of_norm (values [s])
        (2*(var 0*1))
        (1*var 0 + var 0) rfl]
    rw [ione_mul]
    exact iadd_le_iadd_af (reverse a) (ile_refl_af _)
  rw [ite_eq_right b]
  by_cases c : 2*x ≤ 5*s
  · rw [ite_eq_left c]
    apply cell_distance
    change 2*x ≤ 2*(s*2)+s
    rw [show 2*(s*2)+s = 5*s from poly_eq_of_norm (values [s])
        (2*(var 0*2) + var 0)
        (5*var 0) rfl]
    exact c
    change 2*(s*2) ≤ 2*x+s
    rw [show 2*(s*2) = 3*s+s from poly_eq_of_norm (values [s])
        (2*(var 0*2))
        (3*var 0 + var 0) rfl]
    exact iadd_le_iadd_af (reverse b) (ile_refl_af _)
  rw [ite_eq_right c]
  apply cell_distance
  change 2*x ≤ 2*(s*3)+s
  exact ile_trans_af (imul_le_left (by decide) hu)
    (by rw [imul_comm 3]; exact plus hs)
  change 2*(s*3) ≤ 2*x+s
  rw [show 2*(s*3) = 5*s+s from poly_eq_of_norm (values [s])
        (2*(var 0*3))
        (5*var 0 + var 0) rfl]
  exact iadd_le_iadd_af (reverse c) (ile_refl_af _)

theorem lane_bound {l s x : Int} (hl : l ≤ x) (hu : x ≤ l+3*s) : 2*err l s x ≤ s := by
  have h : x-l ≤ 3*s := by
    apply cancel_add (a := l)
    rw [show l+(x-l) = x from poly_eq_of_norm (values [l, x])
        (var 0 + (var 1 - var 0))
        (var 1) rfl]
    exact hu
  unfold err quant decode
  rw [show ∀ y : Int, x-(l+y) = x-l-y from fun y => poly_eq_of_norm (values [x, l, y])
        (var 0 - (var 1 + var 2))
        (var 0 - var 1 - var 2) rfl]
  exact two_bit_radius (isub_nonneg_of_le hl) h

theorem lane_square_bound {l s x : Int} (hl : l ≤ x) (hu : x ≤ l+3*s) :
    4*sq (x-quant l s x) ≤ sq s := by
  have h := lane_bound hl hu
  have p : 0 ≤ 2*err l s x := imul_nonneg_af (by decide) (mag_nonnegative _)
  have k := ile_trans_af (imul_le_left p h) (imul_le_right (ile_trans_af p h) h)
  rw [show ∀ y : Int, 2*y*(2*y)=4*sq y from fun y => poly_eq_of_norm (values [y])
        (2*var 0*(2*var 0))
        (4*(var 0*var 0)) rfl] at k
  unfold err at k
  rw [mag_square] at k
  exact k

theorem radius_attained {r : Int} (hr : 0 ≤ r) (l : Int) :
    2*err l (2*r) (l+r) = 2*r := by
  unfold err quant
  have h : l+r-l = r := poly_eq_of_norm (values [l, r])
      (var 0 + var 1 - var 0)
      (var 1) rfl
  rw [h, lower_cell (ile_refl_af _), lower_endpoint, h, mag_of_pos hr]

theorem residual_exact (l s x : Int) : x-keep true l s x = 0 := by
  rw [keep, ite_eq_left rfl, isub_self]

theorem residual_zero_loss (l s x : Int) : sq (x-keep true l s x) = 0 := by
  rw [residual_exact]
  rfl

theorem buffer_dominance (b : Bool) (l s x : Int) :
    sq (x-keep b l s x) ≤ sq (x-quant l s x) := by
  cases b with
  | false => exact ile_refl_af _
  | true => rw [residual_zero_loss]; exact isq_nonneg_af _

theorem buffered_lane (b : Bool) {l s x : Int} (hl : l ≤ x) (hu : x ≤ l+3*s) :
    4*sq (x-keep b l s x) ≤ sq s :=
  ile_trans_af (imul_le_left (by decide) (buffer_dominance _ _ _ _)) (lane_square_bound hl hu)

variable {I J : Type}

theorem group_error (is : List I) (x l s : I → Int) (b : I → Bool)
    (hl : ∀ i, l i ≤ x i) (hu : ∀ i, x i ≤ l i+3*s i) :
    4*total is (fun i => sq (x i-keep (b i) (l i) (s i) (x i))) ≤ total is (fun i => sq (s i)) := by
  rw [← total_scale]
  exact total_mono is fun i => buffered_lane _ (hl i) (hu i)

def keyLoss (ts : List I) (cs : List J) (x : I → J → Int) (l s : J → Int) (b : I → Bool) :=
  total cs fun c => total ts fun t => sq (x t c-keep (b t) (l c) (s c) (x t c))

def valueLoss (ts : List I) (cs : List J) (x : I → J → Int) (l s : I → Int) (b : I → Bool) :=
  total ts fun t => total cs fun c => sq (x t c-keep (b t) (l t) (s t) (x t c))

theorem key_channel_error (ts : List I) (cs : List J) (x : I → J → Int)
    (l s : J → Int) (b : I → Bool) (hl : ∀ t c, l c ≤ x t c) (hu : ∀ t c, x t c ≤ l c+3*s c) :
    4*keyLoss ts cs x l s b ≤ total cs (fun c => total ts fun _ => sq (s c)) := by
  unfold keyLoss
  rw [← total_scale]
  exact total_mono cs fun c => group_error ts (fun t => x t c) (fun _ => l c)
    (fun _ => s c) b (fun t => hl t c) (fun t => hu t c)

theorem value_token_error (ts : List I) (cs : List J) (x : I → J → Int)
    (l s : I → Int) (b : I → Bool) (hl : ∀ t c, l t ≤ x t c) (hu : ∀ t c, x t c ≤ l t+3*s t) :
    4*valueLoss ts cs x l s b ≤ total ts (fun t => total cs fun _ => sq (s t)) := by
  unfold valueLoss
  rw [← total_scale]
  exact total_mono ts fun t => group_error cs (x t) (fun _ => l t)
    (fun _ => s t) (fun _ => b t) (hl t) (hu t)

theorem residual_keys (ts : List I) (cs : List J) (x : I → J → Int) (l s : J → Int) :
    keyLoss ts cs x l s (fun _ => true) = 0 := by
  apply Eq.trans _ (total_zero cs)
  apply total_congr
  intro c
  exact (total_congr ts (fun t => residual_zero_loss (l c) (s c) (x t c))).trans (total_zero ts)

theorem residual_values (ts : List I) (cs : List J) (x : I → J → Int) (l s : I → Int) :
    valueLoss ts cs x l s (fun _ => true) = 0 := by
  apply Eq.trans _ (total_zero ts)
  apply total_congr
  intro t
  exact (total_congr cs (fun c => residual_zero_loss (l t) (s t) (x t c))).trans (total_zero cs)

theorem more_history (is : List I) (x l s : I → Int) (b c : I → Bool)
    (h : ∀ i, b i = true → c i = true) :
    total is (fun i => sq (x i-keep (c i) (l i) (s i) (x i))) ≤
      total is (fun i => sq (x i-keep (b i) (l i) (s i) (x i))) := by
  apply total_mono
  intro i
  cases e : b i with
  | false => exact buffer_dominance _ _ _ _
  | true => rw [h i e]; exact ile_refl_af _

/-! Two tokens differ by a common offset of 3u. Their three channels
are spaced at 0, r and 3s. If 0 < 2r ≤ s, row quantization incurs
error r in the middle channel, even for very large outlier spread.
Both endpoints of each column are representable. -/

inductive Lane where
  | base | mid | outlier

def position (r s : Int) : Lane → Int
  | .base => 0
  | .mid => r
  | .outlier => 3*s

def keys (r s u : Int) (t : Bool) (c : Lane) := (if t then 3*u else 0) + position r s c

def lanes := [Lane.base, .mid, .outlier]

theorem middle_bias {r s : Int} (h : 2*r ≤ s) (l : Int) :
    l+r-quant l s (l+r) = r := by
  unfold quant
  have e : l+r-l = r := poly_eq_of_norm (values [l, r])
      (var 0 + var 1 - var 0)
      (var 1) rfl
  rw [e, lower_cell h, lower_endpoint, e]

theorem row_distortion {r s : Int} (hs : 0 < s) (h : 2*r ≤ s) (l : Int) :
    total lanes (fun c => sq (l+position r s c-quant l s (l+position r s c))) = sq r := by
  change sq (l+0-quant l s (l+0)) + (sq (l+r-quant l s (l+r)) +
    (sq (l+3*s-quant l s (l+3*s)) + 0)) = sq r
  rw [iadd_zero l, min_preserved (pos_nonneg hs), max_preserved hs, middle_bias h, isub_self,
    isub_self, show sq 0 = 0 from rfl, izero_add, izero_add, iadd_zero]

theorem column_distortion {u : Int} (hu : 0 < u) (r s : Int) :
    keyLoss [false,true] lanes (keys r s u) (position r s) (fun _ => u) (fun _ => false) = 0 := by
  apply Eq.trans _ (total_zero lanes)
  apply total_congr
  intro c
  have h (l : Int) : sq (0+l-quant l u (0+l)) + (sq (3*u+l-quant l u (3*u+l)) + 0) = 0 := by
    rw [izero_add, imul_comm 3, iadd_comm (u*3), imul_comm u, min_preserved (pos_nonneg hu),
      max_preserved hu, isub_self, isub_self]
    rfl
  exact h (position r s c)

theorem token_distortion {r s : Int} (hs : 0 < s) (h : 2*r ≤ s) (u : Int) :
    valueLoss [false,true] lanes (keys r s u) (fun t => if t then 3*u else 0)
      (fun _ => s) (fun _ => false) = 2*sq r := by
  have e := congr (congrArg (fun x y : Int => x+(y+0))
    (row_distortion hs h 0)) (row_distortion hs h (3*u))
  rw [iadd_zero (sq r), ← itwo_mul] at e
  exact e

theorem key_separation {r s u : Int} (hu : 0 < u) (hr : 0 < r)
    (hs : 0 < s) (h : 2*r ≤ s) :
    keyLoss [false,true] lanes (keys r s u) (position r s) (fun _ => u) (fun _ => false) <
      valueLoss [false,true] lanes (keys r s u) (fun t => if t then 3*u else 0)
        (fun _ => s) (fun _ => false) := by
  rw [column_distortion hu, token_distortion hs h]
  exact imul_pos_af (by decide) (imul_pos_af hr hr)

def scatter (x y z : Int) := sq (x - y) + sq (y - z) + sq (z - x)

theorem variance_identity (x y z : Int) :
    scatter x y z = 3*(sq x + sq y + sq z) - sq (x + y + z) :=
  poly_eq_of_norm (values [x, y, z])
    ((var 0 - var 1)*(var 0 - var 1) + ((var 1 - var 2)*(var 1 - var 2)) + ((var 2 - var 0)*(var 2 - var
      0)))
    (3*(var 0*var 0 + (var 1*var 1) + (var 2*var 2)) - ((var 0 + var 1 + var 2)*(var 0 + var 1 + var
      2))) rfl

theorem variance_offset (x t y z : Int) :
    scatter (x + t) (y + t) (z + t) = scatter x y z :=
  poly_eq_of_norm (values [x, t, y, z])
    ((var 0 + var 1 - (var 2 + var 1))*(var 0 + var 1 - (var 2 + var 1)) + ((var 2 + var 1 - (var 3 +
      var 1))*(var 2 + var 1 - (var 3 + var 1))) + ((var 3 + var 1 - (var 0 + var 1))*(var 3 + var 1
      - (var 0 + var 1))))
    ((var 0 - var 2)*(var 0 - var 2) + ((var 2 - var 3)*(var 2 - var 3)) + ((var 3 - var 0)*(var 3 - var
      0))) rfl

theorem channel_pair_variance (x u : Int) :
    sq (x + (3*u) - x) = 9*sq u :=
  poly_eq_of_norm (values [x, u])
    ((var 0 + (3*var 1) - var 0)*(var 0 + (3*var 1) - var 0))
    (9*(var 1*var 1)) rfl

theorem row_scatter (r s : Int) :
    scatter 0 r (3*s) = 2*sq r - (6*r*s) + (18*sq s) :=
  poly_eq_of_norm (values [r, s])
    ((0 - var 0)*(0 - var 0) + ((var 0 - (3*var 1))*(var 0 - (3*var 1))) + ((3*var 1 - 0)*(3*var 1 -
      0)))
    (2*(var 0*var 0) - (6*var 0*var 1) + (18*(var 1*var 1))) rfl

theorem outlier_floor (r s : Int) :
    2*scatter 0 r (3*s) = 27*sq s + sq (2*r - (3*s)) :=
  poly_eq_of_norm (values [r, s])
    (2*((0 - var 0)*(0 - var 0) + ((var 0 - (3*var 1))*(var 0 - (3*var 1))) + ((3*var 1 - 0)*(3*var 1 -
      0))))
    (27*(var 1*var 1) + ((2*var 0 - (3*var 1))*(2*var 0 - (3*var 1)))) rfl

theorem variance_floor (s r : Int) :
    27*sq s ≤ 2*scatter 0 r (3*s) := by
  apply ile_of_sub_nonneg
  have e : 2*scatter 0 r (3*s) - (27*sq s) = sq (2*r - (3*s)) :=
    poly_eq_of_norm (values [r, s])
      (2*((0 - var 0)*(0 - var 0) + ((var 0 - (3*var 1))*(var 0 - (3*var 1))) + ((3*var 1 - 0)*(3*var 1 -
        0))) - (27*(var 1*var 1)))
      ((2*var 0 - (3*var 1))*(2*var 0 - (3*var 1))) rfl
  rw [e]
  exact isq_nonneg_af _

theorem variance_dominates {s u : Int} (hu : 0 < u) (hs : 2*u < s) (r : Int) :
    9*sq (3*u) < 4*scatter 0 r (3*s) := by
  apply lt_of_gap

  have e : 4*scatter 0 r (3*s)-9*sq (3*u) =
      36*(s-2*u)*((s-2*u)+4*u)+63*sq u+(4*sq (3*s-r)+4*sq r) :=
    poly_eq_of_norm (values [r, s, u])
    (4*((0 - var 0)*(0 - var 0) + ((var 0 - (3*var 1))*(var 0 - (3*var 1))) + ((3*var 1 - 0)*(3*var 1 -
      0))) - (9*(3*var 2*(3*var 2))))
    (36*(var 1 - (2*var 2))*(var 1 - (2*var 2) + (4*var 2)) + (63*(var 2*var 2)) + (4*((3*var 1 - var
      0)*(3*var 1 - var 0)) + (4*(var 0*var 0)))) rfl
  rw [e]
  exact ilt_add_pos_nonneg (ilt_add_nonneg_pos
    (imul_nonneg_af (imul_nonneg_af (by decide) (pos_nonneg (gap_pos hs)))
      (ile_add_nonneg (pos_nonneg (gap_pos hs)) (imul_nonneg_af (by decide) (pos_nonneg hu))))
    (imul_pos_af (by decide) (imul_pos_af hu hu)))
    (ile_add_nonneg (imul_nonneg_af (by decide) (isq_nonneg_af _))
      (imul_nonneg_af (by decide) (isq_nonneg_af _)))

/-- Normalizing scatter by 3² for a row and by 2² for a column
gives the variance comparison on the left. The small nonzero
displacement ensures the interior point misses the row grid. -/
theorem variance_separation {r s u : Int} (hu : 0 < u) (hs : 2*u < s)
    (hr : 0 < r) (h : 2*r ≤ s) :
    9*sq (3*u) < 4*scatter 0 r (3*s) ∧
    keyLoss [false,true] lanes (keys r s u) (position r s) (fun _ => u) (fun _ => false) <
      valueLoss [false,true] lanes (keys r s u) (fun t => if t then 3*u else 0)
        (fun _ => s) (fun _ => false) := by
  have p := ilt_add_pos_nonneg (imul_pos_af (by decide : (0 : Int) < 2) hu)
    (pos_nonneg (gap_pos hs))
  rw [Int.sub_eq_add_neg, iadd_comm (2*u), iadd_assoc, iadd_neg_left, iadd_zero] at p
  exact ⟨variance_dominates hu hs r, key_separation hu hr p h⟩

/-! ## Sylvester butterflies for QuaRot and SpinQuant

Nested pairs give fixed-size vectors without index proofs. The first
coordinate is the DC component. The adjoint identities together with
the scaled dot laws give HᵀH = nI on arbitrary input pairs.
-/

theorem butterfly_dot (x y u v : Int) :
    (x + y)*(u + v) + ((x - y)*(u - v)) = 2*(x*u + (y*v)) :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0 + var 1)*(var 2 + var 3) + ((var 0 - var 1)*(var 2 - var 3)))
    (2*(var 0*var 2 + (var 1*var 3))) rfl

theorem butterfly_adjoint (x y u v : Int) :
    (x + y)*u + ((x - y)*v) = x*(u + v) + (y*(u - v)) :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0 + var 1)*var 2 + ((var 0 - var 1)*var 3))
    (var 0*(var 2 + var 3) + (var 1*(var 2 - var 3))) rfl

theorem butterfly_recover_sum (x y : Int) :
    x + y + (x - y) = 2*x :=
  poly_eq_of_norm (values [x, y])
    (var 0 + var 1 + (var 0 - var 1))
    (2*var 0) rfl

theorem butterfly_recover_difference (x y : Int) :
    x + y - (x - y) = 2*y :=
  poly_eq_of_norm (values [x, y])
    (var 0 + var 1 - (var 0 - var 1))
    (2*var 1) rfl

theorem butterfly_perturbation (x y a b : Int) :
    sq (x + y - a) + sq (x - y - b) = 2*(sq x + sq y) + sq a + sq b - (2*(x*(a + b) + (y*(a - b)))) :=
  poly_eq_of_norm (values [x, y, a, b])
    ((var 0 + var 1 - var 2)*(var 0 + var 1 - var 2) + ((var 0 - var 1 - var 3)*(var 0 - var 1 - var
      3)))
    (2*(var 0*var 0 + (var 1*var 1)) + (var 2*var 2) + (var 3*var 3) - (2*(var 0*(var 2 + var 3) + (var
      1*(var 2 - var 3))))) rfl

theorem sum_energy (x y : Int) :
    sq (x + y) ≤ 2*(sq x + sq y) := by
  apply ile_of_sub_nonneg
  have e : 2*(sq x + sq y) - sq (x + y) = sq (x - y) :=
    poly_eq_of_norm (values [x, y])
      (2*(var 0*var 0 + (var 1*var 1)) - ((var 0 + var 1)*(var 0 + var 1)))
      ((var 0 - var 1)*(var 0 - var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

theorem difference_energy (x y : Int) :
    sq (x - y) ≤ 2*(sq x + sq y) := by
  apply ile_of_sub_nonneg
  have e : 2*(sq x + sq y) - sq (x - y) = sq (x + y) :=
    poly_eq_of_norm (values [x, y])
      (2*(var 0*var 0 + (var 1*var 1)) - ((var 0 - var 1)*(var 0 - var 1)))
      ((var 0 + var 1)*(var 0 + var 1)) rfl
  rw [e]
  exact isq_nonneg_af _

def upper (x y : Int) := if x ≤ y then y else x

theorem upper_left (x y : Int) : x ≤ upper x y := by
  by_cases h : x ≤ y
  · unfold upper; rw [ite_eq_left h]; exact h
  · unfold upper; rw [ite_eq_right h]; exact ile_refl_af _

theorem upper_right (x y : Int) : y ≤ upper x y := by
  by_cases h : x ≤ y
  · unfold upper; rw [ite_eq_left h]; exact ile_refl_af _
  · unfold upper; rw [ite_eq_right h]; exact reverse h

theorem upper_bound {x y z : Int} (h : x ≤ z) (k : y ≤ z) : upper x y ≤ z := by
  by_cases e : x ≤ y
  · unfold upper; rw [ite_eq_left e]; exact k
  · unfold upper; rw [ite_eq_right e]; exact h

abbrev V2 := Int × Int

def dot2 (x y : V2) := x.1 * y.1 + x.2 * y.2

def add2 (x y : V2) : V2 := (x.1 + y.1, x.2 + y.2)

def sub2 (x y : V2) : V2 := (x.1 - y.1, x.2 - y.2)

def scale2 (s : Int) (x : V2) : V2 := (s * x.1, s * x.2)

def walsh2 (x : V2) : V2 :=
  (x.1 + x.2, x.1 - x.2)

def peakSq2 (x : V2) := upper (sq x.1) (sq x.2)

theorem dot2_add (x y z : V2) :
    dot2 (add2 x y) z = dot2 x z + dot2 y z := by
  unfold dot2 add2
  rw [iadd_mul, iadd_mul, iadd_four_swap]

theorem dot2_sub (x y z : V2) :
    dot2 (sub2 x y) z = dot2 x z - dot2 y z := by
  unfold dot2 sub2
  rw [isub_mul, isub_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_four_swap, ← ineg_add, Int.sub_eq_add_neg]

theorem dot2_symmetry (x y : V2) : dot2 x y = dot2 y x := by
  unfold dot2
  rw [imul_comm x.1, imul_comm x.2]

theorem dot2_scale (s : Int) (x y : V2) :
    dot2 (scale2 s x) y = s*dot2 x y := by
  change (s * x.1) * y.1 + (s * x.2) * y.2 = _
  rw [imul_assoc, imul_assoc s x.2, ← imul_add]
  rfl

theorem walsh2_adjoint (x y : V2) : dot2 (walsh2 x) y = dot2 x (walsh2 y) :=
  butterfly_adjoint _ _ _ _

theorem walsh2_inner (x y : V2) : dot2 (walsh2 x) (walsh2 y) = 2*dot2 x y :=
  butterfly_dot _ _ _ _

theorem walsh2_orthogonal (x y : V2) :
    dot2 x (walsh2 (walsh2 y)) = 2*dot2 x y := by
  rw [← walsh2_adjoint, walsh2_inner]

theorem walsh2_energy (x : V2) :
    dot2 (walsh2 x) (walsh2 x) = 2*dot2 x x := walsh2_inner x x

def impulse2 : V2 := (1, 0)
def flat2 : V2 := (1, 1)

theorem impulse2_spread : walsh2 impulse2 = flat2 := rfl

theorem flat2_concentration : walsh2 flat2 = scale2 2 impulse2 := rfl

theorem peak2_flattening :
    peakSq2 (walsh2 impulse2) * dot2 impulse2 impulse2 * 2 =
      peakSq2 impulse2 * dot2 (walsh2 impulse2) (walsh2 impulse2) ∧
    peakSq2 (walsh2 impulse2) = 1 ∧ dot2 impulse2 impulse2 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

abbrev V4 := V2 × V2

def dot4 (x y : V4) := dot2 x.1 y.1 + dot2 x.2 y.2

def add4 (x y : V4) : V4 := (add2 x.1 y.1, add2 x.2 y.2)

def sub4 (x y : V4) : V4 := (sub2 x.1 y.1, sub2 x.2 y.2)

def scale4 (s : Int) (x : V4) : V4 := (scale2 s x.1, scale2 s x.2)

def walsh4 (x : V4) : V4 :=
  (add2 (walsh2 x.1) (walsh2 x.2), sub2 (walsh2 x.1) (walsh2 x.2))

def peakSq4 (x : V4) := upper (peakSq2 x.1) (peakSq2 x.2)

theorem dot4_add (x y z : V4) :
    dot4 (add4 x y) z = dot4 x z + dot4 y z := by
  change dot2 (add2 x.1 y.1) z.1 + dot2 (add2 x.2 y.2) z.2 = _
  rw [dot2_add, dot2_add, iadd_four_swap]
  rfl

theorem dot4_sub (x y z : V4) :
    dot4 (sub4 x y) z = dot4 x z - dot4 y z := by
  change dot2 (sub2 x.1 y.1) z.1 + dot2 (sub2 x.2 y.2) z.2 = _
  rw [dot2_sub, dot2_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_four_swap, ← ineg_add]
  rfl

theorem dot4_symmetry (x y : V4) : dot4 x y = dot4 y x := by
  unfold dot4
  rw [dot2_symmetry x.1, dot2_symmetry x.2]

theorem dot4_scale (s : Int) (x y : V4) :
    dot4 (scale4 s x) y = s*dot4 x y := by
  change dot2 (scale2 s x.1) y.1 + dot2 (scale2 s x.2) y.2 = _
  rw [dot2_scale, dot2_scale, ← imul_add]
  rfl

theorem walsh4_adjoint (x y : V4) : dot4 (walsh4 x) y = dot4 x (walsh4 y) := by
  change dot2 (add2 (walsh2 x.1) (walsh2 x.2)) y.1 +
      dot2 (sub2 (walsh2 x.1) (walsh2 x.2)) y.2 = _
  rw [dot4_symmetry x, dot2_add, dot2_sub]
  change _ = dot2 (add2 (walsh2 y.1) (walsh2 y.2)) x.1 +
      dot2 (sub2 (walsh2 y.1) (walsh2 y.2)) x.2
  rw [dot2_add, dot2_sub, walsh2_adjoint x.1, walsh2_adjoint x.2,
      walsh2_adjoint x.1, walsh2_adjoint x.2, dot2_symmetry x.1, dot2_symmetry x.2,
      dot2_symmetry x.1, dot2_symmetry x.2, Int.sub_eq_add_neg, iadd_four_swap]
  rfl

private theorem butterfly4 (x y u v : V2) :
    dot2 (add2 x y) (add2 u v) + dot2 (sub2 x y) (sub2 u v) =
      2*(dot2 x u + dot2 y v) := by
  rw [dot2_add, dot2_sub, dot2_symmetry x, dot2_symmetry y, dot2_symmetry x,
    dot2_symmetry y, dot2_add, dot2_add, dot2_sub, dot2_sub,
    dot2_symmetry x, dot2_symmetry y]
  exact (show ∀ a b c d : Int, a+b+(c+d)+(a-b-(c-d)) = 2*(a+d) from fun a b c d =>
    poly_eq_of_norm (values [a, b, c, d])
      (var 0 + var 1 + (var 2 + var 3) + (var 0 - var 1 - (var 2 - var 3)))
      (2*(var 0 + var 3)) rfl) _ _ _ _

theorem walsh4_inner (x y : V4) :
    dot4 (walsh4 x) (walsh4 y) = 4*dot4 x y := by
  have h := butterfly4 (walsh2 x.1) (walsh2 x.2) (walsh2 y.1) (walsh2 y.2)
  rw [walsh2_inner, walsh2_inner, ← imul_add, ← imul_assoc] at h
  exact h

theorem walsh4_orthogonal (x y : V4) :
    dot4 x (walsh4 (walsh4 y)) = 4*dot4 x y := by
  rw [← walsh4_adjoint, walsh4_inner]

theorem walsh4_energy (x : V4) :
    dot4 (walsh4 x) (walsh4 x) = 4*dot4 x x := walsh4_inner x x

def impulse4 : V4 := ((1, 0), (0, 0))
def flat4 : V4 := ((1, 1), (1, 1))

theorem impulse4_spread : walsh4 impulse4 = flat4 := rfl

theorem flat4_concentration : walsh4 flat4 = scale4 4 impulse4 := rfl

theorem peak4_flattening :
    peakSq4 (walsh4 impulse4) * dot4 impulse4 impulse4 * 4 =
      peakSq4 impulse4 * dot4 (walsh4 impulse4) (walsh4 impulse4) ∧
    peakSq4 (walsh4 impulse4) = 1 ∧ dot4 impulse4 impulse4 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

abbrev V8 := V4 × V4

def dot8 (x y : V8) := dot4 x.1 y.1 + dot4 x.2 y.2

def add8 (x y : V8) : V8 := (add4 x.1 y.1, add4 x.2 y.2)

def sub8 (x y : V8) : V8 := (sub4 x.1 y.1, sub4 x.2 y.2)

def scale8 (s : Int) (x : V8) : V8 := (scale4 s x.1, scale4 s x.2)

def walsh8 (x : V8) : V8 :=
  (add4 (walsh4 x.1) (walsh4 x.2), sub4 (walsh4 x.1) (walsh4 x.2))

def peakSq8 (x : V8) := upper (peakSq4 x.1) (peakSq4 x.2)

theorem dot8_add (x y z : V8) :
    dot8 (add8 x y) z = dot8 x z + dot8 y z := by
  change dot4 (add4 x.1 y.1) z.1 + dot4 (add4 x.2 y.2) z.2 = _
  rw [dot4_add, dot4_add, iadd_four_swap]
  rfl

theorem dot8_sub (x y z : V8) :
    dot8 (sub8 x y) z = dot8 x z - dot8 y z := by
  change dot4 (sub4 x.1 y.1) z.1 + dot4 (sub4 x.2 y.2) z.2 = _
  rw [dot4_sub, dot4_sub, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_four_swap, ← ineg_add]
  rfl

theorem dot8_symmetry (x y : V8) : dot8 x y = dot8 y x := by
  unfold dot8
  rw [dot4_symmetry x.1, dot4_symmetry x.2]

theorem dot8_scale (s : Int) (x y : V8) :
    dot8 (scale8 s x) y = s*dot8 x y := by
  change dot4 (scale4 s x.1) y.1 + dot4 (scale4 s x.2) y.2 = _
  rw [dot4_scale, dot4_scale, ← imul_add]
  rfl

theorem walsh8_adjoint (x y : V8) : dot8 (walsh8 x) y = dot8 x (walsh8 y) := by
  change dot4 (add4 (walsh4 x.1) (walsh4 x.2)) y.1 +
      dot4 (sub4 (walsh4 x.1) (walsh4 x.2)) y.2 = _
  rw [dot8_symmetry x, dot4_add, dot4_sub]
  change _ = dot4 (add4 (walsh4 y.1) (walsh4 y.2)) x.1 +
      dot4 (sub4 (walsh4 y.1) (walsh4 y.2)) x.2
  rw [dot4_add, dot4_sub, walsh4_adjoint x.1, walsh4_adjoint x.2,
      walsh4_adjoint x.1, walsh4_adjoint x.2, dot4_symmetry x.1, dot4_symmetry x.2,
      dot4_symmetry x.1, dot4_symmetry x.2, Int.sub_eq_add_neg, iadd_four_swap]
  rfl

private theorem butterfly8 (x y u v : V4) :
    dot4 (add4 x y) (add4 u v) + dot4 (sub4 x y) (sub4 u v) =
      2*(dot4 x u + dot4 y v) := by
  rw [dot4_add, dot4_sub, dot4_symmetry x, dot4_symmetry y, dot4_symmetry x,
    dot4_symmetry y, dot4_add, dot4_add, dot4_sub, dot4_sub,
    dot4_symmetry x, dot4_symmetry y]
  exact (show ∀ a b c d : Int, a+b+(c+d)+(a-b-(c-d)) = 2*(a+d) from fun a b c d =>
    poly_eq_of_norm (values [a, b, c, d])
      (var 0 + var 1 + (var 2 + var 3) + (var 0 - var 1 - (var 2 - var 3)))
      (2*(var 0 + var 3)) rfl) _ _ _ _

theorem walsh8_inner (x y : V8) :
    dot8 (walsh8 x) (walsh8 y) = 8*dot8 x y := by
  have h := butterfly8 (walsh4 x.1) (walsh4 x.2) (walsh4 y.1) (walsh4 y.2)
  rw [walsh4_inner, walsh4_inner, ← imul_add, ← imul_assoc] at h
  exact h

theorem walsh8_orthogonal (x y : V8) :
    dot8 x (walsh8 (walsh8 y)) = 8*dot8 x y := by
  rw [← walsh8_adjoint, walsh8_inner]

theorem walsh8_energy (x : V8) :
    dot8 (walsh8 x) (walsh8 x) = 8*dot8 x x := walsh8_inner x x

def impulse8 : V8 := (((1, 0), (0, 0)), ((0, 0), (0, 0)))
def flat8 : V8 := (((1, 1), (1, 1)), ((1, 1), (1, 1)))

theorem impulse8_spread : walsh8 impulse8 = flat8 := rfl

theorem flat8_concentration : walsh8 flat8 = scale8 8 impulse8 := rfl

theorem peak8_flattening :
    peakSq8 (walsh8 impulse8) * dot8 impulse8 impulse8 * 8 =
      peakSq8 impulse8 * dot8 (walsh8 impulse8) (walsh8 impulse8) ∧
    peakSq8 (walsh8 impulse8) = 1 ∧ dot8 impulse8 impulse8 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

/-! Peak energy is bounded by total energy. Testing the dot product
on the two coordinate subspaces also recovers the vector identity.
-/

theorem energy2_nonneg (x : V2) : 0 ≤ dot2 x x :=
  ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem peak2_bound (x : V2) : peakSq2 x ≤ dot2 x x := by
  apply upper_bound
  · exact ile_trans_af (ile_refl_af _) (plus (isq_nonneg_af x.2))
  · unfold dot2
    rw [iadd_comm]
    exact ile_trans_af (ile_refl_af _) (plus (isq_nonneg_af x.1))

theorem rotated_peak2 (x : V2) : peakSq2 (walsh2 x) ≤ 2*dot2 x x := by
  rw [← walsh2_energy]
  exact peak2_bound _

private theorem dot2_zero (x : V2) : dot2 x (0, 0) = 0 := by
  change x.1*0 + x.2*0 = 0
  rw [imul_zero, imul_zero]
  rfl

theorem dual2 {x y : V2} (h : ∀ z, dot2 x z = dot2 y z) : x = y := by
  have u : x.1*1+x.2*0 = y.1*1+y.2*0 := h (1,0)
  have v : x.1*0+x.2*1 = y.1*0+y.2*1 := h (0,1)
  rw [imul_one, imul_one, imul_zero, imul_zero, iadd_zero, iadd_zero] at u
  rw [imul_one, imul_one, imul_zero, imul_zero, izero_add, izero_add] at v
  exact Prod.ext u v

theorem walsh2_involution (x : V2) : walsh2 (walsh2 x) = scale2 2 x := by
  apply dual2
  intro z
  rw [walsh2_adjoint, walsh2_inner, dot2_scale]

theorem walsh2_injective {x y : V2} (h : walsh2 x = walsh2 y) : x = y := by
  apply dual2
  intro z
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [← walsh2_inner, ← walsh2_inner, h]

theorem energy4_nonneg (x : V4) : 0 ≤ dot4 x x :=
  ile_add_nonneg (energy2_nonneg _) (energy2_nonneg _)

theorem peak4_bound (x : V4) : peakSq4 x ≤ dot4 x x := by
  apply upper_bound
  · exact ile_trans_af (peak2_bound x.1) (plus (energy2_nonneg x.2))
  · unfold dot4
    rw [iadd_comm]
    exact ile_trans_af (peak2_bound x.2) (plus (energy2_nonneg x.1))

theorem rotated_peak4 (x : V4) : peakSq4 (walsh4 x) ≤ 4*dot4 x x := by
  rw [← walsh4_energy]
  exact peak4_bound _

private theorem dot4_zero (x : V4) : dot4 x ((0, 0), (0, 0)) = 0 := by
  change dot2 x.1 (0, 0) + dot2 x.2 (0, 0) = 0
  rw [dot2_zero, dot2_zero]
  rfl

theorem dual4 {x y : V4} (h : ∀ z, dot4 x z = dot4 y z) : x = y := by
  apply Prod.ext
  · apply dual2
    intro z
    have e : dot2 x.1 z + dot2 x.2 (0, 0) = dot2 y.1 z + dot2 y.2 (0, 0) :=
      h (z, (0, 0))
    rw [dot2_zero, dot2_zero] at e
    exact iadd_right_cancel e
  · apply dual2
    intro z
    have e : dot2 x.1 (0, 0) + dot2 x.2 z = dot2 y.1 (0, 0) + dot2 y.2 z :=
      h ((0, 0), z)
    rw [dot2_zero, dot2_zero] at e
    exact iadd_left_cancel e

theorem walsh4_involution (x : V4) : walsh4 (walsh4 x) = scale4 4 x := by
  apply dual4
  intro z
  rw [walsh4_adjoint, walsh4_inner, dot4_scale]

theorem walsh4_injective {x y : V4} (h : walsh4 x = walsh4 y) : x = y := by
  apply dual4
  intro z
  apply imul_cancel_ne_zero_af (k := 4) (by decide)
  rw [← walsh4_inner, ← walsh4_inner, h]

theorem energy8_nonneg (x : V8) : 0 ≤ dot8 x x :=
  ile_add_nonneg (energy4_nonneg _) (energy4_nonneg _)

theorem peak8_bound (x : V8) : peakSq8 x ≤ dot8 x x := by
  apply upper_bound
  · exact ile_trans_af (peak4_bound x.1) (plus (energy4_nonneg x.2))
  · unfold dot8
    rw [iadd_comm]
    exact ile_trans_af (peak4_bound x.2) (plus (energy4_nonneg x.1))

theorem rotated_peak8 (x : V8) : peakSq8 (walsh8 x) ≤ 8*dot8 x x := by
  rw [← walsh8_energy]
  exact peak8_bound _

private theorem dot8_zero (x : V8) : dot8 x (((0, 0), (0, 0)), ((0, 0), (0, 0))) = 0 := by
  change dot4 x.1 ((0, 0), (0, 0)) + dot4 x.2 ((0, 0), (0, 0)) = 0
  rw [dot4_zero, dot4_zero]
  rfl

theorem dual8 {x y : V8} (h : ∀ z, dot8 x z = dot8 y z) : x = y := by
  apply Prod.ext
  · apply dual4
    intro z
    have e : dot4 x.1 z + dot4 x.2 ((0, 0), (0, 0)) = dot4 y.1 z + dot4 y.2 ((0, 0), (0, 0)) :=
      h (z, ((0, 0), (0, 0)))
    rw [dot4_zero, dot4_zero] at e
    exact iadd_right_cancel e
  · apply dual4
    intro z
    have e : dot4 x.1 ((0, 0), (0, 0)) + dot4 x.2 z = dot4 y.1 ((0, 0), (0, 0)) + dot4 y.2 z :=
      h (((0, 0), (0, 0)), z)
    rw [dot4_zero, dot4_zero] at e
    exact iadd_left_cancel e

theorem walsh8_involution (x : V8) : walsh8 (walsh8 x) = scale8 8 x := by
  apply dual8
  intro z
  rw [walsh8_adjoint, walsh8_inner, dot8_scale]

theorem walsh8_injective {x y : V8} (h : walsh8 x = walsh8 y) : x = y := by
  apply dual8
  intro z
  apply imul_cancel_ne_zero_af (k := 8) (by decide)
  rw [← walsh8_inner, ← walsh8_inner, h]

/-! ## Rational Cayley transform

For the skew numerator A and scalar d, evaluate (dI−A)(dI+A)⁻¹.
A solution z to (dI+A)z = kx supplies a common denominator k
for the output. Two inputs may have different solve denominators.
-/

def skew (is : List I) (a : (I → Int) → I → Int) :=
  ∀ u v, dot is (a u) v + dot is u (a v) = 0

def shift (d : Int) (a : (I → Int) → I → Int) (u : I → Int) (i : I) :=
  d*u i + a u i

def reflect (d : Int) (a : (I → Int) → I → Int) (u : I → Int) (i : I) :=
  d*u i - a u i

theorem dot_add_vectors (is : List I) (x y z : I → Int) :
    dot is (fun i => x i+y i) z = dot is x z + dot is y z := by
  unfold dot
  exact (total_congr is (fun i => iadd_mul (x i) (y i) (z i))).trans (total_add is _ _)

theorem dot_negate (is : List I) (x y : I → Int) :
    dot is (fun i => -x i) y = -dot is x y := by
  apply iadd_left_cancel (k := dot is x y)
  rw [← dot_add_vectors, iadd_neg_right]
  apply Eq.trans _ (total_zero is)
  exact total_congr is (fun i => by change (x i + -x i)*y i = 0; rw [iadd_neg_right, izero_mul])

theorem dot_difference (is : List I) (x y z : I → Int) :
    dot is (fun i => x i-y i) z = dot is x z - dot is y z := by
  change dot is (fun i => x i + -y i) z = _
  rw [dot_add_vectors, dot_negate]
  rfl

theorem dot_dilate (is : List I) (d : Int) (x y : I → Int) :
    dot is (fun i => d*x i) y = d*dot is x y := by
  exact (total_congr is (fun i => imul_assoc d (x i) (y i))).trans (total_scale is d _)

theorem skew_diagonal {is : List I} {a : (I → Int) → I → Int} (h : skew is a) (u : I → Int) :
    dot is (a u) u = 0 := by
  have e := h u u
  rw [dot_comm is u, ← itwo_mul] at e
  exact imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0) (e.trans (imul_zero _).symm)

theorem shift_inner (is : List I) (a : (I → Int) → I → Int) (d : Int) (u v : I → Int) :
    dot is (shift d a u) v = d*dot is u v + dot is (a u) v := by
  unfold shift
  rw [dot_add_vectors, dot_dilate]

theorem reflect_inner (is : List I) (a : (I → Int) → I → Int) (d : Int) (u v : I → Int) :
    dot is (reflect d a u) v = d*dot is u v - dot is (a u) v := by
  unfold reflect
  rw [dot_difference, dot_dilate]

theorem skew_adjoint {is : List I} {a : (I → Int) → I → Int} (h : skew is a)
    (d : Int) (u v : I → Int) : dot is (shift d a u) v = dot is u (reflect d a v) := by
  rw [shift_inner, dot_comm is u (reflect _ _ _), reflect_inner, dot_comm is v,
    dot_comm is (a v)]
  have e : dot is (a u) v = -dot is u (a v) :=
    iadd_right_cancel ((h u v).trans (iadd_neg_left _).symm)
  rw [e]
  rfl

theorem skew_gram {is : List I} {a : (I → Int) → I → Int} (h : skew is a)
    (d : Int) (u v : I → Int) :
    dot is (shift d a u) (shift d a v) = sq d*dot is u v + dot is (a u) (a v) := by
  rw [shift_inner, dot_comm is u, dot_comm is (a u), shift_inner, shift_inner,
    dot_comm is v, dot_comm is v, dot_comm is (a v) u, dot_comm is (a v)]
  have e (x y z t : Int) : d*(d*x+y)+(d*z+t) = sq d*x + t + d*(z+y) :=
    poly_eq_of_norm (values [d, x, y, z, t])
    (var 0*(var 0*var 1 + var 2) + (var 0*var 3 + var 4))
    (var 0*var 0*var 1 + var 4 + (var 0*(var 3 + var 2))) rfl
  rw [e, h, imul_zero, iadd_zero]

theorem cayley_inner {is : List I} {a : (I → Int) → I → Int} (h : skew is a)
    (d : Int) (u v : I → Int) :
    dot is (reflect d a u) (reflect d a v) = dot is (shift d a u) (shift d a v) := by
  rw [skew_gram h, reflect_inner, dot_comm is u, dot_comm is (a u), reflect_inner,
    reflect_inner, dot_comm is v, dot_comm is v, dot_comm is (a v) u, dot_comm is (a v)]
  have e (x y z t : Int) : d*(d*x-y)-(d*z-t) = sq d*x + t - d*(z+y) :=
    poly_eq_of_norm (values [d, x, y, z, t])
    (var 0*(var 0*var 1 - var 2) - (var 0*var 3 - var 4))
    (var 0*var 0*var 1 + var 4 - (var 0*(var 3 + var 2))) rfl
  rw [e, h, imul_zero, Int.sub_eq_add_neg]
  exact iadd_zero _

theorem cayley_orthogonal {is : List I} {a : (I → Int) → I → Int}
    (h : skew is a) {d k l : Int} {u v x y : I → Int}
    (hx : ∀ i, shift d a u i = k*x i) (hy : ∀ i, shift d a v i = l*y i) :
    dot is (reflect d a u) (reflect d a v) = k*l*dot is x y := by
  rw [cayley_inner h]
  have e : dot is (shift d a u) (shift d a v) = dot is (fun i => k*x i) (fun i => l*y i) :=
    total_congr is (fun i => by rw [hx, hy])
  rw [e, dot_dilate, dot_comm, dot_dilate, dot_comm, imul_assoc]

theorem cayley_norm {is : List I} {a : (I → Int) → I → Int}
    (h : skew is a) {d k : Int} {u x : I → Int}
    (hx : ∀ i, shift d a u i = k*x i) :
    dot is (reflect d a u) (reflect d a u) = sq k*dot is x x :=
  cayley_orthogonal h hx hx

def matrixAction (is : List I) (a : I → I → Int) (x : I → Int) (i : I) :=
  dot is (a i) x

theorem matrix_pairing (is : List I) (a : I → I → Int) (u v : I → Int) :
    dot is (matrixAction is a u) v =
      total is (fun i => total is (fun j => a i j*u j*v i)) := by
  apply total_congr
  intro i
  change total is (fun j => a i j*u j)*v i = _
  rw [imul_comm, ← total_scale]
  exact total_congr is fun j => imul_comm (v i) (a i j*u j)

theorem skew_of_entries (is : List I) {a : I → I → Int} (h : ∀ i j, a i j = -a j i) :
    skew is (matrixAction is a) := by
  intro u v
  rw [dot_comm is u, matrix_pairing, matrix_pairing,
    exchange is is (fun i j => a i j*v j*u i), ← total_add]
  apply Eq.trans _ (total_zero is)
  apply total_congr
  intro i
  rw [← total_add]
  apply Eq.trans _ (total_zero is)
  apply total_congr
  intro j
  change a i j*u j*v i + a j i*v i*u j = 0
  rw [h i j, ineg_mul, ineg_mul, imul_assoc, imul_assoc, imul_comm (u j), iadd_neg_left]

/-- With Aᵀ = −A, solve (dI+A)u = kx and (dI+A)v = ly. Applying
dI−A gives the two transformed vectors with scales k and l. -/
theorem matrix_cayley (is : List I) {a : I → I → Int} (h : ∀ i j, a i j = -a j i)
    {d k l : Int} {u v x y : I → Int}
    (hx : ∀ i, d*u i + dot is (a i) u = k*x i)
    (hy : ∀ i, d*v i + dot is (a i) v = l*y i) :
    dot is (fun i => d*u i - dot is (a i) u) (fun i => d*v i - dot is (a i) v) =
      k*l*dot is x y :=
  cayley_orthogonal (skew_of_entries is h) (d := d) (u := u) (v := v) hx hy

theorem shift_lower_bound {is : List I} {a : (I → Int) → I → Int} (h : skew is a)
    (d : Int) (u : I → Int) :
    sq d*dot is u u ≤ dot is (shift d a u) (shift d a u) := by
  rw [skew_gram h]
  apply plus
  rw [← total_zero is]
  exact total_mono is (fun _ => isq_nonneg_af _)

/-! Explicit plane solve for the skew block with top-right entry a/d.
The inverse numerator takes (x,y) to (dx−ay, ax+dy).
-/

def den (d a : Int) := sq d + sq a

def cosNum (d a : Int) := sq d - sq a

def sinNum (d a : Int) := 2*d*a

def turnX (d a x y : Int) := cosNum d a*x - (sinNum d a*y)

def turnY (d a x y : Int) := sinNum d a*x + (cosNum d a*y)

theorem plane_skew (a y u x v : Int) :
    a*y*u + (-a*x*v) + (x*(a*v)) + (y*(-a*u)) = 0 :=
  poly_eq_of_norm (values [a, y, u, x, v])
    (var 0*var 1*var 2 + (-var 0*var 3*var 4) + (var 3*(var 0*var 4)) + (var 1*(-var 0*var 2)))
    0 rfl

theorem solve_first (d x a y : Int) :
    d*(d*x - (a*y)) + (a*(a*x + (d*y))) = den d a*x :=
  poly_eq_of_norm (values [d, x, a, y])
    (var 0*(var 0*var 1 - (var 2*var 3)) + (var 2*(var 2*var 1 + (var 0*var 3))))
    ((var 0*var 0 + (var 2*var 2))*var 1) rfl

theorem solve_second (a d x y : Int) :
    -a*(d*x - (a*y)) + (d*(a*x + (d*y))) = den d a*y :=
  poly_eq_of_norm (values [a, d, x, y])
    (-var 0*(var 1*var 2 - (var 0*var 3)) + (var 1*(var 0*var 2 + (var 1*var 3))))
    ((var 1*var 1 + (var 0*var 0))*var 3) rfl

theorem plane_cayley_first (d x a y : Int) :
    d*(d*x - (a*y)) - (a*(a*x + (d*y))) = turnX d a x y :=
  poly_eq_of_norm (values [d, x, a, y])
    (var 0*(var 0*var 1 - (var 2*var 3)) - (var 2*(var 2*var 1 + (var 0*var 3))))
    ((var 0*var 0 - (var 2*var 2))*var 1 - (2*var 0*var 2*var 3)) rfl

theorem plane_cayley_second (a d x y : Int) :
    a*(d*x - (a*y)) + (d*(a*x + (d*y))) = turnY d a x y :=
  poly_eq_of_norm (values [a, d, x, y])
    (var 0*(var 1*var 2 - (var 0*var 3)) + (var 1*(var 0*var 2 + (var 1*var 3))))
    (2*var 1*var 0*var 2 + ((var 1*var 1 - (var 0*var 0))*var 3)) rfl

theorem plane_unit (d a : Int) :
    sq (cosNum d a) + sq (sinNum d a) = sq (den d a) :=
  poly_eq_of_norm (values [d, a])
    ((var 0*var 0 - (var 1*var 1))*(var 0*var 0 - (var 1*var 1)) + (2*var 0*var 1*(2*var 0*var 1)))
    ((var 0*var 0 + (var 1*var 1))*(var 0*var 0 + (var 1*var 1))) rfl

theorem plane_inner (d a x y u v : Int) :
    turnX d a x y*turnX d a u v + (turnY d a x y*turnY d a u v) = sq (den d a)*(x*u + (y*v)) :=
  poly_eq_of_norm (values [d, a, x, y, u, v])
    (((var 0*var 0 - (var 1*var 1))*var 2 - (2*var 0*var 1*var 3))*((var 0*var 0 - (var 1*var 1))*var 4
      - (2*var 0*var 1*var 5)) + ((2*var 0*var 1*var 2 + ((var 0*var 0 - (var 1*var 1))*var
      3))*(2*var 0*var 1*var 4 + ((var 0*var 0 - (var 1*var 1))*var 5))))
    ((var 0*var 0 + (var 1*var 1))*(var 0*var 0 + (var 1*var 1))*(var 2*var 4 + (var 3*var 5))) rfl

theorem plane_area (d a x y u v : Int) :
    turnX d a x y*turnY d a u v - (turnY d a x y*turnX d a u v) = sq (den d a)*(x*v - (y*u)) :=
  poly_eq_of_norm (values [d, a, x, y, u, v])
    (((var 0*var 0 - (var 1*var 1))*var 2 - (2*var 0*var 1*var 3))*(2*var 0*var 1*var 4 + ((var 0*var 0
      - (var 1*var 1))*var 5)) - ((2*var 0*var 1*var 2 + ((var 0*var 0 - (var 1*var 1))*var
      3))*((var 0*var 0 - (var 1*var 1))*var 4 - (2*var 0*var 1*var 5))))
    ((var 0*var 0 + (var 1*var 1))*(var 0*var 0 + (var 1*var 1))*(var 2*var 5 - (var 3*var 4))) rfl

theorem plane_unrotate_x (d a x y : Int) :
    turnX d (-a) (turnX d a x y) (turnY d a x y) = sq (den d a)*x :=
  poly_eq_of_norm (values [d, a, x, y])
    ((var 0*var 0 - (-var 1*(-var 1)))*((var 0*var 0 - (var 1*var 1))*var 2 - (2*var 0*var 1*var 3)) -
      (2*var 0*(-var 1)*(2*var 0*var 1*var 2 + ((var 0*var 0 - (var 1*var 1))*var 3))))
    ((var 0*var 0 + (var 1*var 1))*(var 0*var 0 + (var 1*var 1))*var 2) rfl

theorem plane_unrotate_y (d a x y : Int) :
    turnY d (-a) (turnX d a x y) (turnY d a x y) = sq (den d a)*y :=
  poly_eq_of_norm (values [d, a, x, y])
    (2*var 0*(-var 1)*((var 0*var 0 - (var 1*var 1))*var 2 - (2*var 0*var 1*var 3)) + ((var 0*var 0 -
      (-var 1*(-var 1)))*(2*var 0*var 1*var 2 + ((var 0*var 0 - (var 1*var 1))*var 3))))
    ((var 0*var 0 + (var 1*var 1))*(var 0*var 0 + (var 1*var 1))*var 3) rfl

theorem quarter_turn_x (d x y : Int) :
    turnX d d x y = -(den d d)*y :=
  poly_eq_of_norm (values [d, x, y])
    ((var 0*var 0 - (var 0*var 0))*var 1 - (2*var 0*var 0*var 2))
    (-(var 0*var 0 + (var 0*var 0))*var 2) rfl

theorem quarter_turn_y (d x y : Int) :
    turnY d d x y = den d d*x :=
  poly_eq_of_norm (values [d, x, y])
    (2*var 0*var 0*var 1 + ((var 0*var 0 - (var 0*var 0))*var 2))
    ((var 0*var 0 + (var 0*var 0))*var 1) rfl

theorem half_angle (d a : Int) :
    sinNum d a*d = a*(den d a + cosNum d a) :=
  poly_eq_of_norm (values [d, a])
    (2*var 0*var 1*var 0)
    (var 1*(var 0*var 0 + (var 1*var 1) + (var 0*var 0 - (var 1*var 1)))) rfl

theorem plane_displacement (d a x y : Int) :
    sq (turnX d a x y - (den d a*x)) + sq (turnY d a x y - (den d a*y)) = 4*sq a*den d a*(sq x + sq y)
      :=
  poly_eq_of_norm (values [d, a, x, y])
    (((var 0*var 0 - (var 1*var 1))*var 2 - (2*var 0*var 1*var 3) - ((var 0*var 0 + (var 1*var 1))*var
      2))*((var 0*var 0 - (var 1*var 1))*var 2 - (2*var 0*var 1*var 3) - ((var 0*var 0 + (var 1*var
      1))*var 2)) + ((2*var 0*var 1*var 2 + ((var 0*var 0 - (var 1*var 1))*var 3) - ((var 0*var 0 +
      (var 1*var 1))*var 3))*(2*var 0*var 1*var 2 + ((var 0*var 0 - (var 1*var 1))*var 3) - ((var
      0*var 0 + (var 1*var 1))*var 3))))
    (4*(var 1*var 1)*(var 0*var 0 + (var 1*var 1))*(var 2*var 2 + (var 3*var 3))) rfl

theorem compose_den (d e a b : Int) :
    den (d*e - (a*b)) (d*b + (a*e)) = den d a*den e b :=
  poly_eq_of_norm (values [d, e, a, b])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)) + ((var 0*var 3 + (var 2*var 1))*(var
      0*var 3 + (var 2*var 1))))
    ((var 0*var 0 + (var 2*var 2))*(var 1*var 1 + (var 3*var 3))) rfl

theorem compose_cos (d e a b : Int) :
    cosNum (d*e - (a*b)) (d*b + (a*e)) = cosNum d a*cosNum e b - (sinNum d a*sinNum e b) :=
  poly_eq_of_norm (values [d, e, a, b])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)) - ((var 0*var 3 + (var 2*var 1))*(var
      0*var 3 + (var 2*var 1))))
    ((var 0*var 0 - (var 2*var 2))*(var 1*var 1 - (var 3*var 3)) - (2*var 0*var 2*(2*var 1*var 3))) rfl

theorem compose_sin (d e a b : Int) :
    sinNum (d*e - (a*b)) (d*b + (a*e)) = sinNum d a*cosNum e b + (cosNum d a*sinNum e b) :=
  poly_eq_of_norm (values [d, e, a, b])
    (2*(var 0*var 1 - (var 2*var 3))*(var 0*var 3 + (var 2*var 1)))
    (2*var 0*var 2*(var 1*var 1 - (var 3*var 3)) + ((var 0*var 0 - (var 2*var 2))*(2*var 1*var 3))) rfl

theorem plane_den_positive {d : Int} (hd : d ≠ 0) (a : Int) : 0 < den d a :=
  ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hd) (isq_nonneg_af _)

theorem plane_never_half_turn {d : Int} (hd : d ≠ 0) (a : Int) :
    -den d a < cosNum d a := by
  apply lt_of_gap
  rw [show cosNum d a - -den d a = 2*sq d from poly_eq_of_norm (values [d, a])
      (var 0*var 0 - (var 1*var 1) - (-(var 0*var 0 + (var 1*var 1))))
      (2*(var 0*var 0)) rfl]
  exact imul_pos_af (by decide) (isq_pos_of_ne_zero_af hd)

/-! ## Half-quadratic quantization (HQQ)

The objective is twice the usual proximal objective. Its unique
minimizer has a bounded residual which supports the absolute value.
-/

def shrink (t x : Int) := upper (x-t) 0 - upper (-x-t) 0

def cost (t x z : Int) := sq (x-z) + 2*t*mag z

theorem upper_at_zero {x : Int} (h : x ≤ 0) : upper x 0 = 0 := ite_eq_left h

theorem positive_part {x : Int} (h : 0 ≤ x) : upper x 0 = x := by
  apply ile_antisymm (upper_bound (ile_refl_af _) h) (upper_left _ _)

theorem positive_part_mono {x y : Int} (h : x ≤ y) : upper x 0 ≤ upper y 0 :=
  upper_bound (ile_trans_af h (upper_left _ _)) (upper_right _ _)

private theorem sub_mono {x y u v : Int} (h : x ≤ y) (k : v ≤ u) : x-u ≤ y-v :=
  iadd_le_iadd_af h (minus_order k)

private theorem sub_nonpos {x y : Int} (h : x ≤ y) : x-y ≤ 0 := by
  have k := sub_mono h (ile_refl_af y)
  rw [isub_self] at k
  exact k

theorem shrink_odd (t x : Int) : shrink t (-x) = -shrink t x := by
  unfold shrink
  rw [ineg_neg]
  exact (show ∀ a b : Int, b-a = -(a-b) from fun a b => poly_eq_of_norm (values [b, a])
        (var 0 - var 1)
        (-(var 1 - var 0)) rfl) _ _

theorem shrink_monotone {x y : Int} (h : x ≤ y) (t : Int) : shrink t x ≤ shrink t y :=
  sub_mono (positive_part_mono (sub_mono h (ile_refl_af _)))
    (positive_part_mono (sub_mono (minus_order h) (ile_refl_af _)))

theorem shrink_positive_side {t x : Int} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    shrink t x = upper (x-t) 0 := by
  unfold shrink
  rw [upper_at_zero (sub_nonpos (ile_trans_af (minus_order hx) ht)), Int.sub_eq_add_neg]
  exact iadd_zero _

theorem shrink_zero_zone {t x : Int} (h : mag x ≤ t) : shrink t x = 0 := by
  unfold shrink
  rw [upper_at_zero (sub_nonpos (ile_trans_af (mag_upper _) h)),
    upper_at_zero (sub_nonpos (ile_trans_af (mag_lower _) h)), isub_self]

theorem shrink_high {t x : Int} (ht : 0 ≤ t) (hx : t ≤ x) : shrink t x = x-t := by
  rw [shrink_positive_side ht (ile_trans_af ht hx), positive_part (isub_nonneg_of_le hx)]

theorem shrink_low {t x : Int} (ht : 0 ≤ t) (hx : x ≤ -t) : shrink t x = x+t := by
  have e := minus_order hx
  rw [ineg_neg] at e
  have p := shrink_high ht e
  rw [shrink_odd] at p
  have h := congrArg Neg.neg p
  rw [ineg_neg, show -(-x-t) = x+t from poly_eq_of_norm (values [x, t])
      (-(-var 0 - var 1))
      (var 0 + var 1) rfl] at h
  exact h

theorem shrink_identity (x : Int) : shrink 0 x = x := by
  rcases ile_total 0 x with h|h
  · rw [shrink_high (ile_refl_af 0) h, Int.sub_eq_add_neg]; exact iadd_zero _
  · rw [shrink_low (ile_refl_af 0) h, iadd_zero]

theorem shrink_magnitude {t : Int} (ht : 0 ≤ t) (x : Int) :
    mag (shrink t x) = upper (mag x-t) 0 := by
  rcases ile_total 0 x with h|h
  · rw [mag_of_pos h, shrink_positive_side ht h, mag_of_pos (upper_right _ _)]
  · rw [mag_of_neg h, ← mag_even (shrink _ _), ← shrink_odd,
      shrink_positive_side ht (minus_order h), mag_of_pos (upper_right _ _)]

theorem shrink_threshold {t s : Int} (ht : 0 ≤ t) (h : t ≤ s) (x : Int) :
    mag (shrink s x) ≤ mag (shrink t x) := by
  rw [shrink_magnitude ht, shrink_magnitude (ile_trans_af ht h)]
  exact positive_part_mono (sub_mono (ile_refl_af _) h)

theorem shrink_contracts {t : Int} (ht : 0 ≤ t) (x : Int) : mag (shrink t x) ≤ mag x := by
  have h := shrink_threshold (ile_refl_af _) ht x
  rw [shrink_identity] at h
  exact h

theorem proximal_residual {t : Int} (ht : 0 ≤ t) (x : Int) :
    mag (x-shrink t x) ≤ t ∧ (x-shrink t x)*shrink t x = t*mag (shrink t x) := by
  rcases ile_total x t with h|h
  · rcases ile_total (-x) t with k|k
    · have e := mag_bound h k
      rw [shrink_zero_zone e, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl,
        iadd_zero, imul_zero, show mag 0 = 0 from rfl, imul_zero]
      exact ⟨e, rfl⟩
    · have g := minus_order k
      rw [ineg_neg] at g
      have a := iadd_le_iadd_af g (ile_refl_af t)
      rw [iadd_neg_left] at a
      rw [shrink_low ht g, show x-(x+t) = -t from poly_eq_of_norm (values [x, t])
          (var 0 - (var 0 + var 1))
          (-var 1) rfl, mag_even,
        mag_of_pos ht, mag_of_neg a, ineg_mul, imul_neg]
      exact ⟨ile_refl_af _, rfl⟩
  · rw [shrink_high ht h, show x-(x-t) = t from poly_eq_of_norm (values [x, t])
        (var 0 - (var 0 - var 1))
        (var 1) rfl,
      mag_of_pos ht, mag_of_pos (isub_nonneg_of_le h)]
    exact ⟨ile_refl_af _, rfl⟩

theorem supporting_line {r t : Int} (h : mag r ≤ t) (y : Int) : r*y ≤ t*mag y := by
  rcases ile_total 0 y with g|g
  · rw [mag_of_pos g]
    exact imul_le_right g (ile_trans_af (mag_upper _) h)
  · rw [mag_of_neg g, show r*y = -r*(-y) from poly_eq_of_norm (values [r, y])
        (var 0*var 1)
        (-var 0*(-var 1)) rfl]
    exact imul_le_right (minus_order g) (ile_trans_af (mag_lower _) h)

theorem prox_gap {t : Int} (ht : 0 ≤ t) (x y : Int) :
    sq (y-shrink t x) ≤ cost t x y-cost t x (shrink t x) := by
  have k := proximal_residual ht x
  have e (z m n : Int) :
      sq (x-y)+2*t*m-(sq (x-z)+2*t*n)-sq (y-z) =
        2*(t*m-(x-z)*y)+2*((x-z)*z-t*n) :=
    poly_eq_of_norm (values [x, y, t, m, z, n])
    ((var 0 - var 1)*(var 0 - var 1) + (2*var 2*var 3) - ((var 0 - var 4)*(var 0 - var 4) + (2*var 2*var
      5)) - ((var 1 - var 4)*(var 1 - var 4)))
    (2*(var 2*var 3 - ((var 0 - var 4)*var 1)) + (2*((var 0 - var 4)*var 4 - (var 2*var 5)))) rfl
  apply ile_of_sub_nonneg
  unfold cost
  rw [e, k.2, isub_self, imul_zero, iadd_zero]
  exact imul_nonneg_af (by decide) (isub_nonneg_of_le (supporting_line k.1 _))

theorem prox_minimum {t : Int} (ht : 0 ≤ t) (x y : Int) :
    cost t x (shrink t x) ≤ cost t x y :=
  ile_of_sub_nonneg (ile_trans_af (isq_nonneg_af _) (prox_gap ht x y))

theorem prox_unique {t x y : Int} (ht : 0 ≤ t) (h : y ≠ shrink t x) :
    cost t x (shrink t x) < cost t x y := by
  apply lt_of_gap
  have hp := isq_pos_of_ne_zero_af (fun he : y-shrink t x = 0 => h (isub_eq_zero_iff.mp he))
  have k := isub_nonneg_of_le (prox_gap ht x y)
  have e (a b : Int) : a+(b-a) = b := poly_eq_of_norm (values [a, b])
      (var 0 + (var 1 - var 0))
      (var 1) rfl
  have u := ilt_add_pos_nonneg hp k
  unfold sq at u
  rw [e] at u
  exact u

/-! ## Medians as minimizers of absolute deviation

The vote is +1 at the knot and −1 elsewhere. A positive total is
precisely a strict majority. Non-knot samples can be anywhere.
-/

def deviation (is : List I) (x : I → Int) (z : Int) := total is fun i => mag (x i-z)

def median (is : List I) (x : I → Int) (z : Int) := ∀ y, deviation is x z ≤ deviation is x y

def vote (z x : Int) : Int := if x = z then 1 else -1

def margin (is : List I) (x : I → Int) (z : Int) := total is fun i => vote z (x i)

theorem distance_triangle (x y z : Int) : mag (x-y) ≤ mag (x-z)+mag (z-y) := by
  have h := mag_triangle (x-z) (z-y)
  rw [show x-z+(z-y) = x-y from poly_eq_of_norm (values [x, z, y])
      (var 0 - var 1 + (var 1 - var 2))
      (var 0 - var 2) rfl] at h
  exact h

theorem vote_bound (x y z : Int) :
    mag (y-z)*vote z x + mag (x-z) ≤ mag (x-y) := by
  by_cases e : x = z
  · subst x
    unfold vote
    rw [ite_eq_left rfl, imul_one, isub_self, show mag 0 = 0 from rfl,
      iadd_zero, distance_symmetry]
    exact ile_refl_af _
  · unfold vote
    rw [ite_eq_right e, imul_neg, imul_one, iadd_comm]
    apply cancel_add (a := mag (y-z))
    rw [iadd_comm (mag (x-z)), ← iadd_assoc, iadd_neg_right, izero_add, iadd_comm]
    exact distance_triangle _ _ _

theorem majority_gap (is : List I) (x : I → Int) (z y : Int) :
    mag (y-z)*margin is x z + deviation is x z ≤ deviation is x y := by
  unfold margin deviation
  rw [← total_scale, ← total_add]
  exact total_mono is fun i => vote_bound (x i) y z

theorem majority_is_median {is : List I} {x : I → Int} {z : Int}
    (h : 0 ≤ margin is x z) : median is x z := by
  intro y
  have k := plus (x := deviation is x z) (imul_nonneg_af (mag_nonnegative (y-z)) h)
  rw [iadd_comm] at k
  exact ile_trans_af k (majority_gap is x z y)

theorem strict_majority_pins {is : List I} {x : I → Int} {z y : Int}
    (h : 0 < margin is x z) (hy : median is x y) : y = z := by
  by_cases e : y = z
  · exact e
  · have g := ile_trans_af (majority_gap is x z y) (hy z)
    have k := mag_strict (fun t : y-z = 0 => e (isub_eq_zero_iff.mp t))
    rw [iadd_comm] at g
    have p := cancel_add (ile_trans_af g (plus (ile_refl_af 0)))
    exact False.elim (exclude_le (imul_pos_af k h) p)

theorem minority_invariance {is : List I} {x u : I → Int} {z y : Int}
    (h : 0 < margin is x z) (keep : ∀ i, x i = z → u i = z)
    (hy : median is u y) : y = z := by
  have hm : margin is x z ≤ margin is u z := by
    apply total_mono
    intro i
    by_cases e : x i = z
    · rw [keep i e, e]; exact ile_refl_af _
    · unfold vote
      rw [ite_eq_right e]
      by_cases v : u i = z
      · rw [ite_eq_left v]; decide
      · rw [ite_eq_right v]; exact ile_refl_af _
  have hm' := ilt_add_pos_nonneg h (isub_nonneg_of_le hm)
  have e (a b : Int) : a+(b-a)=b := by
    rw [Int.sub_eq_add_neg, iadd_comm a, iadd_assoc, iadd_neg_left, iadd_zero]
  rw [e] at hm'
  exact strict_majority_pins hm' hy

theorem strict_majority_iff {is : List I} {x : I → Int} {z : Int}
    (h : 0 < margin is x z) (y : Int) : median is x y ↔ y = z := by
  constructor
  · exact strict_majority_pins h
  · intro e
    rw [e]
    exact majority_is_median (pos_nonneg h)

theorem median_triple {a b c : Int} (h : a ≤ b) (k : b ≤ c) :
    median [a,b,c] (fun i => i) b := by
  intro y
  change mag (a-b)+(mag (b-b)+(mag (c-b)+0)) ≤ mag (a-y)+(mag (b-y)+(mag (c-y)+0))
  rw [iadd_zero, iadd_zero, isub_self, show mag 0 = 0 from rfl, izero_add,
    distance_symmetry a b, mag_of_pos (isub_nonneg_of_le h), mag_of_pos (isub_nonneg_of_le k),
    show b-a+(c-b)=c-a from poly_eq_of_norm (values [b, a, c])
        (var 0 - var 1 + (var 2 - var 0))
        (var 2 - var 1) rfl]
  have t := distance_triangle c a y
  rw [distance_symmetry y a, iadd_comm] at t
  apply ile_trans_af (ile_trans_af (mag_upper _) t)
  apply iadd_le_iadd_af (ile_refl_af _)
  rw [iadd_comm]
  exact plus (mag_nonnegative _)

theorem cyclic_deviation (a b c y : Int) :
    deviation [c,a,b] (fun i => i) y = deviation [a,b,c] (fun i => i) y := by
  change mag (c-y)+(mag (a-y)+(mag (b-y)+0)) = mag (a-y)+(mag (b-y)+(mag (c-y)+0))
  rw [iadd_zero, iadd_zero, iadd_comm (mag (c-y)), iadd_assoc]

/-- Only the first entry changes. It is a minority value both before
and after the substitution. -/
theorem minority_replacement :
    margin [0,1,2] (fun i => i) 1 < 0 ∧ median [0,1,2] (fun i => i) 1 ∧
    median [3,1,2] (fun i => i) 2 ∧ ¬ median [3,1,2] (fun i => i) 1 := by
  refine ⟨by decide, median_triple (by decide) (by decide), ?_, ?_⟩
  · intro y
    rw [cyclic_deviation 1 2 3 2, cyclic_deviation 1 2 3 y]
    exact median_triple (by decide) (by decide) y
  · intro h
    exact exclude_le (by decide : deviation [3,1,2] (fun i => i) 2 <
      deviation [3,1,2] (fun i => i) 1) (h 2)

/-! ## MXFP6 elements with a common block scale

Magnitude codes run from 0 to 31. These decoders return sixteenths
before applying the sign and block scale. Field zero has no hidden
leading bit. All exponent patterns denote finite values.
-/

def e3 (n : Nat) := if n < 4 then n else (4+n%4)*2^(n/4-1)
def e2 (n : Nat) := if n < 8 then 2*n else (8+n%8)*2^(n/8)

theorem e3_subnormals : ∀ i : Fin 4, e3 i.val = i.val := by decide

theorem e2_subnormals : ∀ i : Fin 8, e2 i.val = 2*i.val := by decide

theorem first_normal_tradeoff : e3 4 = 4 ∧ e2 8 = 16 ∧ e2 8 = 4*e3 4 := by decide

theorem minimum_step_tradeoff : e3 1 = 1 ∧ e2 1 = 2*e3 1 := by decide

theorem e3_range : ∀ i : Fin 32, e3 i.val ≤ 448 := by decide
theorem e2_range : ∀ i : Fin 32, e2 i.val ≤ 120 := by decide

theorem peak_tradeoff : e3 31 = 28*16 ∧ 2*e2 31 = 15*16 ∧ 3*e2 31 < e3 31 := by decide

theorem e3_code_order : ∀ i : Fin 31, e3 i.val < e3 (i.val+1) := by decide
theorem e2_code_order : ∀ i : Fin 31, e2 i.val < e2 (i.val+1) := by decide

theorem e3_octave : ∀ i : Fin 24, e3 (i.val+8) = 2*e3 (i.val+4) := by decide
theorem e2_octave : ∀ i : Fin 16, e2 (i.val+16) = 2*e2 (i.val+8) := by decide

theorem e3_mantissa : ∀ f : Fin 4, e3 (12+f.val) = 16+4*f.val := by decide
theorem e2_mantissa : ∀ f : Fin 8, e2 (8+f.val) = 16+2*f.val := by decide

theorem common_binade_step : ∀ i : Fin 3,
    e3 (13+i.val)-e3 (12+i.val) = 2*(e2 (9+2*i.val)-e2 (8+2*i.val)) := by decide

theorem grid_embedding : ∀ i : Fin 12, e3 (12+i.val) = e2 (8+2*i.val) := by decide

theorem finer_midpoints : ∀ i : Fin 12,
    e3 (12+i.val)+e3 (13+i.val) = 2*e2 (9+2*i.val) := by decide

theorem small_grid_inclusion : ∀ i : Fin 9,
    e2 i.val = e3 (if i.val < 4 then 2*i.val else i.val+4) := by decide

theorem precision_counterexample : e3 12 < e2 9 ∧ e2 9 < e3 13 := by decide

theorem dynamic_range_ratio : e3 31 * e2 1 > 7 * e2 31 * e3 1 := by decide

theorem saturating_tail : ∀ i : Fin 8, e2 31 < e3 (24+i.val) := by decide

def signed (neg : Bool) (m : Nat) : Int := if neg then -Int.ofNat m else Int.ofNat m

theorem signed_zero (b : Bool) : signed b 0 = 0 := by cases b <;> rfl

theorem sign_energy (b : Bool) (m : Nat) : sq (signed b m) = sq (Int.ofNat m) := by
  cases b with
  | false => rfl
  | true => exact (show ∀ z : Int, sq (-z) = sq z from fun z => poly_eq_of_norm (values [z])
        (-var 0*(-var 0))
        (var 0*var 0) rfl) _

theorem scaled_embedding (s : Int) (b : Bool) (i : Fin 12) :
    s*signed b (e3 (12+i.val)) = s*signed b (e2 (8+2*i.val)) := by
  rw [grid_embedding i]

def scaledGap (s a b : Int) := sq (s*a - (s*b))

theorem block_error_energy (s a b : Int) :
    scaledGap s a b = sq s*sq (a - b) :=
  poly_eq_of_norm (values [s, a, b])
    ((var 0*var 1 - (var 0*var 2))*(var 0*var 1 - (var 0*var 2)))
    (var 0*var 0*((var 1 - var 2)*(var 1 - var 2))) rfl

theorem scale_bias (t a s b : Int) :
    sq (t*a - (s*b)) = sq t*sq (a - b) + (2*t*(t - s)*b*(a - b)) + (sq (t - s)*sq b) :=
  poly_eq_of_norm (values [t, a, s, b])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)))
    (var 0*var 0*((var 1 - var 3)*(var 1 - var 3)) + (2*var 0*(var 0 - var 2)*var 3*(var 1 - var 3)) +
      ((var 0 - var 2)*(var 0 - var 2)*(var 3*var 3))) rfl

theorem mantissa_midpoint_gap (s : Int) :
    scaledGap s 18 16 = scaledGap s 18 20 :=
  poly_eq_of_norm (values [s])
    ((var 0*18 - (var 0*16))*(var 0*18 - (var 0*16)))
    ((var 0*18 - (var 0*20))*(var 0*18 - (var 0*20))) rfl

theorem tail_saturation_gap (s : Int) :
    scaledGap s 448 120 = 107584*sq s :=
  poly_eq_of_norm (values [s])
    ((var 0*448 - (var 0*120))*(var 0*448 - (var 0*120)))
    (107584*(var 0*var 0)) rfl

theorem two_scale_product (s a t b : Int) :
    s*a*(t*b) = s*t*(a*b) :=
  poly_eq_of_norm (values [s, a, t, b])
    (var 0*var 1*(var 2*var 3))
    (var 0*var 2*(var 1*var 3)) rfl

theorem fine_exact_advantage {s : Int} (hs : 0 < s) :
    scaledGap s 18 18 < scaledGap s 18 16 := by
  apply lt_of_gap
  have e : scaledGap s 18 16 - scaledGap s 18 18 = 4*sq s :=
    poly_eq_of_norm (values [s])
      ((var 0*18 - (var 0*16))*(var 0*18 - (var 0*16)) - ((var 0*18 - (var 0*18))*(var 0*18 - (var
        0*18))))
      (4*(var 0*var 0)) rfl
  rw [e]
  exact imul_pos_af (by decide) (imul_pos_af hs hs)

theorem range_exact_advantage {s : Int} (hs : 0 < s) :
    scaledGap s 448 448 < scaledGap s 448 120 := by
  apply lt_of_gap
  have e : scaledGap s 448 120 - scaledGap s 448 448 = 107584*sq s :=
    poly_eq_of_norm (values [s])
      ((var 0*448 - (var 0*120))*(var 0*448 - (var 0*120)) - ((var 0*448 - (var 0*448))*(var 0*448 - (var
        0*448))))
      (107584*(var 0*var 0)) rfl
  rw [e]
  exact imul_pos_af (by decide) (imul_pos_af hs hs)

/-! ## Additive codebooks for AQLM and VPTQ

A width-two search keeps both first-stage alternatives until each
has been completed with a best entry from a nonempty second book.
The dominance argument uses arbitrary scores. The final results
instantiate squared reconstruction error on any finite coordinate list.
-/

def pick (f : I → Int) (a b : I) := if f a ≤ f b then a else b

theorem pick_left {f : I → Int} {a b : I} (h : f a ≤ f b) : pick f a b = a :=
  ite_eq_left h

theorem pick_right {f : I → Int} {a b : I} (h : f b < f a) : pick f a b = b :=
  ite_eq_right (exclude_le h)

theorem pick_member (f : I → Int) (a b : I) : pick f a b = a ∨ pick f a b = b := by
  by_cases h : f a ≤ f b
  · exact Or.inl (pick_left h)
  · exact Or.inr (ite_eq_right h)

theorem pick_first_bound (f : I → Int) (a b : I) : f (pick f a b) ≤ f a := by
  by_cases h : f a ≤ f b
  · rw [pick_left h]; exact ile_refl_af _
  · unfold pick; rw [ite_eq_right h]; exact reverse h

theorem pick_second_bound (f : I → Int) (a b : I) : f (pick f a b) ≤ f b := by
  by_cases h : f a ≤ f b
  · rw [pick_left h]; exact h
  · unfold pick; rw [ite_eq_right h]; exact ile_refl_af _

theorem pick_floor (f : I → Int) (a b : I) {z : Int} (ha : z ≤ f a) (hb : z ≤ f b) :
    z ≤ f (pick f a b) := by
  rcases pick_member f a b with h|h
  · rw [h]; exact ha
  · rw [h]; exact hb

theorem pick_score_symmetry (f : I → Int) (a b : I) : f (pick f a b) = f (pick f b a) :=
  ile_antisymm (pick_floor _ _ _ (pick_second_bound _ _ _) (pick_first_bound _ _ _))
    (pick_floor _ _ _ (pick_second_bound _ _ _) (pick_first_bound _ _ _))

def best (f : I → Int) (a : I) : List I → I
  | [] => a
  | i::is => pick f i (best f a is)

theorem best_feasible (f : I → Int) (a : I) (is : List I) :
    best f a is = a ∨ best f a is ∈ is := by
  induction is with
  | nil => exact Or.inl rfl
  | cons i is ih =>
    rw [best]
    rcases pick_member f i (best f a is) with h|h
    · rw [h]; exact Or.inr (.head _)
    · rw [h]
      exact ih.imp_right (fun m => .tail _ m)

theorem best_seed (f : I → Int) (a : I) (is : List I) : f (best f a is) ≤ f a := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih => exact ile_trans_af (pick_second_bound f i _) ih

theorem best_entry (f : I → Int) (a : I) {b : I} {is : List I} (h : b ∈ is) :
    f (best f a is) ≤ f b := by
  induction h with
  | head => exact pick_first_bound f _ _
  | tail _ _ ih => exact ile_trans_af (pick_second_bound f _ _) ih

theorem best_lower (f : I → Int) (a : I) (is : List I) {z : Int}
    (ha : z ≤ f a) (h : ∀ x, x ∈ is → z ≤ f x) : z ≤ f (best f a is) := by
  rcases best_feasible f a is with e|e
  · rw [e]; exact ha
  · exact h _ e

theorem wider_book (f : I → Int) (a : I) {is js : List I}
    (h : ∀ x, x ∈ is → x ∈ js) : f (best f a js) ≤ f (best f a is) :=
  best_lower _ _ _ (best_seed _ _ _) (fun _ e => best_entry f a (h _ e))

theorem book_permutation (f : I → Int) (a : I) {is js : List I}
    (h : ∀ x, x ∈ is ↔ x ∈ js) : f (best f a js) = f (best f a is) :=
  ile_antisymm (wider_book _ _ (fun x => (h x).mp)) (wider_book _ _ (fun x => (h x).mpr))

def finish (f : I → J → Int) (c : J) (cs : List J) (a : I) :=
  f a (best (f a) c cs)

def greedy (g : I → Int) (f : I → J → Int) (c : J) (cs : List J) (a b : I) :=
  finish f c cs (pick g a b)

def beam (f : I → J → Int) (c : J) (cs : List J) (a b : I) :=
  finish f c cs (pick (finish f c cs) a b)

theorem beam_dominates (g : I → Int) (f : I → J → Int) (c : J) (cs : List J) (a b : I) :
    beam f c cs a b ≤ greedy g f c cs a b := by
  unfold greedy
  rcases pick_member g a b with h|h
  · rw [h]; exact pick_first_bound _ _ _
  · rw [h]; exact pick_second_bound _ _ _

theorem beam_optimal (f : I → J → Int) (c : J) (cs : List J) {a b x : I} {y : J}
    (h : x = a ∨ x = b) (k : y = c ∨ y ∈ cs) : beam f c cs a b ≤ f x y := by
  have e : finish f c cs x ≤ f x y := by
    rcases k with u|u
    · rw [u]; exact best_seed _ _ _
    · exact best_entry _ _ u
  apply ile_trans_af _ e
  rcases h with u|u
  · rw [u]; exact pick_first_bound _ _ _
  · rw [u]; exact pick_second_bound _ _ _

theorem beam_attains (f : I → J → Int) (c : J) (cs : List J) (a b : I) :
    ∃ x y, (x = a ∨ x = b) ∧ (y = c ∨ y ∈ cs) ∧ beam f c cs a b = f x y := by
  let x := pick (finish f c cs) a b
  exact ⟨x, best (f x) c cs, pick_member _ _ _, best_feasible _ _ _, rfl⟩

theorem beam_order (f : I → J → Int) (c : J) (cs : List J) (a b : I) :
    beam f c cs a b = beam f c cs b a := pick_score_symmetry _ _ _

theorem beam_expansion (f : I → J → Int) (c : J) (a b : I)
    {cs ds : List J} (h : ∀ y, y ∈ cs → y ∈ ds) : beam f c ds a b ≤ beam f c cs a b := by
  obtain ⟨x, y, hx, hy, e⟩ := beam_attains f c cs a b
  rw [e]
  exact beam_optimal f c ds hx (hy.imp_right (h y))

theorem beam_strict {g : I → Int} {f : I → J → Int} {c : J} {cs : List J} {a b : I}
    (h : g a ≤ g b) (k : finish f c cs b < finish f c cs a) :
    beam f c cs a b < greedy g f c cs a b := by
  unfold greedy beam
  rw [pick_left h, pick_right k]
  exact k

theorem beam_agreement {g : I → Int} {f : I → J → Int} {c : J} {cs : List J} {a b : I}
    (h : g a ≤ g b) (k : finish f c cs a ≤ finish f c cs b) :
    beam f c cs a b = greedy g f c cs a b := by
  unfold greedy beam
  rw [pick_left h, pick_left k]

def vectorCost (is : List I) (x a b : I → Int) := total is fun i => sq (x i-(a i+b i))

theorem additive_beam (is : List I) (x a b c : I → Int) (cs : List (I → Int)) :
    beam (vectorCost is x) c cs a b ≤
      greedy (fun u => total is (fun i => sq (x i-u i))) (vectorCost is x) c cs a b :=
  beam_dominates _ _ _ _ _ _

theorem vector_nonnegative (is : List I) (x a b : I → Int) : 0 ≤ vectorCost is x a b := by
  rw [← total_zero is]
  exact total_mono is (fun _ => isq_nonneg_af _)

theorem exact_pair (is : List I) (x a b : I → Int) (h : ∀ i, x i = a i + b i) :
    vectorCost is x a b = 0 := by
  apply Eq.trans _ (total_zero is)
  apply total_congr
  intro i
  rw [h, isub_self]
  rfl

theorem exact_recovery (is : List I) (x a b c : I → Int) (cs : List (I → Int))
    {u v : I → Int} (hu : u = a ∨ u = b) (hv : v = c ∨ v ∈ cs)
    (h : ∀ i, x i = u i + v i) : beam (vectorCost is x) c cs a b = 0 := by
  have p := beam_optimal (vectorCost is x) c cs hu hv
  rw [exact_pair is _ _ _ h] at p
  exact ile_antisymm p (vector_nonnegative _ _ _ _)

theorem strict_codebook_gain :
    greedy (fun a => sq (10-a)) (fun a b => sq (10-(a+b))) 0 [5] 9 5 = 1 ∧
    beam (fun a b => sq (10-(a+b))) 0 [5] 9 5 = 0 := by decide

def dist (x a b : Int) := sq (x - (a + b))

theorem residual_update (x a b : Int) :
    dist x a b = sq (x - a) - (2*b*(x - a)) + sq b :=
  poly_eq_of_norm (values [x, a, b])
    ((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)))
    ((var 0 - var 1)*(var 0 - var 1) - (2*var 2*(var 0 - var 1)) + (var 2*var 2)) rfl

theorem code_order_invariance (x a b : Int) :
    dist x a b = dist x b a :=
  poly_eq_of_norm (values [x, a, b])
    ((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)))
    ((var 0 - (var 2 + var 1))*(var 0 - (var 2 + var 1))) rfl

theorem codebook_gauge (x a t b : Int) :
    dist x (a + t) (b - t) = dist x a b :=
  poly_eq_of_norm (values [x, a, t, b])
    ((var 0 - (var 1 + var 2 + (var 3 - var 2)))*(var 0 - (var 1 + var 2 + (var 3 - var 2))))
    ((var 0 - (var 1 + var 3))*(var 0 - (var 1 + var 3))) rfl

theorem codebook_translation (x t a b : Int) :
    dist (x + t) (a + t) b = dist x a b :=
  poly_eq_of_norm (values [x, t, a, b])
    ((var 0 + var 1 - (var 2 + var 1 + var 3))*(var 0 + var 1 - (var 2 + var 1 + var 3)))
    ((var 0 - (var 2 + var 3))*(var 0 - (var 2 + var 3))) rfl

theorem residual_rescale (s x a b : Int) :
    dist (s*x) (s*a) (s*b) = sq s*dist x a b :=
  poly_eq_of_norm (values [s, x, a, b])
    ((var 0*var 1 - (var 0*var 2 + (var 0*var 3)))*(var 0*var 1 - (var 0*var 2 + (var 0*var 3))))
    (var 0*var 0*((var 1 - (var 2 + var 3))*(var 1 - (var 2 + var 3)))) rfl

theorem first_swap_gain (x a b c : Int) :
    dist x a b - dist x c b = (c - a)*(2*(x - b) - a - c) :=
  poly_eq_of_norm (values [x, a, b, c])
    ((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)) - ((var 0 - (var 3 + var 2))*(var 0 - (var 3 +
      var 2))))
    ((var 3 - var 1)*(2*(var 0 - var 2) - var 1 - var 3)) rfl

theorem two_swaps (x a b c d : Int) :
    dist x a b - dist x c b - dist x a d + dist x c d = 2*(a - c)*(b - d) :=
  poly_eq_of_norm (values [x, a, b, c, d])
    ((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)) - ((var 0 - (var 3 + var 2))*(var 0 - (var 3 +
      var 2))) - ((var 0 - (var 1 + var 4))*(var 0 - (var 1 + var 4))) + ((var 0 - (var 3 + var
      4))*(var 0 - (var 3 + var 4))))
    (2*(var 1 - var 3)*(var 2 - var 4)) rfl

theorem centroid_pair (x a b y : Int) :
    dist x a b + dist y a b = 2*sq (a + b) - (2*(x + y)*(a + b)) + sq x + sq y :=
  poly_eq_of_norm (values [x, a, b, y])
    ((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)) + ((var 3 - (var 1 + var 2))*(var 3 - (var 1 +
      var 2))))
    (2*((var 1 + var 2)*(var 1 + var 2)) - (2*(var 0 + var 3)*(var 1 + var 2)) + (var 0*var 0) + (var
      3*var 3)) rfl

theorem cluster_split (x a b y : Int) :
    2*(dist x a b + dist y a b) = sq (x - y) + sq (x + y - (2*(a + b))) :=
  poly_eq_of_norm (values [x, a, b, y])
    (2*((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)) + ((var 3 - (var 1 + var 2))*(var 3 - (var 1
      + var 2)))))
    ((var 0 - var 3)*(var 0 - var 3) + ((var 0 + var 3 - (2*(var 1 + var 2)))*(var 0 + var 3 - (2*(var 1
      + var 2))))) rfl

theorem cluster_floor (x y a b : Int) :
    sq (x - y) ≤ 2*(dist x a b + dist y a b) := by
  apply ile_of_sub_nonneg
  have e : 2*(dist x a b + dist y a b) - sq (x - y) = sq (x + y - (2*(a + b))) :=
    poly_eq_of_norm (values [x, a, b, y])
      (2*((var 0 - (var 1 + var 2))*(var 0 - (var 1 + var 2)) + ((var 3 - (var 1 + var 2))*(var 3 - (var 1
        + var 2)))) - ((var 0 - var 3)*(var 0 - var 3)))
      ((var 0 + var 3 - (2*(var 1 + var 2)))*(var 0 + var 3 - (2*(var 1 + var 2)))) rfl
  rw [e]
  exact isq_nonneg_af _

end ExactCert10.Quant
