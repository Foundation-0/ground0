-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Joseph covariance, optimal gain and Schur complements

The integer arithmetic and polynomial normaliser are adapted from
OnlineSoftmaxMonoidCore in the preceding package. All five modules use
this local arithmetic so that they can be replayed from Init alone.
-/

namespace ExactCert4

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

theorem min_left {x y : Int} (h : x ≤ y) : min x y = x := by
  rw [Int.min_def, ite_eq_left h]

theorem min_right {x y : Int} (h : y ≤ x) : min x y = y := by
  rw [Int.min_def]
  by_cases g : x ≤ y
  · rw [ite_eq_left g, ile_antisymm g h]
  · rw [ite_eq_right g]

theorem shared_swap (x y : Int) : min x y = min y x := by
  cases ile_total x y with
  | inl h => rw [min_left h, min_right h]
  | inr h => rw [min_right h, min_left h]

theorem shared_glb {x y z : Int} (a : z ≤ x) (b : z ≤ y) : z ≤ min x y := by
  cases ile_total x y with
  | inl h => rw [min_left h]; exact a
  | inr h => rw [min_right h]; exact b

theorem shared_shift (x y c : Int) : min (x+c) (y+c) = min x y + c := by
  cases ile_total x y with
  | inl h => rw [min_left h, min_left (iadd_le_iadd_af h (ile_refl_af c))]
  | inr h => rw [min_right h, min_right (iadd_le_iadd_af h (ile_refl_af c))]

end ExactCert4

namespace ExactCert4.Kalman
open PExpr Finite

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ## Schur elimination in two coordinates

All entries are integers. A pivot may vanish. A nonzero pivot can be
cancelled in an equality, but its sign matters in an inequality.
-/

/-- The same formulas build the integer forms and their polynomial certificates. -/
def det2 {A : Type} [Mul A] [Sub A] (a b d : A) := a*d - b*b
def q2 {A : Type} [Mul A] [Add A] [OfNat A 2] (a b d x y : A) := a*x*x + 2*b*x*y + d*y*y
def psd2 (a b d : Int) := ∀ x y, 0 ≤ q2 a b d x y
def bil2 {A : Type} [Mul A] [Add A] (a b d x y u v : A) := a*x*u + b*(x*v+y*u) + d*y*v

theorem cancel_positive_factor {a x : Int} (ha : 0 ≤ a) (hn : a ≠ 0)
    (h : 0 ≤ a*x) : 0 ≤ x := by
  cases ile_total 0 x with
  | inl hx => exact hx
  | inr hx =>
    have t := imul_le_left ha hx
    rw [imul_zero] at t
    rw [imul_cancel_ne_zero_af hn ((ile_antisymm t h).trans (imul_zero a).symm)]
    exact ile_refl_af _

theorem square_vanishes {x : Int} (h : x*x ≤ 0) : x = 0 := by
  by_cases e : x = 0
  · exact e
  · exact imul_cancel_ne_zero_af e ((ile_antisymm h (isq_nonneg_af x)).trans (imul_zero x).symm)

theorem det2_swap (a b d : Int) : det2 a b d = det2 d b a := by
  unfold det2
  rw [imul_comm a]

theorem schur2_det (a b d : Int) : a * det2 a b d = a*a*d - a*b*b := by
  unfold det2
  rw [imul_sub, imul_assoc, imul_assoc]

theorem schur2_complete (a b d x y : Int) :
    a * q2 a b d x y = (a*x+b*y)*(a*x+b*y) + det2 a b d * (y*y) := by
  exact poly_eq_of_norm (values [a,b,d,x,y])
    (var 0*(var 0*var 3*var 3+2*var 1*var 3*var 4+var 2*var 4*var 4))
    ((var 0*var 3+var 1*var 4)*(var 0*var 3+var 1*var 4)+(var 0*var 2-var 1*var 1)*(var 4*var 4)) rfl

theorem q2_swap (a b d x y : Int) : q2 a b d x y = q2 d b a y x := by
  exact poly_eq_of_norm (values [a,b,d,x,y])
    (var 0*var 3*var 3+2*var 1*var 3*var 4+var 2*var 4*var 4)
    (var 2*var 4*var 4+2*var 1*var 4*var 3+var 0*var 3*var 3) rfl

theorem schur2_trailing (a b d x y : Int) :
    d * q2 a b d x y = (b*x+d*y)*(b*x+d*y) + det2 a b d * (x*x) := by
  rw [q2_swap, schur2_complete, det2_swap, iadd_comm (d*y)]

theorem schur2_null_direction (a b d : Int) :
    q2 a b d (-b) a = a * det2 a b d := by
  exact poly_eq_of_norm (values [a,b,d])
    (var 0*(-var 1)*(-var 1)+2*var 1*(-var 1)*var 0+var 2*var 0*var 0)
    (var 0*(var 0*var 2-var 1*var 1)) rfl

theorem schur2_shear (a b d u y : Int) :
    q2 a b d (u-b*y) (a*y) = a*(u*u + det2 a b d * (y*y)) := by
  exact poly_eq_of_norm (values [a,b,d,u,y])
    (var 0*(var 3-var 1*var 4)*(var 3-var 1*var 4)+2*var 1*(var 3-var 1*var 4)*(var 0*var 4)+
      var 2*(var 0*var 4)*(var 0*var 4))
    (var 0*(var 3*var 3+(var 0*var 2-var 1*var 1)*(var 4*var 4))) rfl

theorem zero_pivot {b d : Int} (h : 0 ≤ det2 0 b d) : b = 0 := by
  unfold det2 at h
  rw [izero_mul] at h
  exact square_vanishes (ile_of_sub_nonneg h)

theorem schur2_psd {a b d : Int} (ha : 0 ≤ a) (hn : a ≠ 0) (h : 0 ≤ det2 a b d) :
    psd2 a b d := by
  intro x y
  apply cancel_positive_factor ha hn
  rw [schur2_complete]
  exact ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af h (isq_nonneg_af _))

theorem sylvester2 {a b d : Int} (ha : 0 ≤ a) (hd : 0 ≤ d) (h : 0 ≤ det2 a b d) :
    psd2 a b d := by
  by_cases z : a = 0
  · subst a
    rw [zero_pivot h]
    intro x y
    unfold q2
    rw [izero_mul, izero_mul, imul_zero, izero_mul, izero_mul, izero_add, izero_add, imul_assoc]
    exact imul_nonneg_af hd (isq_nonneg_af _)
  · exact schur2_psd ha z h

theorem psd2_first {a b d : Int} (h : psd2 a b d) : 0 ≤ a := by
  have e := h 1 0
  unfold q2 at e
  rw [imul_one, imul_one, imul_zero, imul_zero, iadd_zero, iadd_zero] at e
  exact e

theorem psd2_swap {a b d : Int} (h : psd2 a b d) : psd2 d b a := by
  intro x y
  rw [q2_swap]
  exact h y x

theorem psd2_det {a b d : Int} (h : psd2 a b d) : 0 ≤ det2 a b d := by
  by_cases ha : a = 0
  · subst a
    by_cases hd : d = 0
    · subst d
      have t := h (-b) 1
      have e : q2 0 b 0 (-b) 1 = 2 * det2 0 b 0 := by
        exact poly_eq_of_norm (values [b])
          (0*(-var 0)*(-var 0)+2*var 0*(-var 0)*1+0*1*1)
          (2*(0*0-var 0*var 0)) rfl
      rw [e] at t
      exact cancel_positive_factor (ile_nonneg_ofNat 2) (by decide) t
    · have t := psd2_swap h (-b) d
      rw [schur2_null_direction, det2_swap] at t
      exact cancel_positive_factor (psd2_first (psd2_swap h)) hd t
  · have t := h (-b) a
    rw [schur2_null_direction] at t
    exact cancel_positive_factor (psd2_first h) ha t

theorem principal_minors2 (a b d : Int) :
    psd2 a b d ↔ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ det2 a b d :=
  ⟨fun h => ⟨psd2_first h, psd2_first (psd2_swap h), psd2_det h⟩,
   fun h => sylvester2 h.1 h.2.1 h.2.2⟩

theorem psd2_correlation {a b d : Int} (h : psd2 a b d) : b*b ≤ a*d :=
  ile_of_sub_nonneg (psd2_det h)

theorem psd2_diagonal_bound {a b d : Int} (h : psd2 a b d) :
    2*b ≤ a+d := by
  apply ile_of_sub_nonneg
  have e : a+d-2*b = q2 a b d 1 (-1) := by
    exact poly_eq_of_norm (values [a,b,d])
      (var 0+var 2-2*var 1)
      (var 0*1*1+2*var 1*1*(-1)+var 2*(-1)*(-1)) rfl
  rw [e]
  exact h _ _

theorem trace_det_discriminant (a b d : Int) :
    (a+d)*(a+d)-4*det2 a b d = (a-d)*(a-d) + 4*(b*b) := by
  exact poly_eq_of_norm (values [a,b,d])
    ((var 0+var 2)*(var 0+var 2)-4*(var 0*var 2-var 1*var 1))
    ((var 0-var 2)*(var 0-var 2)+4*(var 1*var 1)) rfl

theorem det_trace_bound (a b d : Int) : 4*det2 a b d ≤ (a+d)*(a+d) := by
  apply ile_of_sub_nonneg
  rw [trace_det_discriminant]
  exact ile_add_nonneg (isq_nonneg_af _) (imul_nonneg_af (ile_nonneg_ofNat 4) (isq_nonneg_af _))

theorem bil2_symmetric (a b d x y u v : Int) : bil2 a b d x y u v = bil2 a b d u v x y := by
  exact poly_eq_of_norm (values [a,b,d,x,y,u,v])
    (var 0*var 3*var 5+var 1*(var 3*var 6+var 4*var 5)+var 2*var 4*var 6)
    (var 0*var 5*var 3+var 1*(var 5*var 4+var 6*var 3)+var 2*var 6*var 4) rfl

theorem q2_polarization (a b d x y u v : Int) :
    q2 a b d (x+u) (y+v) - q2 a b d x y - q2 a b d u v = 2*bil2 a b d x y u v := by
  exact poly_eq_of_norm (values [a,b,d,x,y,u,v])
    (q2 (var 0) (var 1) (var 2) (var 3+var 5) (var 4+var 6) -
      q2 (var 0) (var 1) (var 2) (var 3) (var 4) -
      q2 (var 0) (var 1) (var 2) (var 5) (var 6))
    (2 * bil2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)) rfl

theorem congruence2 (a b d r s t u x y : Int) :
    q2 (q2 a b d r s) (bil2 a b d r s t u) (q2 a b d t u) x y =
      q2 a b d (r*x+t*y) (s*x+u*y) := by
  exact poly_eq_of_norm (values [a,b,d,r,s,t,u,x,y])
    (q2 (q2 (var 0) (var 1) (var 2) (var 3) (var 4))
      (bil2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
      (q2 (var 0) (var 1) (var 2) (var 5) (var 6)) (var 7) (var 8))
    (q2 (var 0) (var 1) (var 2) (var 3*var 7+var 5*var 8) (var 4*var 7+var 6*var 8)) rfl

theorem psd2_congruence {a b d : Int} (h : psd2 a b d) (r s t u : Int) :
    psd2 (q2 a b d r s) (bil2 a b d r s t u) (q2 a b d t u) := by
  intro x y
  rw [congruence2]
  exact h _ _

theorem det_congruence2 (a b d r s t u : Int) :
    det2 (q2 a b d r s) (bil2 a b d r s t u) (q2 a b d t u) =
      det2 a b d * ((r*u-s*t)*(r*u-s*t)) := by
  exact poly_eq_of_norm (values [a,b,d,r,s,t,u])
    (det2 (q2 (var 0) (var 1) (var 2) (var 3) (var 4))
      (bil2 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6))
      (q2 (var 0) (var 1) (var 2) (var 5) (var 6)))
    (det2 (var 0) (var 1) (var 2) * ((var 3*var 6-var 4*var 5)*(var 3*var 6-var 4*var 5))) rfl

theorem psd2_cauchy {a b d : Int} (h : psd2 a b d) (r s t u : Int) :
    bil2 a b d r s t u * bil2 a b d r s t u ≤ q2 a b d r s * q2 a b d t u :=
  psd2_correlation (psd2_congruence h r s t u)

/-! ## Three principal coordinates

The upper triangle is (a,b,c,d,e,f) in row order. After eliminating
the first coordinate the lower block has entries ad−b², ae−bc, af−c².
-/

def cross {A : Type} [Mul A] [Sub A] (a b c e : A) := a*e-b*c

def det3 {A : Type} [Mul A] [Add A] [Sub A] (a b c d e f : A) := a*det2 d e f - b*(b*f-e*c) + c*(b*e-d*c)

def q3 {A : Type} [Mul A] [Add A] [OfNat A 2] (a b c d e f x y z : A) := a*x*x + 2*x*(b*y+c*z) + q2 d e f y z

def bil3 {A : Type} [Mul A] [Add A] (a b c d e f x y z u v w : A) :=
  a*x*u + b*(x*v+y*u) + c*(x*w+z*u) + bil2 d e f y z v w

def psd3 (a b c d e f : Int) := ∀ x y z, 0 ≤ q3 a b c d e f x y z

theorem schur3_det (a b c d e f : Int) :
    det2 (det2 a b d) (cross a b c e) (det2 a c f) = a * det3 a b c d e f := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f])
    ((var 0*var 3-var 1*var 1)*(var 0*var 5-var 2*var 2)-(var 0*var 4-var 1*var 2)*(var 0*var 4-var 1*var 2))
    (var 0*(var 0*(var 3*var 5-var 4*var 4)-var 1*(var 1*var 5-var 4*var 2)+var 2*(var 1*var 4-var 3*var 2))) rfl

theorem det3_block (a b c d e f : Int) :
    det3 a b c d e f = a*det2 d e f - q2 f (-e) d b c := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f])
    (var 0*(var 3*var 5-var 4*var 4)-var 1*(var 1*var 5-var 4*var 2)+var 2*(var 1*var 4-var 3*var 2))
    (var 0*(var 3*var 5-var 4*var 4)-(var 5*var 1*var 1+2*(-var 4)*var 1*var 2+var 3*var 2*var 2)) rfl

theorem det3_cycle (a b c d e f : Int) :
    det3 a b c d e f = det3 d e b f c a := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f])
    (var 0*(var 3*var 5-var 4*var 4)-var 1*(var 1*var 5-var 4*var 2)+var 2*(var 1*var 4-var 3*var 2))
    (var 3*(var 5*var 0-var 2*var 2)-var 4*(var 4*var 0-var 2*var 1)+var 1*(var 4*var 2-var 5*var 1)) rfl

theorem q3_cycle (a b c d e f x y z : Int) :
    q3 a b c d e f x y z = q3 d e b f c a y z x := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f,x,y,z])
    (var 0*var 6*var 6+2*var 6*(var 1*var 7+var 2*var 8)+(var 3*var 7*var 7+2*var 4*var 7*var 8+var 5*var 8*var 8))
    (var 3*var 7*var 7+2*var 7*(var 4*var 8+var 1*var 6)+(var 5*var 8*var 8+2*var 2*var 8*var 6+var 0*var 6*var 6)) rfl

theorem schur3_complete (a b c d e f x y z : Int) :
    a * q3 a b c d e f x y z = (a*x+b*y+c*z)*(a*x+b*y+c*z) +
      q2 (det2 a b d) (cross a b c e) (det2 a c f) y z := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f,x,y,z])
    (var 0 * q3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
    ((var 0*var 6+var 1*var 7+var 2*var 8)*(var 0*var 6+var 1*var 7+var 2*var 8) +
      q2 (det2 (var 0) (var 1) (var 3)) (cross (var 0) (var 1) (var 2) (var 4))
      (det2 (var 0) (var 2) (var 5)) (var 7) (var 8)) rfl

theorem schur3_shear (a b c d e f u y z : Int) :
    q3 a b c d e f (u-b*y-c*z) (a*y) (a*z) =
      a * (u*u + q2 (det2 a b d) (cross a b c e) (det2 a c f) y z) := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f,u,y,z])
    (q3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
      (var 6-var 1*var 7-var 2*var 8) (var 0*var 7) (var 0*var 8))
    (var 0 * (var 6*var 6 + q2 (det2 (var 0) (var 1) (var 3))
      (cross (var 0) (var 1) (var 2) (var 4)) (det2 (var 0) (var 2) (var 5))
      (var 7) (var 8))) rfl

theorem schur3_psd {a b c d e f : Int} (ha : 0 ≤ a) (hn : a ≠ 0)
    (h : psd2 (det2 a b d) (cross a b c e) (det2 a c f)) : psd3 a b c d e f := by
  intro x y z
  apply cancel_positive_factor ha hn
  rw [schur3_complete]
  exact ile_add_nonneg (isq_nonneg_af _) (h y z)

theorem psd3_cycle {a b c d e f : Int} (h : psd3 a b c d e f) : psd3 d e b f c a := by
  intro y z x
  rw [← q3_cycle]
  exact h x y z

theorem psd3_trailing {a b c d e f : Int} (h : psd3 a b c d e f) : psd2 d e f := by
  intro y z
  have t := h 0 y z
  unfold q3 at t
  rw [imul_zero, imul_zero, izero_mul, izero_add, izero_add] at t
  exact t

theorem psd3_first {a b c d e f : Int} (h : psd3 a b c d e f) : 0 ≤ a :=
  psd2_first (psd3_trailing (psd3_cycle (psd3_cycle h)))

theorem psd3_schur {a b c d e f : Int} (h : psd3 a b c d e f) (hn : a ≠ 0) :
    psd2 (det2 a b d) (cross a b c e) (det2 a c f) := by
  intro y z
  have t := h (0-b*y-c*z) (a*y) (a*z)
  rw [schur3_shear, izero_mul, izero_add] at t
  exact cancel_positive_factor (psd3_first h) hn t

theorem schur3_iff {a b c d e f : Int} (ha : 0 ≤ a) (hn : a ≠ 0) :
    psd3 a b c d e f ↔ psd2 (det2 a b d) (cross a b c e) (det2 a c f) :=
  ⟨fun h => psd3_schur h hn, schur3_psd ha hn⟩

theorem psd3_zero_row {b c d e f : Int} (h : psd3 0 b c d e f) : b = 0 ∧ c = 0 :=
  ⟨zero_pivot (psd2_det (psd3_trailing (psd3_cycle (psd3_cycle h)))),
   zero_pivot (psd2_det (psd2_swap (psd3_trailing (psd3_cycle h))))⟩

theorem psd3_det {a b c d e f : Int} (h : psd3 a b c d e f) : 0 ≤ det3 a b c d e f := by
  by_cases hn : a = 0
  · subst a
    obtain ⟨rfl, rfl⟩ := psd3_zero_row h
    unfold det3
    rw [izero_mul, izero_mul, izero_mul, isub_self, iadd_zero]
    exact ile_refl_af _
  · have t := psd2_det (psd3_schur h hn)
    rw [schur3_det] at t
    exact cancel_positive_factor (psd3_first h) hn t

theorem sylvester3 {a b c d e f : Int} (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hab : 0 ≤ det2 a b d) (hac : 0 ≤ det2 a c f) (hef : 0 ≤ det2 d e f)
    (h : 0 ≤ det3 a b c d e f) : psd3 a b c d e f := by
  by_cases hn : a = 0
  · subst a
    rw [zero_pivot hab, zero_pivot hac]
    intro x y z
    unfold q3
    rw [izero_mul, izero_mul, izero_mul, izero_mul, izero_add, izero_add, imul_zero, izero_add]
    exact sylvester2 hd hf hef y z
  · apply schur3_psd ha hn
    apply sylvester2 hab hac
    rw [schur3_det]
    exact imul_nonneg_af ha h

theorem principal_minors3 (a b c d e f : Int) :
    psd3 a b c d e f ↔ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ f ∧ 0 ≤ det2 a b d ∧
      0 ≤ det2 a c f ∧ 0 ≤ det2 d e f ∧ 0 ≤ det3 a b c d e f := by
  constructor
  · intro h
    have t := psd3_cycle h
    have u := psd3_cycle t
    exact ⟨psd3_first h, psd3_first t, psd3_first u, psd2_det (psd3_trailing u),
      psd2_det (psd2_swap (psd3_trailing t)), psd2_det (psd3_trailing h), psd3_det h⟩
  · rintro ⟨ha,hd,hf,hab,hac,hef,h⟩
    exact sylvester3 ha hd hf hab hac hef h

theorem congruence3 (a b c d e f r s t u v w i j k x y z : Int) :
    q3 (q3 a b c d e f r s t) (bil3 a b c d e f r s t u v w)
      (bil3 a b c d e f r s t i j k) (q3 a b c d e f u v w)
      (bil3 a b c d e f u v w i j k) (q3 a b c d e f i j k) x y z =
    q3 a b c d e f (r*x+u*y+i*z) (s*x+v*y+j*z) (t*x+w*y+k*z) := by
  exact poly_eq_of_norm (values [a,b,c,d,e,f,r,s,t,u,v,w,i,j,k,x,y,z])
    (q3 (q3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8))
      (bil3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) (var 11))
      (bil3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 12) (var 13) (var 14))
      (q3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 9) (var 10) (var 11))
      (bil3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 9) (var 10) (var 11) (var 12) (var 13) (var 14))
      (q3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 12) (var 13) (var 14))
      (var 15) (var 16) (var 17))
    (q3 (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6*var 15+var 9*var 16+var 12*var 17)
      (var 7*var 15+var 10*var 16+var 13*var 17)
      (var 8*var 15+var 11*var 16+var 14*var 17)) rfl

theorem psd3_congruence {a b c d e f : Int} (h : psd3 a b c d e f)
    (r s t u v w i j k : Int) :
    psd3 (q3 a b c d e f r s t) (bil3 a b c d e f r s t u v w)
      (bil3 a b c d e f r s t i j k) (q3 a b c d e f u v w)
      (bil3 a b c d e f u v w i j k) (q3 a b c d e f i j k) := by
  intro x y z
  rw [congruence3]
  exact h _ _ _

theorem schur3_inertia (a b c d e f x y z : Int) :
    det2 a b d * (a*q3 a b c d e f x y z) =
      det2 a b d * ((a*x+b*y+c*z)*(a*x+b*y+c*z)) +
      ((det2 a b d*y+cross a b c e*z)*(det2 a b d*y+cross a b c e*z) +
       a*det3 a b c d e f*(z*z)) := by
  rw [schur3_complete, imul_add, schur2_complete, schur3_det]

/-! ## Rank-one modification and the Woodbury numerator

For a 2 × 2 symmetric A, put D = det A, w = adj(A) u and
t = uᵀ w. The inverse numerator for A + k u uᵀ is
(D + k t) adj(A) − k w wᵀ, with denominator D (D + k t).
-/

def outer {A : Type} [Mul A] [Add A] (a k u v : A) := a+k*u*v
def adjX {A : Type} [Mul A] [Sub A] (b d x y : A) := d*x-b*y
def adjY {A : Type} [Mul A] [Sub A] (a b x y : A) := a*y-b*x
def leverage {A : Type} [Mul A] [Add A] [Neg A] [OfNat A 2] (a b d x y : A) := q2 d (-b) a x y

theorem adj_solve_first (a b d x y : Int) :
    a*adjX b d x y + b*adjY a b x y = det2 a b d*x := by
  exact poly_eq_of_norm (values [a,b,d,x,y])
    (var 0*(var 2*var 3-var 1*var 4)+var 1*(var 0*var 4-var 1*var 3))
    ((var 0*var 2-var 1*var 1)*var 3) rfl

theorem adj_solve_second (a b d x y : Int) :
    b*adjX b d x y + d*adjY a b x y = det2 a b d*y := by
  exact poly_eq_of_norm (values [a,b,d,x,y])
    (var 1*(var 2*var 3-var 1*var 4)+var 2*(var 0*var 4-var 1*var 3))
    ((var 0*var 2-var 1*var 1)*var 4) rfl

theorem leverage_dot (a b d x y : Int) :
    leverage a b d x y = x*adjX b d x y + y*adjY a b x y := by
  exact poly_eq_of_norm (values [a,b,d,x,y])
    (var 2*var 3*var 3+2*(-var 1)*var 3*var 4+var 0*var 4*var 4)
    (var 3*(var 2*var 3-var 1*var 4)+var 4*(var 0*var 4-var 1*var 3)) rfl

theorem adjugate_psd {a b d : Int} (h : psd2 a b d) : psd2 d (-b) a := by
  apply sylvester2 (psd2_first (psd2_swap h)) (psd2_first h)
  unfold det2
  rw [ineg_mul, imul_neg, ineg_neg, imul_comm d]
  exact psd2_det h

theorem adjugate_energy (a b d x y : Int) :
    q2 a b d (adjX b d x y) (adjY a b x y) = det2 a b d * leverage a b d x y := by
  exact poly_eq_of_norm (values [a,b,d,x,y])
    (q2 (var 0) (var 1) (var 2) (adjX (var 1) (var 2) (var 3) (var 4))
      (adjY (var 0) (var 1) (var 3) (var 4)))
    (det2 (var 0) (var 1) (var 2) * leverage (var 0) (var 1) (var 2) (var 3) (var 4)) rfl

theorem rank_one_det (a b d k u v : Int) :
    det2 (outer a k u u) (outer b k u v) (outer d k v v) =
      det2 a b d + k*leverage a b d u v := by
  exact poly_eq_of_norm (values [a,b,d,k,u,v])
    ((var 0+var 3*var 4*var 4)*(var 2+var 3*var 5*var 5)-(var 1+var 3*var 4*var 5)*(var 1+var 3*var 4*var 5))
    (var 0*var 2-var 1*var 1+var 3*(var 2*var 4*var 4+2*(-var 1)*var 4*var 5+var 0*var 5*var 5)) rfl

theorem rank_one_quadratic (a b d k u v x y : Int) :
    q2 (outer a k u u) (outer b k u v) (outer d k v v) x y =
      q2 a b d x y + k*((u*x+v*y)*(u*x+v*y)) := by
  exact poly_eq_of_norm (values [a,b,d,k,u,v,x,y])
    ((var 0+var 3*var 4*var 4)*var 6*var 6+2*(var 1+var 3*var 4*var 5)*var 6*var 7+(var 2+var 3*var 5*var 5)*var 7*var 7)
    (var 0*var 6*var 6+2*var 1*var 6*var 7+var 2*var 7*var 7+var 3*((var 4*var 6+var 5*var 7)*(var 4*var 6+var 5*var 7))) rfl

theorem rank_one_psd {a b d k : Int} (h : psd2 a b d) (hk : 0 ≤ k) (u v : Int) :
    psd2 (outer a k u u) (outer b k u v) (outer d k v v) := by
  intro x y
  rw [rank_one_quadratic]
  exact ile_add_nonneg (h _ _) (imul_nonneg_af hk (isq_nonneg_af _))

theorem rank_one_det_mono {a b d k : Int} (h : psd2 a b d) (hk : 0 ≤ k) (u v : Int) :
    det2 a b d ≤ det2 (outer a k u u) (outer b k u v) (outer d k v v) := by
  rw [rank_one_det]
  have t := iadd_le_iadd_af (ile_refl_af (det2 a b d)) (imul_nonneg_af hk (adjugate_psd h u v))
  rw [iadd_zero] at t
  exact t

theorem woodbury_xx (a b d k u v : Int) :
    (det2 a b d + k*leverage a b d u v)*d - k*adjX b d u v*adjX b d u v =
      det2 a b d * outer d k v v := by
  exact poly_eq_of_norm (values [a,b,d,k,u,v])
    (((det2 (var 0) (var 1) (var 2)) + var 3*leverage (var 0) (var 1) (var 2) (var 4) (var 5))*var 2 -
      var 3*(adjX (var 1) (var 2) (var 4) (var 5))*(adjX (var 1) (var 2) (var 4) (var 5)))
    ((det2 (var 0) (var 1) (var 2)) * outer (var 2) (var 3) (var 5) (var 5)) rfl

theorem woodbury_xy (a b d k u v : Int) :
    (det2 a b d + k*leverage a b d u v)*(-b) - k*adjX b d u v*adjY a b u v =
      det2 a b d * (-outer b k u v) := by
  exact poly_eq_of_norm (values [a,b,d,k,u,v])
    (((det2 (var 0) (var 1) (var 2)) + var 3*leverage (var 0) (var 1) (var 2) (var 4) (var 5))*(-var 1) -
      var 3*(adjX (var 1) (var 2) (var 4) (var 5))*(adjY (var 0) (var 1) (var 4) (var 5)))
    ((det2 (var 0) (var 1) (var 2)) * (-outer (var 1) (var 3) (var 4) (var 5))) rfl

theorem woodbury_yy (a b d k u v : Int) :
    (det2 a b d + k*leverage a b d u v)*a - k*adjY a b u v*adjY a b u v =
      det2 a b d * outer a k u u := by
  exact poly_eq_of_norm (values [a,b,d,k,u,v])
    (((det2 (var 0) (var 1) (var 2)) + var 3*leverage (var 0) (var 1) (var 2) (var 4) (var 5))*var 0 -
      var 3*(adjY (var 0) (var 1) (var 4) (var 5))*(adjY (var 0) (var 1) (var 4) (var 5)))
    ((det2 (var 0) (var 1) (var 2)) * outer (var 0) (var 3) (var 4) (var 4)) rfl

theorem woodbury_rank_one (a b d k u v x y : Int) :
    (det2 a b d + k*leverage a b d u v)*leverage a b d x y -
      k*((adjX b d u v*x+adjY a b u v*y)*(adjX b d u v*x+adjY a b u v*y)) =
    det2 a b d * leverage (outer a k u u) (outer b k u v) (outer d k v v) x y := by
  exact poly_eq_of_norm (values [a,b,d,k,u,v,x,y])
    (((det2 (var 0) (var 1) (var 2)) + var 3*(leverage (var 0) (var 1) (var 2)) (var 4) (var 5)) *
      (leverage (var 0) (var 1) (var 2)) (var 6) (var 7) -
      var 3*((adjX (var 1) (var 2) (var 4) (var 5)*var 6 + adjY (var 0) (var 1) (var 4) (var 5)*var 7) *
        (adjX (var 1) (var 2) (var 4) (var 5)*var 6 + adjY (var 0) (var 1) (var 4) (var 5)*var 7)))
    ((det2 (var 0) (var 1) (var 2)) * leverage (outer (var 0) (var 3) (var 4) (var 4))
      (outer (var 1) (var 3) (var 4) (var 5))
      (outer (var 2) (var 3) (var 5) (var 5)) (var 6) (var 7)) rfl

/-! ## One measurement

The gain is g/t. The posterior numerator carries t², and the
orthogonality equation is g S = t p h. No invertibility is needed.
-/

def noise {A : Type} [Mul A] [Add A] (p r h : A) := h*p*h+r
def scalar {A : Type} [Mul A] [Add A] [Sub A] (p r h t g : A) := (t-g*h)*p*(t-g*h)+g*r*g

theorem woodbury_scalar (p r h : Int) : p*noise p r h - p*h*p*h = p*r := by
  exact poly_eq_of_norm (values [p,r,h])
    (var 0*(var 2*var 0*var 2+var 1)-var 0*var 2*var 0*var 2)
    (var 0*var 1) rfl

theorem innovation_nonneg {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) (h : Int) :
    0 ≤ noise p r h := by
  unfold noise
  rw [imul_comm h, imul_assoc]
  exact ile_add_nonneg (imul_nonneg_af hp (isq_nonneg_af _)) hr

theorem scalar_expand (p r h t g : Int) :
    scalar p r h t g = t*t*p - 2*t*p*h*g + g*g*noise p r h := by
  exact poly_eq_of_norm (values [p,r,h,t,g])
    ((var 3-var 4*var 2)*var 0*(var 3-var 4*var 2)+var 4*var 1*var 4)
    (var 3*var 3*var 0-2*var 3*var 0*var 2*var 4+var 4*var 4*(var 2*var 0*var 2+var 1)) rfl

theorem scalar_psd {p r : Int} (hp : 0 ≤ p) (hr : 0 ≤ r) (h t g : Int) :
    0 ≤ scalar p r h t g := by
  unfold scalar
  rw [imul_comm (t-g*h), imul_assoc, imul_comm g r, imul_assoc r]
  exact ile_add_nonneg (imul_nonneg_af hp (isq_nonneg_af _)) (imul_nonneg_af hr (isq_nonneg_af _))

theorem scalar_square (p r h t g : Int) :
    noise p r h * scalar p r h t g =
      t*t*p*r + (g*noise p r h-t*p*h)*(g*noise p r h-t*p*h) := by
  exact poly_eq_of_norm (values [p,r,h,t,g])
    ((noise (var 0) (var 1) (var 2)) * scalar (var 0) (var 1) (var 2) (var 3) (var 4))
    (var 3*var 3*var 0*var 1 + (var 4*(noise (var 0) (var 1) (var 2))-var 3*var 0*var 2) *
      (var 4*(noise (var 0) (var 1) (var 2))-var 3*var 0*var 2)) rfl

theorem scalar_lower (p r h t g : Int) :
    t*t*p*r ≤ noise p r h * scalar p r h t g := by
  rw [scalar_square]
  have b := iadd_le_iadd_af (ile_refl_af (t*t*p*r)) (isq_nonneg_af (g*noise p r h-t*p*h))
  rw [iadd_zero] at b
  exact b

theorem scalar_optimal_iff (p r h t g : Int) :
    noise p r h * scalar p r h t g = t*t*p*r ↔ g*noise p r h = t*p*h := by
  rw [scalar_square]
  constructor
  · intro e
    have z := iadd_left_cancel (e.trans (iadd_zero _).symm)
    exact isub_eq_zero_iff.mp (square_vanishes (z.symm ▸ ile_refl_af 0))
  · intro e
    rw [e, isub_self, izero_mul, iadd_zero]

theorem scalar_first_variation (p r h t g w : Int) :
    scalar p r h t (g+w) - scalar p r h t g =
      w*w*noise p r h + 2*w*(g*noise p r h-t*p*h) := by
  exact poly_eq_of_norm (values [p,r,h,t,g,w])
    (scalar (var 0) (var 1) (var 2) (var 3) (var 4+var 5) - scalar (var 0) (var 1) (var 2) (var 3) (var 4))
    (var 5*var 5*(noise (var 0) (var 1) (var 2)) + 2*var 5*(var 4*(noise (var 0) (var 1) (var 2))-var 3*var 0*var 2)) rfl

theorem scalar_surplus {p r h t g : Int} (e : g*noise p r h = t*p*h) (w : Int) :
    scalar p r h t (g+w) - scalar p r h t g = w*w*noise p r h := by
  rw [scalar_first_variation, e, isub_self, imul_zero, iadd_zero]

theorem scalar_optimal {p r h t g : Int} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (e : g*noise p r h = t*p*h) (w : Int) : scalar p r h t g ≤ scalar p r h t (g+w) := by
  apply ile_of_sub_nonneg
  rw [scalar_surplus e]
  exact imul_nonneg_af (isq_nonneg_af _) (innovation_nonneg hp hr h)

theorem scalar_gain_value (p r h : Int) :
    scalar p r h (noise p r h) (p*h) = p*r*noise p r h := by
  exact poly_eq_of_norm (values [p,r,h])
    (scalar (var 0) (var 1) (var 2) (noise (var 0) (var 1) (var 2)) (var 0*var 2))
    (var 0*var 1*(noise (var 0) (var 1) (var 2))) rfl

theorem scalar_downdate {p r h t g : Int} (e : g*noise p r h = t*p*h) :
    t*t*p - scalar p r h t g = g*g*noise p r h := by
  rw [scalar_expand, imul_assoc g g, e]
  exact poly_eq_of_norm (values [p,t,h,g])
    (var 1*var 1*var 0-(var 1*var 1*var 0-2*var 1*var 0*var 2*var 3+var 3*(var 1*var 0*var 2)))
    (var 3*(var 1*var 0*var 2)) rfl

theorem scalar_contracts {p r h t g : Int} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (e : g*noise p r h = t*p*h) : scalar p r h t g ≤ t*t*p := by
  apply ile_of_sub_nonneg
  rw [scalar_downdate e]
  exact imul_nonneg_af (isq_nonneg_af _) (innovation_nonneg hp hr h)

theorem scalar_scale (p r h t g k : Int) :
    scalar p r h (k*t) (k*g) = k*k*scalar p r h t g := by
  exact poly_eq_of_norm (values [p,r,h,t,g,k])
    ((var 5*var 3-var 5*var 4*var 2)*var 0*(var 5*var 3-var 5*var 4*var 2)+var 5*var 4*var 1*(var 5*var 4))
    (var 5*var 5*((var 3-var 4*var 2)*var 0*(var 3-var 4*var 2)+var 4*var 1*var 4)) rfl

theorem scalar_noiseless (p h t g : Int) (e : g*h = t) : scalar p 0 h t g = 0 := by
  unfold scalar
  rw [e, isub_self, izero_mul, izero_mul, imul_zero, izero_mul, iadd_zero]

theorem scalar_curvature (p r h t g w : Int) :
    scalar p r h t (g+w) + scalar p r h t (g-w) - 2*scalar p r h t g =
      2*w*w*noise p r h := by
  exact poly_eq_of_norm (values [p,r,h,t,g,w])
    (scalar (var 0) (var 1) (var 2) (var 3) (var 4+var 5) +
      scalar (var 0) (var 1) (var 2) (var 3) (var 4-var 5) -
      2*scalar (var 0) (var 1) (var 2) (var 3) (var 4))
    (2*var 5*var 5*noise (var 0) (var 1) (var 2)) rfl

/-! ## Finite matrices and symmetric forms

A row of M is a covector. Thus mix i M x computes Mᵀx, and the
entries of M P Mᵀ are the pairings of the rows in P. Pointwise
equalities suffice throughout, including when an index set is empty.
-/

variable {I J L : Type}

abbrev Vec (I : Type) := I → Int
abbrev Matrix (I J : Type) := I → Vec J

def plus (x y : Vec I) : Vec I := fun i => x i + y i
def minus (x y : Vec I) : Vec I := fun i => x i - y i
def scale (a : Int) (x : Vec I) : Vec I := fun i => a*x i
def mix (is : List I) (M : Matrix I J) (x : Vec I) : Vec J :=
  fun j => total is (fun i => x i * M i j)

structure Form (I : Type) where
  pair : Vec I → Vec I → Int
  sym : ∀ x y, pair x y = pair y x
  extL : ∀ {x y}, (∀ i, x i = y i) → ∀ z, pair x z = pair y z
  addL : ∀ x y z, pair (plus x y) z = pair x z + pair y z
  mulL : ∀ a x y, pair (scale a x) y = a * pair x y

def PSD (P : Form I) := ∀ x, 0 ≤ P.pair x x

theorem mix_congr (is : List I) (M : Matrix I J) {x y : Vec I}
    (h : ∀ i, x i = y i) (j : J) : mix is M x j = mix is M y j :=
  total_congr is (fun i => congrArg (· * M i j) (h i))

theorem mix_add (is : List I) (M : Matrix I J) (x y : Vec I) (j : J) :
    mix is M (plus x y) j = plus (mix is M x) (mix is M y) j := by
  unfold mix plus
  rw [← total_add]
  exact total_congr is (fun i => iadd_mul _ _ _)

theorem mix_scale (is : List I) (M : Matrix I J) (a : Int) (x : Vec I) (j : J) :
    mix is M (scale a x) j = scale a (mix is M x) j := by
  unfold mix scale
  rw [← total_scale]
  exact total_congr is (fun i => imul_assoc _ _ _)

theorem mix_sum (is : List I) (A B : Matrix I J) (x : Vec I) (j : J) :
    mix is (fun i => plus (A i) (B i)) x j = plus (mix is A x) (mix is B x) j := by
  unfold mix plus
  rw [← total_add]
  exact total_congr is (fun i => imul_add _ _ _)

theorem mix_zero (is : List I) (M : Matrix I J) (j : J) :
    mix is M (fun _ => 0) j = 0 :=
  (total_congr is (fun i => izero_mul (M i j))).trans (total_zero is)

variable (P : Form I)

theorem pair_ext_right {x y : Vec I} (h : ∀ i, x i = y i) (z : Vec I) :
    P.pair z x = P.pair z y := by
  rw [P.sym, P.extL h, P.sym y]

theorem pair_add_right (x y z : Vec I) :
    P.pair x (plus y z) = P.pair x y + P.pair x z := by
  rw [P.sym, P.addL, P.sym y, P.sym z]

theorem pair_scale_right (a : Int) (x y : Vec I) :
    P.pair x (scale a y) = a * P.pair x y := by
  rw [P.sym, P.mulL, P.sym y]

theorem pair_zero (x : Vec I) : P.pair (fun _ => 0) x = 0 := by
  have e : ∀ i, (0 : Int) = scale 0 x i := fun _ => (izero_mul _).symm
  rw [P.extL e, P.mulL, izero_mul]

theorem pair_sub_left (x y z : Vec I) :
    P.pair (minus x y) z = P.pair x z - P.pair y z := by
  have e : ∀ i, minus x y i = plus x (scale (-1) y) i := by
    intro i
    unfold minus plus scale
    rw [ineg_mul, ione_mul, Int.sub_eq_add_neg]
  rw [P.extL e, P.addL, P.mulL, ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem pair_sub_right (x y z : Vec I) :
    P.pair x (minus y z) = P.pair x y - P.pair x z := by
  rw [P.sym, pair_sub_left, P.sym y, P.sym z]

theorem form_expand (x y : Vec I) :
    P.pair (plus x y) (plus x y) = P.pair x x + 2*P.pair x y + P.pair y y := by
  rw [P.addL, pair_add_right, pair_add_right, P.sym y x, itwo_mul, iadd_assoc,
    iadd_assoc, iadd_assoc]

theorem form_parallelogram (x y : Vec I) :
    P.pair (plus x y) (plus x y) + P.pair (minus x y) (minus x y) =
      2 * (P.pair x x + P.pair y y) := by
  rw [form_expand, pair_sub_left, pair_sub_right, pair_sub_right, P.sym y x]
  exact poly_eq_of_norm (values [P.pair x x,P.pair x y,P.pair y y])
    ((var 0+2*var 1+var 2)+(var 0-var 1-(var 1-var 2)))
    (2*(var 0+var 2)) rfl

theorem form_restriction (x y : Vec I) (a b : Int) :
    P.pair (plus (scale a x) (scale b y)) (plus (scale a x) (scale b y)) =
      q2 (P.pair x x) (P.pair x y) (P.pair y y) a b := by
  rw [form_expand, P.mulL, P.mulL, P.mulL, pair_scale_right, pair_scale_right, pair_scale_right]
  exact poly_eq_of_norm (values [P.pair x x,P.pair x y,P.pair y y,a,b])
    (var 3*(var 3*var 0)+2*(var 3*(var 4*var 1))+var 4*(var 4*var 2))
    (var 0*var 3*var 3+2*var 1*var 3*var 4+var 2*var 4*var 4) rfl

theorem psd_restriction (h : PSD P) (x y : Vec I) :
    psd2 (P.pair x x) (P.pair x y) (P.pair y y) := by
  intro a b
  rw [← form_restriction]
  exact h _

theorem covariance_cs (h : PSD P) (x y : Vec I) :
    P.pair x y * P.pair x y ≤ P.pair x x * P.pair y y :=
  psd2_correlation (psd_restriction P h x y)

theorem zero_variance_orthogonal (h : PSD P) {x : Vec I}
    (hx : P.pair x x = 0) (y : Vec I) : P.pair x y = 0 := by
  have t := covariance_cs P h x y
  rw [hx, izero_mul] at t
  exact square_vanishes t

theorem mixture_pair (js : List J) (M : Matrix J I) (x : Vec J) (y : Vec I) :
    P.pair (mix js M x) y = total js (fun j => x j * P.pair (M j) y) := by
  induction js with
  | nil => exact pair_zero P y
  | cons j js ih =>
    change P.pair (plus (scale (x j) (M j)) (mix js M x)) y =
      x j * P.pair (M j) y + total js (fun t => x t * P.pair (M t) y)
    rw [P.addL, P.mulL, ih]

theorem pair_mixture (js : List J) (M : Matrix J I) (x : Vec J) (y : Vec I) :
    P.pair y (mix js M x) = total js (fun j => x j * P.pair y (M j)) := by
  rw [P.sym, mixture_pair]
  exact total_congr js (fun j => congrArg (x j * ·) (P.sym (M j) y))

def congruence (js : List J) (M : Matrix J I) : Form J where
  pair x y := P.pair (mix js M x) (mix js M y)
  sym _ _ := P.sym _ _
  extL h _ := P.extL (mix_congr js M h) _
  addL x y z := (P.extL (mix_add js M x y) (mix js M z)).trans (P.addL _ _ _)
  mulL a x y := (P.extL (mix_scale js M a x) (mix js M y)).trans (P.mulL _ _ _)

def gram (M : Matrix J I) : Matrix J J := fun i j => P.pair (M i) (M j)

def contract (js : List J) (A : Matrix J J) (x y : Vec J) :=
  total js (fun i => x i * total js (fun j => y j * A i j))

theorem gram_symmetric (M : Matrix J I) (i j : J) :
    gram P M i j = gram P M j i := P.sym _ _

theorem congruence_entries (js : List J) (M : Matrix J I) (x y : Vec J) :
    (congruence P js M).pair x y = contract js (gram P M) x y := by
  change P.pair (mix js M x) (mix js M y) = _
  rw [mixture_pair]
  exact total_congr js (fun j => congrArg (x j * ·) (pair_mixture P js M y (M j)))

theorem congruence_psd (h : PSD P) (js : List J) (M : Matrix J I) :
    PSD (congruence P js M) := fun x => h (mix js M x)

theorem gram_psd (h : PSD P) (js : List J) (M : Matrix J I) (x : Vec J) :
    0 ≤ contract js (gram P M) x x := by
  rw [← congruence_entries]
  exact congruence_psd P h js M x

theorem gram_diagonal (h : PSD P) (M : Matrix J I) (j : J) : 0 ≤ gram P M j j :=
  h (M j)

theorem gram_minor (h : PSD P) (M : Matrix J I) (j k : J) :
    0 ≤ det2 (gram P M j j) (gram P M j k) (gram P M k k) :=
  psd2_det (psd_restriction P h (M j) (M k))

theorem gram_trace (h : PSD P) (js : List J) (M : Matrix J I) :
    0 ≤ total js (fun j => gram P M j j) :=
  (total_zero js) ▸ total_mono js (f := fun _ => 0) (fun j => gram_diagonal P h M j)

def sumForm (Q : Form I) : Form I where
  pair x y := P.pair x y + Q.pair x y
  sym x y := by rw [P.sym x, Q.sym x]
  extL h z := by rw [P.extL h z, Q.extL h z]
  addL x y z := by rw [P.addL, Q.addL, iadd_four_swap]
  mulL a x y := by rw [P.mulL, Q.mulL, imul_add]

theorem sum_psd {Q : Form I} (hp : PSD P) (hq : PSD Q) : PSD (sumForm P Q) :=
  fun x => ile_add_nonneg (hp x) (hq x)

theorem sum_gram (Q : Form I) (M : Matrix J I) (j k : J) :
    gram (sumForm P Q) M j k = gram P M j k + gram Q M j k := rfl

theorem rank_one_gram (x : Vec I) (v : Vec J) (i j : J) :
    gram P (fun t => scale (v t) x) i j = v i*v j*P.pair x x := by
  unfold gram
  rw [P.mulL, pair_scale_right, imul_assoc]

/-! ## From matrix coefficients to forms -/

theorem total_exchange (is : List I) (js : List J) (f : I → J → Int) :
    total is (fun i => total js (f i)) = total js (fun j => total is (fun i => f i j)) := by
  induction is with
  | nil => exact (total_zero js).symm
  | cons i is ih =>
    change total js (f i) + total is (fun k => total js (f k)) =
      total js (fun j => f i j + total is (fun k => f k j))
    rw [ih, total_add]

theorem contract_double (is : List I) (A : Matrix I I) (x y : Vec I) :
    contract is A x y = total is (fun i => total is (fun j => x i*(y j*A i j))) :=
  total_congr is (fun i => (total_scale is (x i) (fun j => y j*A i j)).symm)

theorem contract_sym (is : List I) (A : Matrix I I) (h : ∀ i j, A i j = A j i) (x y : Vec I) :
    contract is A x y = contract is A y x := by
  rw [contract_double, contract_double, total_exchange]
  apply total_congr
  intro i
  apply total_congr
  intro j
  rw [h j i, ← imul_assoc, imul_comm (x j), imul_assoc]

theorem contract_add (is : List I) (A : Matrix I I) (x y z : Vec I) :
    contract is A (plus x y) z = contract is A x z + contract is A y z := by
  unfold contract plus
  rw [← total_add]
  exact total_congr is (fun i => iadd_mul _ _ _)

theorem contract_scale (is : List I) (A : Matrix I I) (k : Int) (x y : Vec I) :
    contract is A (scale k x) y = k * contract is A x y := by
  unfold contract scale
  rw [← total_scale]
  exact total_congr is (fun i => imul_assoc _ _ _)

def matrixForm (is : List I) (A : Matrix I I) (h : ∀ i j, A i j = A j i) : Form I where
  pair := contract is A
  sym := contract_sym is A h
  extL e z := total_congr is (fun i => congrArg (· * total is (fun j => z j*A i j)) (e i))
  addL := contract_add is A
  mulL := contract_scale is A

theorem matrix_congruence (is : List I) (js : List J) (A : Matrix I I)
    (hs : ∀ i j, A i j = A j i) (h : ∀ x, 0 ≤ contract is A x x) (M : Matrix J I) (y : Vec J) :
    0 ≤ contract js (fun i j => contract is A (M i) (M j)) y y :=
  gram_psd (matrixForm is A hs) h js M y

/-! ## Joseph covariance

Here x,y are test directions, k = Kᵀx and l = Kᵀy. H has one row
per observation. The actual gain is K/t. The two error terms below
come from (tI − KH)P(tI − KH)ᵀ and KRKᵀ.
-/

variable (R : Form J) (js : List J) (H : Matrix J I) (t : Int)

def innovation := sumForm (congruence P js H) R
def residual (x : Vec I) (k : Vec J) := minus (scale t x) (mix js H k)

def post (x y : Vec I) (k l : Vec J) :=
  P.pair (residual js H t x k) (residual js H t y l) + R.pair k l

def Normal (x : Vec I) (k : Vec J) :=
  ∀ z, (innovation P R js H).pair k z = t * P.pair x (mix js H z)

theorem innovation_psd (hp : PSD P) (hr : PSD R) : PSD (innovation P R js H) :=
  sum_psd _ (congruence_psd P hp js H) hr

theorem innovation_floor (hp : PSD P) (z : Vec J) :
    R.pair z z ≤ (innovation P R js H).pair z z := by
  have b := iadd_le_iadd_af (hp (mix js H z)) (ile_refl_af (R.pair z z))
  rw [izero_add] at b
  exact b

theorem post_sym (x y : Vec I) (k l : Vec J) :
    post P R js H t x y k l = post P R js H t y x l k := by
  unfold post
  rw [P.sym, R.sym]

theorem post_nonneg (hp : PSD P) (hr : PSD R) (x : Vec I) (k : Vec J) :
    0 ≤ post P R js H t x x k k :=
  ile_add_nonneg (hp (residual js H t x k)) (hr k)

theorem post_noise_floor (hp : PSD P) (x : Vec I) (k : Vec J) :
    R.pair k k ≤ post P R js H t x x k k := by
  have b := iadd_le_iadd_af (hp (residual js H t x k)) (ile_refl_af (R.pair k k))
  rw [izero_add] at b
  exact b

theorem post_expand (x y : Vec I) (k l : Vec J) :
    post P R js H t x y k l =
      t*t*P.pair x y - t*P.pair x (mix js H l) - t*P.pair y (mix js H k) +
        (innovation P R js H).pair k l := by
  unfold post residual
  rw [pair_sub_left, pair_sub_right, pair_sub_right, P.mulL, P.mulL,
      pair_scale_right, pair_scale_right, P.sym (mix js H k) y]
  exact poly_eq_of_norm (values [t,P.pair x y,P.pair x (mix js H l),
    P.pair y (mix js H k),P.pair (mix js H k) (mix js H l),R.pair k l])
    ((var 0*(var 0*var 1)-var 0*var 2-(var 0*var 3-var 4))+var 5)
    (var 0*var 0*var 1-var 0*var 2-var 0*var 3+(var 4+var 5)) rfl

theorem orthogonality_iff (x : Vec I) (k : Vec J) :
    Normal P R js H t x k ↔
      ∀ z, P.pair (residual js H t x k) (mix js H z) = R.pair k z := by
  constructor
  · intro h z
    unfold residual
    rw [pair_sub_left, P.mulL, ← h z]
    change P.pair _ _ + R.pair k z - P.pair _ _ = _
    rw [Int.sub_eq_add_neg, iadd_comm _ (R.pair k z), iadd_assoc, iadd_neg_right, iadd_zero]
  · intro h z
    change P.pair (mix js H k) (mix js H z) + R.pair k z = _
    rw [← h z]
    unfold residual
    rw [pair_sub_left, P.mulL, Int.sub_eq_add_neg, iadd_comm, iadd_assoc, iadd_neg_left, iadd_zero]

theorem post_optimal_value {x : Vec I} {k : Vec J} (h : Normal P R js H t x k)
    (y : Vec I) (l : Vec J) :
    post P R js H t x y k l = t*t*P.pair x y - t*P.pair y (mix js H k) := by
  rw [post_expand, h l]
  exact poly_eq_of_norm (values [t,P.pair x y,P.pair x (mix js H l),P.pair y (mix js H k)])
    (var 0*var 0*var 1-var 0*var 2-var 0*var 3+var 0*var 2)
    (var 0*var 0*var 1-var 0*var 3) rfl

theorem post_reduction {x : Vec I} {k : Vec J} (h : Normal P R js H t x k) :
    t*t*P.pair x x - post P R js H t x x k k = (innovation P R js H).pair k k := by
  rw [post_optimal_value P R js H t h, h k]
  exact poly_eq_of_norm (values [t,P.pair x x,P.pair x (mix js H k)])
    (var 0*var 0*var 1-(var 0*var 0*var 1-var 0*var 2))
    (var 0*var 2) rfl

theorem post_contracts (hp : PSD P) (hr : PSD R) {x : Vec I} {k : Vec J}
    (h : Normal P R js H t x k) : post P R js H t x x k k ≤ t*t*P.pair x x := by
  apply ile_of_sub_nonneg
  rw [post_reduction P R js H t h]
  exact innovation_psd P R js H hp hr k

theorem post_increment (x y : Vec I) (k l u : Vec J) :
    post P R js H t x y (plus k u) l - post P R js H t x y k l =
      (innovation P R js H).pair u l - t*P.pair y (mix js H u) := by
  rw [post_expand, post_expand, (innovation P R js H).addL,
    pair_ext_right P (mix_add js H k u), pair_add_right]
  exact poly_eq_of_norm (values [t,P.pair x y,P.pair x (mix js H l),
    P.pair y (mix js H k),P.pair y (mix js H u),
    (innovation P R js H).pair k l,(innovation P R js H).pair u l])
    ((var 0*var 0*var 1-var 0*var 2-var 0*(var 3+var 4)+(var 5+var 6))-(var 0*var 0*var 1-var 0*var 2-var 0*var 3+var 5))
    (var 6-var 0*var 4) rfl

theorem post_surplus {x y : Vec I} {k l : Vec J}
    (hx : Normal P R js H t x k) (hy : Normal P R js H t y l) (u v : Vec J) :
    post P R js H t x y (plus k u) (plus l v) - post P R js H t x y k l =
      (innovation P R js H).pair u v := by
  have e := post_increment P R js H t x y k (plus l v) u
  rw [post_optimal_value P R js H t hx, pair_add_right,
      (innovation P R js H).sym u l, hy u] at e
  rw [post_optimal_value P R js H t hx, e, Int.sub_eq_add_neg, iadd_comm, ← iadd_assoc,
      iadd_neg_left, izero_add]

theorem post_monotone (hp : PSD P) (hr : PSD R) {x : Vec I} {k : Vec J}
    (hx : Normal P R js H t x k) (u : Vec J) :
    post P R js H t x x k k ≤ post P R js H t x x (plus k u) (plus k u) := by
  apply ile_of_sub_nonneg
  rw [post_surplus P R js H t hx hx]
  exact innovation_psd P R js H hp hr u

/-! ## Matrix optimality and trace

E selects the output directions. With E the identity this is the full
covariance, and other choices give simultaneous linear estimates.
-/

variable (ls : List L) (E : Matrix L I) (K D : Matrix L J)

def updateRows : Matrix L I := fun i => residual js H t (E i) (K i)
def shiftGain : Matrix L J := fun i => plus (K i) (D i)

def joseph := sumForm (congruence P ls (updateRows js H t E K)) (congruence R ls K)

def posterior : Matrix L L := fun i j => post P R js H t (E i) (E j) (K i) (K j)
def Optimal := ∀ i, Normal P R js H t (E i) (K i)
def trace (A : Matrix L L) := total ls (fun i => A i i)

theorem joseph_psd (hp : PSD P) (hr : PSD R) : PSD (joseph P R js H t ls E K) :=
  sum_psd _ (congruence_psd P hp ls _) (congruence_psd R hr ls K)

theorem joseph_entries (x y : Vec L) :
    (joseph P R js H t ls E K).pair x y = contract ls (posterior P R js H t E K) x y := by
  change (congruence P ls (updateRows js H t E K)).pair x y +
    (congruence R ls K).pair x y = _
  rw [congruence_entries, congruence_entries]
  unfold contract
  rw [← total_add]
  apply total_congr
  intro i
  rw [← imul_add, ← total_add]
  apply congrArg (x i * ·)
  apply total_congr
  intro j
  exact (imul_add _ _ _).symm

theorem posterior_psd (hp : PSD P) (hr : PSD R) (x : Vec L) :
    0 ≤ contract ls (posterior P R js H t E K) x x := by
  rw [← joseph_entries]
  exact joseph_psd P R js H t ls E K hp hr x

theorem posterior_trace_nonneg (hp : PSD P) (hr : PSD R) :
    0 ≤ trace ls (posterior P R js H t E K) :=
  (total_zero ls) ▸ total_mono ls (f := fun _ => 0)
    (fun i => post_nonneg P R js H t hp hr (E i) (K i))

theorem posterior_trace_split :
    trace ls (posterior P R js H t E K) =
      trace ls (gram P (updateRows js H t E K)) + trace ls (gram R K) :=
  total_add ls (fun i => gram P (updateRows js H t E K) i i) (fun i => gram R K i i)

theorem gain_surplus (h : Optimal P R js H t E K) (i j : L) :
    posterior P R js H t E (shiftGain K D) i j - posterior P R js H t E K i j =
      gram (innovation P R js H) D i j :=
  post_surplus P R js H t (h i) (h j) (D i) (D j)

theorem gain_decomposition (h : Optimal P R js H t E K) (i j : L) :
    posterior P R js H t E (shiftGain K D) i j =
      posterior P R js H t E K i j + gram (innovation P R js H) D i j := by
  rw [← gain_surplus P R js H t E K D h, Int.sub_eq_add_neg,
    iadd_comm _ (-_), ← iadd_assoc, iadd_neg_right, izero_add]

theorem gain_bilinear_surplus (h : Optimal P R js H t E K) (x y : Vec L) :
    (joseph P R js H t ls E (shiftGain K D)).pair x y -
      (joseph P R js H t ls E K).pair x y =
      (innovation P R js H).pair (mix ls D x) (mix ls D y) := by
  rw [joseph_entries, joseph_entries]
  change _ = (congruence (innovation P R js H) ls D).pair x y
  rw [congruence_entries]
  have e : contract ls (posterior P R js H t E (shiftGain K D)) x y =
      contract ls (posterior P R js H t E K) x y + contract ls (gram (innovation P R js H) D) x y := by
    unfold contract
    rw [← total_add]
    apply total_congr
    intro i
    rw [← imul_add, ← total_add]
    apply congrArg (x i * ·)
    apply total_congr
    intro j
    rw [gain_decomposition P R js H t E K D h, imul_add]
  rw [e, Int.sub_eq_add_neg, iadd_comm, ← iadd_assoc, iadd_neg_left, izero_add]

theorem gain_quadratic_mono (hp : PSD P) (hr : PSD R)
    (h : Optimal P R js H t E K) (x : Vec L) :
    (joseph P R js H t ls E K).pair x x ≤ (joseph P R js H t ls E (shiftGain K D)).pair x x := by
  apply ile_of_sub_nonneg
  rw [gain_bilinear_surplus P R js H t ls E K D h]
  exact innovation_psd P R js H hp hr _

theorem gain_noise_bound (hp : PSD P) (h : Optimal P R js H t E K) (x : Vec L) :
    R.pair (mix ls D x) (mix ls D x) ≤
      (joseph P R js H t ls E (shiftGain K D)).pair x x - (joseph P R js H t ls E K).pair x x := by
  rw [gain_bilinear_surplus P R js H t ls E K D h]
  exact innovation_floor P R js H hp _

theorem gain_trace_surplus (h : Optimal P R js H t E K) :
    trace ls (posterior P R js H t E (shiftGain K D)) - trace ls (posterior P R js H t E K) =
      trace ls (gram (innovation P R js H) D) := by
  have e := total_congr ls (fun i => gain_decomposition P R js H t E K D h i i)
  unfold trace
  rw [e, total_add, Int.sub_eq_add_neg, iadd_comm, ← iadd_assoc, iadd_neg_left, izero_add]

theorem gain_trace_mono (hp : PSD P) (hr : PSD R) (h : Optimal P R js H t E K) :
    trace ls (posterior P R js H t E K) ≤ trace ls (posterior P R js H t E (shiftGain K D)) := by
  apply ile_of_sub_nonneg
  rw [gain_trace_surplus P R js H t ls E K D h]
  exact gram_trace _ (innovation_psd P R js H hp hr) ls D

theorem optimal_trace_bound (hp : PSD P) (hr : PSD R) (h : Optimal P R js H t E K) :
    trace ls (posterior P R js H t E K) ≤ t*t * trace ls (gram P E) := by
  unfold trace
  rw [← total_scale]
  exact total_mono ls (fun i => post_contracts P R js H t hp hr (h i))

theorem optimal_gain_kernel (hk : Optimal P R js H t E K)
    (hd : Optimal P R js H t E D) (i : L) (z : Vec J) :
    (innovation P R js H).pair (minus (K i) (D i)) z = 0 := by
  rw [pair_sub_left, hk i z, hd i z, isub_self]

theorem optimal_covariance_unique (hk : Optimal P R js H t E K)
    (hd : Optimal P R js H t E D) (i j : L) :
    posterior P R js H t E K i j = posterior P R js H t E D i j := by
  unfold posterior
  rw [post_optimal_value P R js H t (hk i), post_sym,
    post_optimal_value P R js H t (hd j), P.sym (E j) (E i), ← hd j (K i), ← hk i (D j),
    (innovation P R js H).sym]

def basis [DecidableEq I] : Matrix I I := fun i j => if i = j then 1 else 0

theorem kalman_joseph [DecidableEq I] (is : List I) (G : Matrix I J)
    (hp : PSD P) (hr : PSD R) (x : Vec I) :
    0 ≤ contract is (fun i j =>
      P.pair (minus (scale t (basis i)) (mix js H (G i)))
        (minus (scale t (basis j)) (mix js H (G j))) + R.pair (G i) (G j)) x x :=
  posterior_psd P R js H t is basis G hp hr x

end ExactCert4.Kalman
