-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Mixed precision, ternary arithmetic and quantized scales

Integer, polynomial and finite sum proofs adapted from
QuantizationAttentionRingCore in exact-cert-foundations-8-lean.
-/

namespace ExactCert9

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

end ExactCert9

namespace ExactCert9.Precision

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-! ## Normal rounding cells

Distances r,d to the lower and upper candidates have sum one ULP in
the chosen units. The lower significand is h+f, hidden bit plus field.
Doubling a distance comparison therefore needs no division.
-/

theorem strict_weak {x y : Int} (h : x < y) : x ≤ y :=
  ile_of_sub_nonneg (pos_nonneg (gap_pos h))

theorem le_of_no_lt {x y : Int} (h : ¬ x < y) : y ≤ x := by
  rcases ile_total y x with g|g
  · exact g
  · rcases (izdiff_le_iff_nonneg _ _).mp g with ⟨n, e⟩
    cases n with
    | zero =>
      rw [e, show Int.ofNat 0 = 0 from rfl, iadd_zero]
      exact ile_refl_af _
    | succ n => exact False.elim (h ((ilt_iff_exists_succ _ _).mpr ⟨n, e⟩))

def rne (m r d : Int) :=
  if r < d then m else if d < r then m+1 else if m%2 = 0 then m else m+1

def nearestErr (r d : Int) := if r < d then r else d

theorem round_down {r d : Int} (h : r < d) (m : Int) : rne m r d = m := ite_eq_left h

theorem round_up {r d : Int} (h : d < r) (m : Int) : rne m r d = m+1 := by
  unfold rne
  rw [ite_eq_right (fun e => exclude_le e (strict_weak h)), ite_eq_left h]

theorem round_half (m r : Int) : rne m r r = if m%2 = 0 then m else m+1 := by
  have h : ¬ r < r := fun e => exclude_le e (ile_refl_af r)
  unfold rne
  rw [ite_eq_right h, ite_eq_right h]

theorem tie_even {m : Int} (h : m%2 = 0) (r : Int) : rne m r r = m := by
  rw [round_half, ite_eq_left h]

theorem tie_odd {m : Int} (h : m%2 ≠ 0) (r : Int) : rne m r r = m+1 := by
  rw [round_half, ite_eq_right h]

theorem round_choice (m r d : Int) :
    (rne m r d = m ∧ r ≤ d) ∨ (rne m r d = m+1 ∧ d ≤ r) := by
  by_cases h : r < d
  · exact Or.inl ⟨round_down h _, strict_weak h⟩
  by_cases g : d < r
  · exact Or.inr ⟨round_up g _, strict_weak g⟩
  have e := ile_antisymm (le_of_no_lt g) (le_of_no_lt h)
  rw [e]
  by_cases k : m%2 = 0
  · exact Or.inl ⟨tie_even k _, ile_refl_af _⟩
  · exact Or.inr ⟨tie_odd k _, ile_refl_af _⟩

theorem round_exact {d : Int} (h : 0 < d) (m : Int) : rne m 0 d = m := round_down h _

theorem round_carry {r : Int} (h : 0 < r) (m : Int) : rne m r 0 = m+1 := round_up h _

theorem round_scale {s : Int} (h : 0 < s) (m r d : Int) : rne m (s*r) (s*d) = rne m r d := by
  by_cases e : r < d
  · rw [round_down (scale_lt h e), round_down e]
  by_cases g : d < r
  · rw [round_up (scale_lt h g), round_up g]
  rw [ile_antisymm (le_of_no_lt e) (le_of_no_lt g), round_half, round_half]

theorem err_left {r d : Int} (h : r ≤ d) : nearestErr r d = r := by
  unfold nearestErr
  by_cases e : r < d
  · exact ite_eq_left e
  · rw [ite_eq_right e]
    exact ile_antisymm (le_of_no_lt e) h

theorem err_right {r d : Int} (h : d ≤ r) : nearestErr r d = d :=
  ite_eq_right (fun e => exclude_le e h)

theorem err_nonneg {r d : Int} (hr : 0 ≤ r) (hd : 0 ≤ d) : 0 ≤ nearestErr r d := by
  rcases ile_total r d with h|h
  · rw [err_left h]
    exact hr
  · rw [err_right h]
    exact hd

theorem beats_truncation (r d : Int) : nearestErr r d ≤ r := by
  rcases ile_total r d with h|h
  · rw [err_left h]
    exact ile_refl_af _
  · rw [err_right h]
    exact h

theorem beats_ceiling (r d : Int) : nearestErr r d ≤ d := by
  rcases ile_total r d with h|h
  · rw [err_left h]
    exact h
  · rw [err_right h]
    exact ile_refl_af _

theorem improves_strictly {r d : Int} (h : d < r) : nearestErr r d < r := by
  rw [err_right (strict_weak h)]
  exact h

theorem half_ulp (r d : Int) : 2*nearestErr r d ≤ r+d := by
  rw [itwo_mul]
  exact iadd_le_iadd_af (beats_truncation _ _) (beats_ceiling _ _)

theorem distance_symmetry (r d : Int) : nearestErr r d = nearestErr d r := by
  rcases ile_total r d with h|h
  · rw [err_left h, err_right h]
  · rw [err_right h, err_left h]

def input (h f r d : Int) := (h + f)*(r + d) + r

def grid (m r d : Int) := m*(r + d)

theorem truncation_residual (h f r d : Int) :
    input h f r d - grid (h + f) r d = r :=
  poly_eq_of_norm (values [h, f, r, d])
    ((var 0 + var 1)*(var 2 + var 3) + var 2 - ((var 0 + var 1)*(var 2 + var 3)))
    (var 2) rfl

theorem ceiling_residual (h f r d : Int) :
    grid (h + f + 1) r d - input h f r d = d :=
  poly_eq_of_norm (values [h, f, r, d])
    ((var 0 + var 1 + 1)*(var 2 + var 3) - ((var 0 + var 1)*(var 2 + var 3) + var 2))
    (var 3) rfl

theorem cell_spacing (m r d : Int) :
    grid (m + 1) r d - grid m r d = r + d :=
  poly_eq_of_norm (values [m, r, d])
    ((var 0 + 1)*(var 1 + var 2) - (var 0*(var 1 + var 2)))
    (var 1 + var 2) rfl

theorem cell_scale (h f s r d : Int) :
    input h f (s*r) (s*d) = s*input h f r d :=
  poly_eq_of_norm (values [h, f, s, r, d])
    ((var 0 + var 1)*(var 2*var 3 + (var 2*var 4)) + (var 2*var 3))
    (var 2*((var 0 + var 1)*(var 3 + var 4) + var 3)) rfl

theorem lower_slack (h f r d : Int) :
    input h f r d - ((2*h + 1)*r) = h*(d - r) + (f*(r + d)) :=
  poly_eq_of_norm (values [h, f, r, d])
    ((var 0 + var 1)*(var 2 + var 3) + var 2 - ((2*var 0 + 1)*var 2))
    (var 0*(var 3 - var 2) + (var 1*(var 2 + var 3))) rfl

theorem upper_slack (h f r d : Int) :
    input h f r d - ((2*h + 1)*d) = (h + 1)*(r - d) + (f*(r + d)) :=
  poly_eq_of_norm (values [h, f, r, d])
    ((var 0 + var 1)*(var 2 + var 3) + var 2 - ((2*var 0 + 1)*var 3))
    ((var 0 + 1)*(var 2 - var 3) + (var 1*(var 2 + var 3))) rfl

theorem midpoint_gain (h f r : Int) :
    input h f r r - ((2*h + 1)*r) = 2*f*r :=
  poly_eq_of_norm (values [h, f, r])
    ((var 0 + var 1)*(var 2 + var 2) + var 2 - ((2*var 0 + 1)*var 2))
    (2*var 1*var 2) rfl

theorem truncation_slack (h f r d : Int) :
    input h f r d - ((h + 1)*r) = h*d + (f*(r + d)) :=
  poly_eq_of_norm (values [h, f, r, d])
    ((var 0 + var 1)*(var 2 + var 3) + var 2 - ((var 0 + 1)*var 2))
    (var 0*var 3 + (var 1*(var 2 + var 3))) rfl

theorem cell_field_shift (h g r d f : Int) :
    input h g r d - input h f r d = (g - f)*(r + d) :=
  poly_eq_of_norm (values [h, g, r, d, f])
    ((var 0 + var 1)*(var 2 + var 3) + var 2 - ((var 0 + var 4)*(var 2 + var 3) + var 2))
    ((var 1 - var 4)*(var 2 + var 3)) rfl

theorem realized_error (h f r d : Int) :
    sq (grid (rne (h+f) r d) r d - input h f r d) = sq (nearestErr r d) := by
  rcases round_choice (h+f) r d with ⟨e,g⟩|⟨e,g⟩
  · rw [e, err_left g]
    exact poly_eq_of_norm (values [h, f, r, d])
      (((var 0 + var 1)*(var 2 + var 3) - ((var 0 + var 1)*(var 2 + var 3) + var 2))*((var 0 + var 1)*(var
        2 + var 3) - ((var 0 + var 1)*(var 2 + var 3) + var 2)))
      (var 2*var 2) rfl
  · rw [e, err_right g, ceiling_residual]

theorem relative_bound {h f r d : Int} (hh : 0 ≤ h) (hf : 0 ≤ f) (step : 0 ≤ r+d) :
    (2*h+1)*nearestErr r d ≤ input h f r d := by
  apply ile_of_sub_nonneg
  rcases ile_total r d with e|e
  · rw [err_left e, lower_slack]
    exact ile_add_nonneg (imul_nonneg_af hh (isub_nonneg_of_le e)) (imul_nonneg_af hf step)
  · rw [err_right e, upper_slack]
    exact ile_add_nonneg (imul_nonneg_af (ile_add_nonneg hh (by decide)) (isub_nonneg_of_le e))
      (imul_nonneg_af hf step)

theorem strict_interior {h f r d : Int} (hh : 0 ≤ h) (hf : 0 < f) (step : 0 < r+d) :
    (2*h+1)*nearestErr r d < input h f r d := by
  apply lt_of_gap
  rcases ile_total r d with e|e
  · rw [err_left e, lower_slack]
    exact ilt_add_nonneg_pos (imul_nonneg_af hh (isub_nonneg_of_le e)) (imul_pos_af hf step)
  · rw [err_right e, upper_slack]
    exact ilt_add_nonneg_pos
      (imul_nonneg_af (ile_add_nonneg hh (by decide)) (isub_nonneg_of_le e)) (imul_pos_af hf step)

theorem truncation_bound {h f r d : Int} (hh : 0 ≤ h) (hf : 0 ≤ f)
    (hr : 0 ≤ r) (hd : 0 ≤ d) : (h+1)*r ≤ input h f r d := by
  apply ile_of_sub_nonneg
  rw [truncation_slack]
  exact ile_add_nonneg (imul_nonneg_af hh hd) (imul_nonneg_af hf (ile_add_nonneg hr hd))

theorem extremal_cell (h r : Int) : input h 0 r r = (2*h+1)*nearestErr r r := by
  rw [err_left (ile_refl_af r)]
  exact poly_eq_of_norm (values [h, r])
    ((var 0 + 0)*(var 1 + var 1) + var 1)
    ((2*var 0 + 1)*var 1) rfl

theorem no_tighter_divisor {h k r : Int} (hr : 0 < r) (hk : 2*h+1 < k) :
    input h 0 r r < k*nearestErr r r := by
  rw [extremal_cell, err_left (ile_refl_af r), imul_comm _ r, imul_comm k]
  exact scale_lt hr hk

theorem e4m3_ceiling {f r d : Int} (hf : 0 ≤ f) (h : 0 < r+d) :
    17*nearestErr r d ≤ input 8 f r d := relative_bound (by decide) hf (pos_nonneg h)

theorem e5m2_ceiling {f r d : Int} (hf : 0 ≤ f) (h : 0 < r+d) :
    9*nearestErr r d ≤ input 4 f r d := relative_bound (by decide) hf (pos_nonneg h)

theorem e4m3_sharp :
    input 8 0 1 1 = 17 ∧ grid (rne 8 1 1) 1 1 = 16 ∧ nearestErr 1 1 = 1 := by decide

theorem e5m2_sharp :
    input 4 0 1 1 = 9 ∧ grid (rne 4 1 1) 1 1 = 8 ∧ nearestErr 1 1 = 1 := by decide

theorem subnormal_obstruction :
    input 0 0 1 1 = 1 ∧ grid (rne 0 1 1) 1 1 = 0 ∧ input 0 0 1 1 < 9*nearestErr 1 1 := by decide

/-! ## Packing exponent and fraction fields

A normal value with exponent field e has stride s. The next binade
doubles s. Padding or a sign bit lies outside the two packed fields.
-/

def pack (h e f : Int) := e*h + f

def normal (h s f : Int) := (h + f)*s

theorem field_difference (h e g f : Int) :
    pack h e g - pack h e f = g - f :=
  poly_eq_of_norm (values [h, e, g, f])
    (var 1*var 0 + var 2 - (var 1*var 0 + var 3))
    (var 2 - var 3) rfl

theorem exponent_difference (h b f a : Int) :
    pack h b f - pack h a f = (b - a)*h :=
  poly_eq_of_norm (values [h, b, f, a])
    (var 1*var 0 + var 2 - (var 3*var 0 + var 2))
    ((var 1 - var 3)*var 0) rfl

theorem carry_code (h e : Int) :
    pack h e h = pack h (e + 1) 0 :=
  poly_eq_of_norm (values [h, e])
    (var 1*var 0 + var 0)
    ((var 1 + 1)*var 0 + 0) rfl

theorem carry_value (h s : Int) :
    normal h s h = normal h (2*s) 0 :=
  poly_eq_of_norm (values [h, s])
    ((var 0 + var 0)*var 1)
    ((var 0 + 0)*(2*var 1)) rfl

theorem field_value_delta (h s g f : Int) :
    normal h s g - normal h s f = s*(g - f) :=
  poly_eq_of_norm (values [h, s, g, f])
    ((var 0 + var 2)*var 1 - ((var 0 + var 3)*var 1))
    (var 1*(var 2 - var 3)) rfl

theorem exponent_doubles (h s f : Int) :
    normal h (2*s) f = 2*normal h s f :=
  poly_eq_of_norm (values [h, s, f])
    ((var 0 + var 2)*(2*var 1))
    (2*((var 0 + var 2)*var 1)) rfl

theorem field_successor (h s f : Int) :
    normal h s (f + 1) = normal h s f + s :=
  poly_eq_of_norm (values [h, s, f])
    ((var 0 + (var 2 + 1))*var 1)
    ((var 0 + var 2)*var 1 + var 1) rfl

theorem field_predecessor (h s : Int) :
    normal h (2*s) 0 - normal h s (h - 1) = s :=
  poly_eq_of_norm (values [h, s])
    ((var 0 + 0)*(2*var 1) - ((var 0 + (var 0 - 1))*var 1))
    (var 1) rfl

theorem binade_gap (h s g f : Int) :
    normal h (2*s) g - normal h s f = s*(h - f + (2*g)) :=
  poly_eq_of_norm (values [h, s, g, f])
    ((var 0 + var 2)*(2*var 1) - ((var 0 + var 3)*var 1))
    (var 1*(var 0 - var 3 + (2*var 2))) rfl

theorem packed_gap (h e g f : Int) :
    pack h (e + 1) g - pack h e f = h - f + g :=
  poly_eq_of_norm (values [h, e, g, f])
    ((var 1 + 1)*var 0 + var 2 - (var 1*var 0 + var 3))
    (var 0 - var 3 + var 2) rfl

theorem mantissa_strict {s f g : Int} (hs : 0 < s) (h : f < g) (b : Int) :
    normal b s f < normal b s g := by
  apply lt_of_gap
  rw [field_value_delta]
  exact imul_pos_af hs (gap_pos h)

theorem mantissa_reflect {s f g b : Int} (hs : 0 < s) :
    normal b s f < normal b s g ↔ pack b 0 f < pack b 0 g := by
  constructor
  · intro h
    have e := gap_pos h
    rw [field_value_delta] at e
    apply lt_of_gap
    rw [field_difference]
    apply unscale_lt hs
    rw [imul_zero]
    exact e
  · intro h
    have e := gap_pos h
    rw [field_difference] at e
    exact mantissa_strict hs (lt_of_gap e) _

theorem exponent_strict {a b h : Int} (hh : 0 < h) (e : a < b) (f : Int) :
    pack h a f < pack h b f := by
  apply lt_of_gap
  rw [exponent_difference]
  exact imul_pos_af (gap_pos e) hh

theorem field_carry_order {h f g : Int} (hf : f < h) (hg : 0 ≤ g) (e : Int) :
    pack h e f < pack h (e+1) g := by
  apply lt_of_gap
  rw [packed_gap]
  exact ilt_add_pos_nonneg (gap_pos hf) hg

theorem next_binade {h s f g : Int} (hs : 0 < s) (hf : f < h) (hg : 0 ≤ g) :
    normal h s f < normal h (2*s) g := by
  apply lt_of_gap
  rw [binade_gap]
  exact imul_pos_af hs (ilt_add_pos_nonneg (gap_pos hf) (imul_nonneg_af (by decide) hg))

theorem wider_stride {h f s t : Int} (h0 : 0 < h) (hf : 0 ≤ f) (st : s < t) :
    normal h s f < normal h t f := scale_lt (ilt_add_pos_nonneg h0 hf) st

/-! ## Retained and discarded significand bits

Write the input as q·s+r, where s is 2 to the number of discarded
bits and q is the result of truncation. In a valid split, 0 ≤ r < s.
-/

def rounded (s q r : Int) := rne q r (s-r)
def bf16 (q r : Int) := rounded 65536 q r
def tf32 (q r : Int) := rounded 8192 q r

theorem round_or_increment (s q r : Int) : rounded s q r = q ∨ rounded s q r = q+1 := by
  rcases round_choice q r (s-r) with h|h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem guard_clear {s r : Int} (h : 2*r < s) (q : Int) : rounded s q r = q := by
  apply round_down
  apply lt_of_gap
  rw [show s-r-r = s-2*r from poly_eq_of_norm (values [s, r])
    (var 0 - var 1 - var 1)
    (var 0 - (2*var 1)) rfl]
  exact gap_pos h

theorem guard_sticky {s r : Int} (h : s < 2*r) (q : Int) : rounded s q r = q+1 := by
  apply round_up
  apply lt_of_gap
  rw [show r-(s-r) = 2*r-s from poly_eq_of_norm (values [r, s])
    (var 0 - (var 1 - var 0))
    (2*var 0 - var 1) rfl]
  exact gap_pos h

theorem guard_tie (q r : Int) :
    rounded (2*r) q r = if q%2 = 0 then q else q+1 := by
  unfold rounded
  rw [show 2*r-r = r from poly_eq_of_norm (values [r])
    (2*var 0 - var 0)
    (var 0) rfl, round_half]

theorem rounding_bit_shift {s : Int} (hs : 0 < s) (u q r : Int) :
    rounded (s*u) q (s*r) = rounded u q r := by
  unfold rounded
  rw [← imul_sub, round_scale hs]

theorem discarded_residual (s q r : Int) :
    sq (rounded s q r*s-(q*s+r)) = sq (nearestErr r (s-r)) := by
  have h := realized_error q 0 r (s-r)
  unfold grid input at h
  rw [iadd_zero, show r+(s-r) = s from poly_eq_of_norm (values [r, s])
    (var 0 + (var 1 - var 0))
    (var 1) rfl] at h
  exact h

theorem truncated_residual (s q r : Int) : q*s+r-q*s = r :=
  poly_eq_of_norm (values [q, s, r])
    (var 0*var 1 + var 2 - (var 0*var 1))
    (var 2) rfl

theorem exact_grid_point {s : Int} (h : 0 < s) (q : Int) : rounded s q 0 = q := by
  apply guard_clear
  rw [imul_zero]
  exact h

theorem bf16_tf32_alignment (q r : Int) : bf16 q (8*r) = tf32 q r :=
  rounding_bit_shift (s := 8) (by decide) 8192 q r

theorem bf16_truncate {r : Int} (h : r < 32768) (q : Int) : bf16 q r = q :=
  guard_clear (scale_lt (a := 2) (by decide) h) q

theorem bf16_increment {r : Int} (h : 32768 < r) (q : Int) : bf16 q r = q+1 :=
  guard_sticky (scale_lt (a := 2) (by decide) h) q

theorem bf16_half (q : Int) : bf16 q 32768 = if q%2 = 0 then q else q+1 :=
  guard_tie q 32768

theorem tf32_truncate {r : Int} (h : r < 4096) (q : Int) : tf32 q r = q :=
  guard_clear (scale_lt (a := 2) (by decide) h) q

theorem tf32_increment {r : Int} (h : 4096 < r) (q : Int) : tf32 q r = q+1 :=
  guard_sticky (scale_lt (a := 2) (by decide) h) q

theorem tf32_half (q : Int) : tf32 q 4096 = if q%2 = 0 then q else q+1 :=
  guard_tie q 4096

theorem bf16_exponent_carry : bf16 255 32768 = 256 ∧ bf16 255 32767 = 255 := by decide

theorem tf32_exponent_carry : tf32 2047 4096 = 2048 ∧ tf32 2047 4095 = 2047 := by decide

theorem bf16_last_even : bf16 254 32768 = 254 ∧ bf16 254 32769 = 255 := by decide

theorem tf32_last_even : tf32 2046 4096 = 2046 ∧ tf32 2046 4097 = 2047 := by decide

/-! ## Double rounding near 19/16

In the binade [1,2), encode E4M3 by adding 0x30 to the rounded
significand. The unit used for the first input is 2⁻¹². For a second
path the source is already binary16 and the intermediate is BF16.
-/

def project (step x : Nat) := rounded (.ofNat step) (.ofNat (x/step)) (.ofNat (x%step))
def e43code (step x : Nat) := 0x30 + project step x
def throughHalf (x : Nat) := e43code 128 (project 4 x).toNat
def throughBF (x : Nat) := e43code 16 (project 8 x).toNat

theorem direct_split : 4863 = 9*512+255 ∧ 255 < (512 : Nat)-255 := by decide

theorem half_split : 4863 = 1215*4+3 ∧ project 4 4863 = 1216 := by decide

theorem second_round_tie : 1216 = 9*128+64 ∧ project 128 1216 = 10 := by decide

theorem double_round_binary16 : e43code 512 4863 = 0x39 ∧ throughHalf 4863 = 0x3a := by decide

theorem direct_error_strict :
    sq ((e43code 512 4863-48)*512-4863) < sq ((throughHalf 4863-48)*512-4863) := by decide

theorem excess_squared_error :
    sq ((throughHalf 4863-48)*512-4863) - sq ((e43code 512 4863-48)*512-4863) = 1024 := by decide

theorem binary16_source : e43code 128 1215 = 0x39 ∧ throughBF 1215 = 0x3a := by decide

theorem bf_route_penalty :
    nearestErr 63 65 = 63 ∧ (throughBF 1215-48)*128-1215 = 65 := by decide

theorem opposite_tie_direction :
    e43code 512 4353 = 0x39 ∧ throughHalf 4353 = 0x38 := by decide

theorem exact_intermediate :
    project 4 4860 = 1215 ∧ throughHalf 4860 = e43code 512 4860 := by decide

theorem double_round_window :
    throughHalf 4861 = 0x39 ∧ throughHalf 4862 = 0x3a ∧ e43code 512 4862 = 0x39 ∧
    throughHalf 4864 = e43code 512 4864 := by decide

theorem squared_regret (m s r : Int) :
    sq ((m + 1)*s - (m*s + r)) - sq (m*s - (m*s + r)) = s*(s - (2*r)) :=
  poly_eq_of_norm (values [m, s, r])
    (((var 0 + 1)*var 1 - (var 0*var 1 + var 2))*((var 0 + 1)*var 1 - (var 0*var 1 + var 2)) - ((var
      0*var 1 - (var 0*var 1 + var 2))*(var 0*var 1 - (var 0*var 1 + var 2))))
    (var 1*(var 1 - (2*var 2))) rfl

theorem rounded_midpoint (m r : Int) :
    sq ((m + 1)*(2*r) - (m*(2*r) + r)) = sq (m*(2*r) - (m*(2*r) + r)) :=
  poly_eq_of_norm (values [m, r])
    (((var 0 + 1)*(2*var 1) - (var 0*(2*var 1) + var 1))*((var 0 + 1)*(2*var 1) - (var 0*(2*var 1) + var
      1)))
    ((var 0*(2*var 1) - (var 0*(2*var 1) + var 1))*(var 0*(2*var 1) - (var 0*(2*var 1) + var 1))) rfl

theorem avoid_false_carry {s r : Int} (hs : 0 < s) (hr : 2*r < s) (m : Int) :
    sq (rounded s m r*s-(m*s+r)) < sq ((m+1)*s-(m*s+r)) := by
  rw [guard_clear hr]
  apply lt_of_gap
  rw [squared_regret]
  exact imul_pos_af hs (gap_pos hr)

/-! ## Magnitudes and the absolute mean -/

def mag (x : Int) := if x < 0 then -x else x

theorem mag_of_nonnegative {x : Int} (h : 0 ≤ x) : mag x = x :=
  ite_eq_right (fun e => exclude_le e h)

theorem mag_of_nonpositive {x : Int} (h : x ≤ 0) : mag x = -x := by
  by_cases g : x < 0
  · exact ite_eq_left g
  · rw [ile_antisymm h (le_of_no_lt g)]
    rfl

theorem neg_order {x y : Int} (h : x ≤ y) : -y ≤ -x := by
  apply ile_of_sub_nonneg
  rw [show -x - -y = y-x from poly_eq_of_norm (values [x, y])
    (-var 0 - (-var 1))
    (var 1 - var 0) rfl]
  exact isub_nonneg_of_le h

theorem mag_neg (x : Int) : mag (-x) = mag x := by
  rcases ile_total x 0 with h|h
  · rw [mag_of_nonpositive h, mag_of_nonnegative (show 0 ≤ -x from neg_order h)]
  · rw [mag_of_nonnegative h, mag_of_nonpositive (show -x ≤ 0 from neg_order h), ineg_neg]

theorem mag_nonneg (x : Int) : 0 ≤ mag x := by
  rcases ile_total x 0 with h|h
  · rw [mag_of_nonpositive h]
    exact neg_order h
  · rw [mag_of_nonnegative h]
    exact h

theorem mag_upper (x : Int) : x ≤ mag x := by
  rcases ile_total x 0 with h|h
  · exact ile_trans_af h (mag_nonneg x)
  · rw [mag_of_nonnegative h]
    exact ile_refl_af _

theorem mag_lower (x : Int) : -x ≤ mag x := by
  rw [← mag_neg]
  exact mag_upper _

theorem mag_bound {x a : Int} (h : x ≤ a) (g : -x ≤ a) : mag x ≤ a := by
  rcases ile_total x 0 with e|e
  · rw [mag_of_nonpositive e]
    exact g
  · rw [mag_of_nonnegative e]
    exact h

theorem mag_triangle (x y : Int) : mag (x+y) ≤ mag x + mag y := by
  apply mag_bound (iadd_le_iadd_af (mag_upper x) (mag_upper y))
  rw [ineg_add]
  exact iadd_le_iadd_af (mag_lower x) (mag_lower y)

theorem mag_scale {s : Int} (hs : 0 ≤ s) (x : Int) : mag (s*x) = s*mag x := by
  rcases ile_total 0 x with h|h
  · rw [mag_of_nonnegative h, mag_of_nonnegative (imul_nonneg_af hs h)]
  · have e := imul_le_left hs h
    rw [imul_zero] at e
    rw [mag_of_nonpositive h, mag_of_nonpositive e, imul_neg]

theorem mag_product (x y : Int) : mag (x*y) = mag x*mag y := by
  rcases ile_total 0 x with h|h
  · rw [mag_scale h, mag_of_nonnegative h]
  · rw [mag_of_nonpositive h, ← mag_scale (show 0 ≤ -x from neg_order h), ineg_mul, mag_neg]

theorem mag_sq (x : Int) : sq (mag x) = sq x :=
  (mag_product x x).symm.trans (mag_of_nonnegative (isq_nonneg_af _))

theorem mag_zero {x : Int} : mag x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have l := mag_lower x
    have u := mag_upper x
    rw [h] at l u
    have g := neg_order l
    rw [ineg_neg] at g
    exact ile_antisymm u g
  · intro h
    rw [h]
    rfl

variable {I : Type}

def mass (is : List I) (w : I → Int) := total is (fun i => mag (w i))
def count (is : List I) := total is (fun _ => 1)

theorem mass_nonnegative (is : List I) (w : I → Int) : 0 ≤ mass is w := by
  rw [← total_zero is]
  exact total_mono is (fun i => mag_nonneg (w i))

theorem mass_scale (is : List I) (w : I → Int) (s : Int) :
    mass is (fun i => s*w i) = mag s * mass is w := by
  unfold mass
  rw [← total_scale]
  exact total_congr is (fun _ => mag_product _ _)

theorem mass_triangle (is : List I) (w v : I → Int) :
    mass is (fun i => w i + v i) ≤ mass is w + mass is v := by
  unfold mass
  rw [← total_add]
  exact total_mono is (fun _ => mag_triangle _ _)

theorem count_nonnegative (is : List I) : 0 ≤ count is := by
  rw [← total_zero is]
  exact total_mono is (fun _ => (by decide : (0 : Int) ≤ 1))

theorem count_nonempty (i : I) (is : List I) : 0 < count (i::is) :=
  ilt_add_pos_nonneg (by decide : (0 : Int) < 1) (count_nonnegative is)

theorem absmean_units (is : List I) (w : I → Int) {s : Int} (hs : 0 < s) (i : I) :
    s*w i * mass is w = w i * mass is (fun j => s*w j) := by
  rw [mass_scale, mag_of_nonnegative (pos_nonneg hs), imul_comm s, imul_assoc]

theorem absmean_subadditive (is : List I) (w : I → Int) :
    mag (total is w) ≤ mass is w := by
  induction is with
  | nil => exact ile_refl_af 0
  | cons i is ih =>
    exact ile_trans_af (mag_triangle (w i) (total is w)) (iadd_le_iadd_af (ile_refl_af _) ih)

/-! ## Ternary weights

Compare 2 n w with ±Σ|w|. Equality goes to zero. At zero total
magnitude every component selects the zero branch.
-/

inductive Trit where
  | minus | zero | plus
  deriving DecidableEq

open Trit

def value : Trit → Int
  | minus => -1
  | zero => 0
  | plus => 1

def opposite : Trit → Trit
  | minus => plus
  | zero => zero
  | plus => minus

def quant (a x : Int) : Trit :=
  if a < 2*x then plus else if 2*x < -a then minus else zero

def encode (is : List I) (w : I → Int) (i : I) :=
  quant (mass is w) (count is*w i)

theorem quant_positive {a x : Int} (h : a < 2*x) : quant a x = plus := ite_eq_left h

theorem quant_negative {a x : Int} (ha : 0 ≤ a) (h : 2*x < -a) : quant a x = minus := by
  have g : 2*x ≤ a := ile_trans_af (strict_weak h) (ile_trans_af (neg_order ha) ha)
  unfold quant
  rw [ite_eq_right (fun e => exclude_le e g), ite_eq_left h]

theorem quant_deadzone {a x : Int} (h : -a ≤ 2*x) (g : 2*x ≤ a) : quant a x = zero := by
  unfold quant
  rw [ite_eq_right (fun e => exclude_le e g), ite_eq_right (fun e => exclude_le e h)]

theorem quant_zero {a : Int} (h : 0 ≤ a) : quant a 0 = zero :=
  quant_deadzone (neg_order h) h

theorem quant_half {x : Int} (h : 0 ≤ x) : quant (2*x) x = zero := by
  have g := imul_nonneg_af (by decide : (0 : Int) ≤ 2) h
  exact quant_deadzone (ile_trans_af (neg_order g) g) (ile_refl_af _)

theorem quant_scale {s : Int} (h : 0 < s) (a x : Int) : quant (s*a) (s*x) = quant a x := by
  unfold quant
  rw [show 2*(s*x) = s*(2*x) from poly_eq_of_norm (values [s, x])
    (2*(var 0*var 1))
    (var 0*(2*var 1)) rfl, ← imul_neg]
  by_cases e : a < 2*x
  · rw [ite_eq_left e, ite_eq_left (scale_lt h e)]
  rw [ite_eq_right e, ite_eq_right (fun g => e (unscale_lt h g))]
  by_cases f : 2*x < -a
  · rw [ite_eq_left f, ite_eq_left (scale_lt h f)]
  · rw [ite_eq_right f, ite_eq_right (fun g => f (unscale_lt h g))]

theorem absmean_invariant (is : List I) (w : I → Int) {s : Int} (hs : 0 < s) (i : I) :
    encode is (fun j => s*w j) i = encode is w i := by
  unfold encode
  rw [mass_scale, mag_of_nonnegative (pos_nonneg hs), ← imul_assoc, imul_comm (count is) s,
    imul_assoc, quant_scale hs]

theorem zero_weight (is : List I) (w : I → Int) {i : I} (h : w i = 0) :
    encode is w i = zero := by
  unfold encode
  rw [h, imul_zero]
  exact quant_zero (mass_nonnegative is w)

theorem opposite_twice (t : Trit) : opposite (opposite t) = t := by cases t <;> rfl

theorem opposite_sign (t : Trit) : value (opposite t) = -value t := by cases t <;> rfl

theorem ternary_range (t : Trit) : value t = -1 ∨ value t = 0 ∨ value t = 1 := by
  cases t <;> decide

theorem ternary_injective {s t : Trit} (h : value s = value t) : s = t := by
  revert h
  cases s <;> cases t <;> decide

theorem ternary_cube (t : Trit) : sq (value t)*value t = value t := by cases t <;> rfl

theorem ternary_support (t : Trit) : sq (value t) = mag (value t) := by cases t <;> rfl

theorem ternary_unit (t : Trit) : mag (value t) ≤ 1 := by cases t <;> decide

def signed : Trit → Int → Int
  | minus, x => -x
  | zero, _ => 0
  | plus, x => x

def positivePart : Trit → Int → Int
  | plus, x => x
  | minus, _ => 0
  | zero, _ => 0

def negativePart (t : Trit) := positivePart (opposite t)

theorem signed_product (t : Trit) (x : Int) : signed t x = value t*x := by
  cases t
  · exact (ineg_mul 1 x |>.trans (congrArg Neg.neg (ione_mul x))).symm
  · exact (izero_mul x).symm
  · exact (ione_mul x).symm

theorem signed_split (t : Trit) (x : Int) :
    signed t x = positivePart t x - negativePart t x := by
  cases t
  · exact (izero_add (-x)).symm
  · rfl
  · exact (iadd_zero x).symm

theorem signed_negate (t : Trit) (x : Int) : signed (opposite t) x = -signed t x := by
  rw [signed_product, opposite_sign, ineg_mul, signed_product]

theorem signed_add (t : Trit) (x y : Int) : signed t (x+y) = signed t x + signed t y := by
  rw [signed_product, signed_product, signed_product, imul_add]

theorem signed_scale (t : Trit) (s x : Int) : signed t (s*x) = s*signed t x := by
  rw [signed_product, signed_product, ← imul_assoc, imul_comm (value t), imul_assoc]

theorem signed_bound (t : Trit) (x : Int) : mag (signed t x) ≤ mag x := by
  rw [signed_product, mag_product]
  exact ile_trans_af (imul_le_right (mag_nonneg x) (ternary_unit t))
    (ile_of_sub_nonneg (by rw [ione_mul, isub_self]; exact ile_refl_af _))

theorem signed_twice (t : Trit) (x : Int) : signed t (signed t x) = mag (value t)*x := by
  rw [signed_product, signed_product, ← imul_assoc, ← ternary_support]
  rfl

def accum (is : List I) (w : I → Trit) (v : I → Int) :=
  total is (fun i => signed (w i) (v i))

theorem total_negative (is : List I) (v : I → Int) :
    total is (fun i => -v i) = -total is v := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    exact (congrArg (-v i + ·) ih).trans (ineg_add _ _).symm

theorem total_difference (is : List I) (u v : I → Int) :
    total is (fun i => u i - v i) = total is u - total is v := by
  rw [Int.sub_eq_add_neg, ← total_negative, ← total_add]
  rfl

theorem accum_exact (is : List I) (w : I → Trit) (v : I → Int) :
    accum is w v = dot is (fun i => value (w i)) v :=
  total_congr is (fun _ => signed_product _ _)

theorem add_sub_dot (is : List I) (w : I → Trit) (v : I → Int) :
    dot is (fun i => value (w i)) v =
      total is (fun i => positivePart (w i) (v i)) - total is (fun i => negativePart (w i) (v i)) := by
  rw [← accum_exact, ← total_difference]
  exact total_congr is (fun _ => signed_split _ _)

theorem accum_scale (is : List I) (w : I → Trit) (v : I → Int) (s : Int) :
    accum is w (fun i => s*v i) = s*accum is w v := by
  unfold accum
  rw [← total_scale]
  exact total_congr is (fun _ => signed_scale _ _ _)

theorem accum_add (is : List I) (w : I → Trit) (u v : I → Int) :
    accum is w (fun i => u i + v i) = accum is w u + accum is w v := by
  unfold accum
  rw [← total_add]
  exact total_congr is (fun _ => signed_add _ _ _)

theorem accum_negate (is : List I) (w : I → Trit) (v : I → Int) :
    accum is (fun i => opposite (w i)) v = -accum is w v := by
  unfold accum
  rw [← total_negative]
  exact total_congr is (fun _ => signed_negate _ _)

theorem accum_range (is : List I) (w : I → Trit) (v : I → Int) :
    mag (accum is w v) ≤ mass is v :=
  ile_trans_af (absmean_subadditive is _) (total_mono is (fun _ => signed_bound _ _))

theorem ternary_dot_range (is : List I) (w v : I → Trit) :
    mag (accum is w (fun i => value (v i))) ≤ count is :=
  ile_trans_af (accum_range is w _) (total_mono is (fun _ => ternary_unit _))

theorem ternary_energy (is : List I) (w : I → Trit) :
    accum is w (fun i => value (w i)) = mass is (fun i => value (w i)) := by
  rw [accum_exact]
  exact total_congr is (fun _ => ternary_support _)

theorem range_sharp (is : List I) :
    accum is (fun _ => plus) (fun _ => 1) = count is ∧
    accum is (fun _ => minus) (fun _ => 1) = -count is :=
  ⟨rfl, total_negative is (fun _ => 1)⟩

/-! ## Gram determinant as a sum of squared minors -/

theorem minor_expansion (x v y u : Int) :
    sq (x*v - (y*u)) = x*x*(v*v) + (y*y*(u*u)) - (2*x*y*(u*v)) :=
  poly_eq_of_norm (values [x, v, y, u])
    ((var 0*var 1 - (var 2*var 3))*(var 0*var 1 - (var 2*var 3)))
    (var 0*var 0*(var 1*var 1) + (var 2*var 2*(var 3*var 3)) - (2*var 0*var 2*(var 3*var 1))) rfl

theorem gram_step (x a y b c : Int) :
    (x*x + a)*(y*y + b) - sq (x*y + c) = a*b - sq c + (x*x*b + (y*y*a) - (2*x*y*c)) :=
  poly_eq_of_norm (values [x, a, y, b, c])
    ((var 0*var 0 + var 1)*(var 2*var 2 + var 3) - ((var 0*var 2 + var 4)*(var 0*var 2 + var 4)))
    (var 1*var 3 - (var 4*var 4) + (var 0*var 0*var 3 + (var 2*var 2*var 1) - (2*var 0*var 2*var 4))) rfl

def mismatch (is : List I) (w v : I → Int) (x y : Int) :=
  total is (fun i => sq (x*v i-y*w i))

theorem mismatch_nonneg (is : List I) (w v : I → Int) (x y : Int) :
    0 ≤ mismatch is w v x y := by
  rw [← total_zero is]
  exact total_mono is (fun _ => isq_nonneg_af _)

theorem mismatch_expansion (is : List I) (w v : I → Int) (x y : Int) :
    mismatch is w v x y = x*x*dot is v v + y*y*dot is w w - 2*x*y*dot is w v := by
  unfold dot
  rw [← total_scale, ← total_scale, ← total_scale, ← total_add, ← total_difference]
  exact total_congr is (fun _ => minor_expansion _ _ _ _)

def minors : List I → (I → Int) → (I → Int) → Int
  | [], _, _ => 0
  | i::is, w, v => minors is w v + mismatch is w v (w i) (v i)

theorem minors_nonneg (is : List I) (w v : I → Int) : 0 ≤ minors is w v := by
  induction is with
  | nil => exact ile_refl_af _
  | cons i is ih => exact ile_add_nonneg ih (mismatch_nonneg is w v _ _)

theorem finite_gram (is : List I) (w v : I → Int) :
    dot is w w*dot is v v-sq (dot is w v) = minors is w v := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change (w i*w i+dot is w w)*(v i*v i+dot is v v)-sq (w i*v i+dot is w v) = _
    rw [gram_step, ih, minors, mismatch_expansion]

theorem finite_cauchy (is : List I) (w v : I → Int) :
    sq (dot is w v) ≤ dot is w w * dot is v v := by
  apply ile_of_sub_nonneg
  rw [finite_gram]
  exact minors_nonneg is w v

theorem ternary_cauchy (is : List I) (w : I → Trit) (v : I → Int) :
    sq (accum is w v) ≤ mass is (fun i => value (w i))*dot is v v := by
  rw [← ternary_energy, accum_exact, accum_exact]
  exact finite_cauchy is _ _

theorem ternary_pair_cauchy (is : List I) (w v : I → Trit) :
    sq (accum is w (fun i => value (v i))) ≤
      mass is (fun i => value (w i))*mass is (fun i => value (v i)) := by
  rw [← ternary_energy is v, accum_exact is v]
  exact ternary_cauchy _ _ _

theorem ternary_dense_bound (is : List I) (w : I → Trit) (v : I → Int) :
    sq (accum is w v) ≤ count is*dot is v v := by
  have h : 0 ≤ dot is v v := by
    rw [← total_zero is]
    exact total_mono is (fun _ => isq_nonneg_af _)
  exact ile_trans_af (ternary_cauchy is w v) (imul_le_right h (total_mono is (fun _ => ternary_unit _)))

/-! ## Base-three injectivity and byte occupancy

The first trit occupies the units place. Separate bounds for adjacent
radix blocks give uniqueness without any machine division.
-/

def digit : Trit → Nat
  | minus => 0
  | zero => 1
  | plus => 2

def push (t : Trit) (n : Nat) := 3*n + digit t

def radix : List Trit → Nat
  | [] => 0
  | t::ts => push t (radix ts)

theorem digit_bounded (t : Trit) : digit t < 3 := by cases t <;> decide

theorem digit_injective {t u : Trit} : digit t = digit u → t = u := by
  cases t <;> cases u <;> decide

theorem balanced_digit (t : Trit) : Int.ofNat (digit t) = value t + 1 := by cases t <;> rfl

theorem complement_digit (t : Trit) : digit t + digit (opposite t) = 2 := by cases t <;> rfl

theorem push_lower (t : Trit) (n : Nat) : 3*n ≤ push t n := Nat.le_add_right _ _

theorem push_upper (t : Trit) (n : Nat) : push t n < 3*(n+1) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_lt_add_left (digit_bounded t) _

theorem radix_blocks {m n : Nat} (h : m < n) (t u : Trit) : push t m < push u n :=
  Nat.lt_of_lt_of_le (push_upper t m) (Nat.le_trans (Nat.mul_le_mul_left 3 h) (push_lower u n))

private theorem prefix_cancel {k a b : Nat} (e : k+a = k+b) : a = b := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at e
    exact e
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at e
    exact ih (Nat.succ.inj e)

theorem push_injective {t u : Trit} {m n : Nat} (e : push t m = push u n) : t = u ∧ m = n := by
  rcases Nat.lt_trichotomy m n with h|h|h
  · have g := radix_blocks h t u
    rw [e] at g
    exact False.elim (Nat.lt_irrefl _ g)
  · subst n
    exact ⟨digit_injective (prefix_cancel e), rfl⟩
  · have g := radix_blocks h u t
    rw [e] at g
    exact False.elim (Nat.lt_irrefl _ g)

theorem radix_unique {ts us : List Trit} (len : ts.length = us.length)
    (e : radix ts = radix us) : ts = us := by
  induction ts generalizing us with
  | nil =>
    cases us with
    | nil => rfl
    | cons => exact False.elim (Nat.noConfusion len)
  | cons t ts ih =>
    cases us with
    | nil => exact False.elim (Nat.noConfusion len)
    | cons u us =>
      obtain ⟨ht,hr⟩ := push_injective e
      rw [ht, ih (Nat.succ.inj len) hr]

theorem radix_limit (ts : List Trit) : radix ts < 3^ts.length := by
  induction ts with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    change push t (radix ts) < 3^(ts.length+1)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_lt_of_le (push_upper _ _) (Nat.mul_le_mul_left _ ih)

theorem five_fit : 3^5 = 243 ∧ 3^5 ≤ (256 : Nat) := by decide

theorem five_trits (a b c d e : Trit) : radix [a,b,c,d,e] < 243 := radix_limit _

theorem six_overflow : 256 < (3 : Nat)^6 := by decide

theorem byte_slack : 256 - (3 : Nat)^5 = 13 ∧ (3 : Nat)^5+13 = 256 := by decide

theorem last_valid_byte : radix [plus,plus,plus,plus,plus] = 242 := rfl

theorem all_zero_byte : radix [zero,zero,zero,zero,zero] = 121 := rfl

theorem spare_not_code {n : Nat} (h : 243 ≤ n) (a b c d e : Trit) :
    radix [a,b,c,d,e] ≠ n := by
  intro eq
  have g := five_trits a b c d e
  rw [eq] at g
  exact Nat.not_le.mpr g h

theorem length_essential : radix [plus] = radix [plus,minus] := rfl

theorem two_byte_density : 3^10 ≤ (256 : Nat)^2 ∧ (256 : Nat)^2 < 3^11 := by decide

theorem bit_saving (bytes : Nat) : 2*(5*bytes) = 8*bytes+2*bytes := by
  rw [← nat_mul_assoc_af, ← nat_add_mul_af]

theorem seven_bits_insufficient : (2 : Nat)^7 < 3^5 := by decide

/-! ## Scale storage

A group contains b·n weights, n first-stage blocks and one second-stage
scale. Single quantization stores a 32-bit scale per block. Double
quantization stores 8-bit codes and one 32-bit scale per group. All
counts refer to complete groups without alignment or global headers.
-/

def groupSize (b n : Int) := b*n

def plainMeta (n : Int) := 32*n

def nestedMeta (n : Int) := 8*n + 32

def plainBits (b n : Int) := 4*groupSize b n + plainMeta n

def nestedBits (b n : Int) := 4*groupSize b n + nestedMeta n

def saved (b n : Int) := plainBits b n - nestedBits b n

theorem plain_per_weight (b n : Int) :
    plainBits b n = n*(4*b + 32) :=
  poly_eq_of_norm (values [b, n])
    (4*(var 0*var 1) + (32*var 1))
    (var 1*(4*var 0 + 32)) rfl

theorem nested_per_weight (b n : Int) :
    nestedBits b n = n*(4*b + 8) + 32 :=
  poly_eq_of_norm (values [b, n])
    (4*(var 0*var 1) + (8*var 1 + 32))
    (var 1*(4*var 0 + 8) + 32) rfl

theorem saved_per_group (b n : Int) :
    saved b n = 24*n - 32 :=
  poly_eq_of_norm (values [b, n])
    (4*(var 0*var 1) + (32*var 1) - (4*(var 0*var 1) + (8*var 1 + 32)))
    (24*var 1 - 32) rfl

theorem metadata_only (b n : Int) :
    saved b n = plainMeta n - nestedMeta n :=
  poly_eq_of_norm (values [b, n])
    (4*(var 0*var 1) + (32*var 1) - (4*(var 0*var 1) + (8*var 1 + 32)))
    (32*var 1 - (8*var 1 + 32)) rfl

theorem saving_independent (b n c : Int) :
    saved b n = saved c n :=
  poly_eq_of_norm (values [b, n, c])
    (4*(var 0*var 1) + (32*var 1) - (4*(var 0*var 1) + (8*var 1 + 32)))
    (4*(var 2*var 1) + (32*var 1) - (4*(var 2*var 1) + (8*var 1 + 32))) rfl

theorem marginal_saving (b n t : Int) :
    saved b (n + t) - saved b n = 24*t :=
  poly_eq_of_norm (values [b, n, t])
    (4*(var 0*(var 1 + var 2)) + (32*(var 1 + var 2)) - (4*(var 0*(var 1 + var 2)) + (8*(var 1 + var 2)
      + 32)) - (4*(var 0*var 1) + (32*var 1) - (4*(var 0*var 1) + (8*var 1 + 32))))
    (24*var 2) rfl

theorem plain_split (b n m : Int) :
    plainBits b (n + m) = plainBits b n + plainBits b m :=
  poly_eq_of_norm (values [b, n, m])
    (4*(var 0*(var 1 + var 2)) + (32*(var 1 + var 2)))
    (4*(var 0*var 1) + (32*var 1) + (4*(var 0*var 2) + (32*var 2))) rfl

theorem nested_split (b n m : Int) :
    nestedBits b n + nestedBits b m = nestedBits b (n + m) + 32 :=
  poly_eq_of_norm (values [b, n, m])
    (4*(var 0*var 1) + (8*var 1 + 32) + (4*(var 0*var 2) + (8*var 2 + 32)))
    (4*(var 0*(var 1 + var 2)) + (8*(var 1 + var 2) + 32) + 32) rfl

theorem header_amortization (b t n : Int) :
    nestedBits b (t*n) - (t*nestedBits b n) = 32*(1 - t) :=
  poly_eq_of_norm (values [b, t, n])
    (4*(var 0*(var 1*var 2)) + (8*(var 1*var 2) + 32) - (var 1*(4*(var 0*var 2) + (8*var 2 + 32))))
    (32*(1 - var 1)) rfl

theorem fixed_width_growth (b t n : Int) :
    nestedBits (b + t) n - nestedBits b n = 4*t*n :=
  poly_eq_of_norm (values [b, t, n])
    (4*((var 0 + var 1)*var 2) + (8*var 2 + 32) - (4*(var 0*var 2) + (8*var 2 + 32)))
    (4*var 1*var 2) rfl

theorem metadata_ratio (n : Int) :
    4*nestedMeta n = plainMeta n + 128 :=
  poly_eq_of_norm (values [n])
    (4*(8*var 0 + 32))
    (32*var 0 + 128) rfl

theorem metadata_ceiling (n b : Int) :
    3*plainMeta n - (4*saved b n) = 128 :=
  poly_eq_of_norm (values [n, b])
    (3*(32*var 0) - (4*(4*(var 1*var 0) + (32*var 0) - (4*(var 1*var 0) + (8*var 0 + 32)))))
    128 rfl

theorem plain_density (b n m : Int) :
    plainBits b n*groupSize b m = plainBits b m*groupSize b n :=
  poly_eq_of_norm (values [b, n, m])
    ((4*(var 0*var 1) + (32*var 1))*(var 0*var 2))
    ((4*(var 0*var 2) + (32*var 2))*(var 0*var 1)) rfl

theorem nested_density (b n m : Int) :
    nestedBits b n*groupSize b m - (nestedBits b m*groupSize b n) = 32*b*(m - n) :=
  poly_eq_of_norm (values [b, n, m])
    ((4*(var 0*var 1) + (8*var 1 + 32))*(var 0*var 2) - ((4*(var 0*var 2) + (8*var 2 + 32))*(var 0*var
      1)))
    (32*var 0*(var 2 - var 1)) rfl

theorem width_density (b n c : Int) :
    nestedBits b n*groupSize c n - (nestedBits c n*groupSize b n) = nestedMeta n*n*(c - b) :=
  poly_eq_of_norm (values [b, n, c])
    ((4*(var 0*var 1) + (8*var 1 + 32))*(var 2*var 1) - ((4*(var 2*var 1) + (8*var 1 + 32))*(var 0*var
      1)))
    ((8*var 1 + 32)*var 1*(var 2 - var 0)) rfl

theorem relative_saving_growth (b m n : Int) :
    saved b m*plainMeta n - (saved b n*plainMeta m) = 1024*(m - n) :=
  poly_eq_of_norm (values [b, m, n])
    ((4*(var 0*var 1) + (32*var 1) - (4*(var 0*var 1) + (8*var 1 + 32)))*(32*var 2) - ((4*(var 0*var 2)
      + (32*var 2) - (4*(var 0*var 2) + (8*var 2 + 32)))*(32*var 1)))
    (1024*(var 1 - var 2)) rfl

theorem compression_vs_half (b n : Int) :
    16*groupSize b n - nestedBits b n = 4*((3*b - 2)*n - 8) :=
  poly_eq_of_norm (values [b, n])
    (16*(var 0*var 1) - (4*(var 0*var 1) + (8*var 1 + 32)))
    (4*((3*var 0 - 2)*var 1 - 8)) rfl

theorem compression_vs_full (b n : Int) :
    32*groupSize b n - nestedBits b n = 4*((7*b - 2)*n - 8) :=
  poly_eq_of_norm (values [b, n])
    (32*(var 0*var 1) - (4*(var 0*var 1) + (8*var 1 + 32)))
    (4*((7*var 0 - 2)*var 1 - 8)) rfl

theorem nested_break_even (b n : Int) :
    nestedBits b n < plainBits b n ↔ 32 < 24*n := by
  have e := saved_per_group b n
  unfold saved at e
  exact ⟨fun h => lt_of_gap (e ▸ gap_pos h), fun h => lt_of_gap (e.symm ▸ gap_pos h)⟩

theorem storage_amortizes {b n m : Int} (hb : 0 < b) (h : n < m) :
    nestedBits b m*groupSize b n < nestedBits b n*groupSize b m := by
  apply lt_of_gap
  rw [nested_density]
  exact imul_pos_af (imul_pos_af (by decide) hb) (gap_pos h)

theorem one_block_loss (b : Int) : saved b 1 = -8 := saved_per_group b 1

theorem two_blocks_profit (b : Int) : saved b 2 = 16 := saved_per_group b 2

theorem full_group_inventory :
    groupSize 64 256 = 16384 ∧ plainBits 64 256 = 73728 ∧ nestedBits 64 256 = 67616 := by decide

theorem plain_scale_bpw : 2*plainMeta 256 = groupSize 64 256 := rfl

theorem nested_scale_bpw : 512*nestedMeta 256 = 65*groupSize 64 256 := rfl

theorem nested_total_bpw : 512*nestedBits 64 256 = 2113*groupSize 64 256 := rfl

theorem exact_bpw_saving : 512*saved 64 256 = 191*groupSize 64 256 := rfl

theorem exact_scale_fraction :
    256*(plainMeta 256-nestedMeta 256) = 191*plainMeta 256 := rfl

theorem saved_bytes : saved 64 256 = 764*8 := rfl

theorem quarter_compression_miss :
    4*nestedBits 64 256 > 16*groupSize 64 256 ∧
    3*nestedBits 64 256 < 16*groupSize 64 256 := by decide

/-! ## Four-bit reconstruction

An integer NF4 table in millionths, with seven levels below zero and
eight above. These certificates concern this explicit fixed-point table.
-/

def bins : List Int :=
  [-1000000, -696193, -525073, -394917, -284441, -184773, -91050, 0,
   79580, 160930, 246112, 337915, 440710, 562617, 722957, 1000000]

def level (i : Nat) := values bins i

def Rising (f : Nat → Int) : Nat → Prop
  | 0 => True
  | n+1 => Rising f n ∧ f n < f (n+1)

theorem rising_strict {n i j : Nat} {f : Nat → Int} (h : Rising f n)
    (e : i < j) (g : j ≤ n) : f i < f j := by
  induction n generalizing j with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_trans g (Nat.zero_le i)) e)
  | succ n ih =>
    change Rising f n ∧ f n < f (n+1) at h
    rcases Nat.eq_or_lt_of_le g with rfl|w
    · have r : i ≤ n := Nat.le_of_succ_le_succ e
      rcases Nat.eq_or_lt_of_le r with rfl|a
      · exact h.2
      · have b := ih h.1 a (Nat.le_refl _)
        apply lt_of_gap
        have p := ilt_add_pos_nonneg (gap_pos h.2) (pos_nonneg (gap_pos b))
        have k (x y z : Int) : x-y+(y-z) = x-z :=
          poly_eq_of_norm (values [x, y, z])
            (var 0 - var 1 + (var 1 - var 2))
            (var 0 - var 2) rfl
        rw [k] at p
        exact p
    · exact ih h.1 e (Nat.le_of_succ_le_succ w)

theorem nf4_cardinality : bins.length = 2^4 := rfl

theorem nf4_steps : Rising level 15 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩, by decide⟩

theorem nf4_strict {i j : Nat} (h : i < j) (g : j ≤ 15) : level i < level j :=
  rising_strict nf4_steps h g

theorem nf4_injective {i j : Nat} (hi : i ≤ 15) (hj : j ≤ 15) (e : level i = level j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with g|g|g
  · exact False.elim (pos_ne (gap_pos (nf4_strict g hj)) (isub_eq_zero_iff.mpr e.symm))
  · exact g
  · exact False.elim (pos_ne (gap_pos (nf4_strict g hi)) (isub_eq_zero_iff.mpr e))

theorem nf4_mono {i j : Nat} (h : i ≤ j) (hj : j ≤ 15) : level i ≤ level j := by
  rcases Nat.eq_or_lt_of_le h with e|e
  · rw [e]
    exact ile_refl_af _
  · exact strict_weak (nf4_strict e hj)

theorem nf4_negative {i : Nat} (h : i < 7) : level i < 0 := nf4_strict h (by decide)

theorem nf4_positive {i : Nat} (h : 7 < i) (g : i ≤ 15) : 0 < level i := nf4_strict h g

theorem nf4_zero_code {i : Nat} (hi : i ≤ 15) : level i = 0 ↔ i = 7 :=
  ⟨fun h => nf4_injective hi (by decide) h, fun h => by rw [h]; rfl⟩

theorem nf4_range {i : Nat} (h : i ≤ 15) : mag (level i) ≤ 1000000 := by
  apply mag_bound
  · exact nf4_mono h (Nat.le_refl _)
  · exact neg_order (nf4_mono (Nat.zero_le i) h)

theorem nf4_endpoints : level 0 = -level 15 ∧ level 15 = 1000000 := by decide

theorem nf4_center_asymmetric :
    level 7-level 6 = 91050 ∧ level 8-level 7 = 79580 ∧ -level 6 ≠ level 8 := by decide

theorem nf4_tail_asymmetric :
    level 1-level 0 = 303807 ∧ level 15-level 14 = 277043 := by decide

def restore (s : Int) (i : Nat) := s*level i

theorem restore_order {i j : Nat} {s : Int} (hs : 0 < s) (e : i < j) (g : j ≤ 15) :
    restore s i < restore s j := scale_lt hs (nf4_strict e g)

theorem restore_range {i : Nat} (h : i ≤ 15) (s : Int) :
    mag (restore s i) ≤ mag s*1000000 := by
  unfold restore
  rw [mag_product]
  exact imul_le_left (mag_nonneg s) (nf4_range h)

theorem restore_zero (s : Int) : restore s 7 = 0 := imul_zero s

theorem restore_scale (s t : Int) (i : Nat) : restore (t*s) i = t*restore s i :=
  imul_assoc _ _ _

theorem restore_difference (s t : Int) (i : Nat) : restore s i - restore t i = (s-t)*level i :=
  (isub_mul _ _ _).symm

theorem nested_scale_error (s t : Int) {i : Nat} (h : i ≤ 15) :
    mag (restore s i - restore t i) ≤ mag (s-t)*1000000 := by
  rw [restore_difference]
  exact restore_range h _

theorem level_error (s : Int) (i j : Nat) :
    mag (restore s i-restore s j) = mag s*mag (level i-level j) := by
  unfold restore
  rw [← imul_sub, mag_product]

theorem dequant_triangle (x y z : Int) : mag (x-z) ≤ mag (x-y)+mag (y-z) := by
  have e := mag_triangle (x-y) (y-z)
  rw [show x-y+(y-z) = x-z from poly_eq_of_norm (values [x, y, z])
    (var 0 - var 1 + (var 1 - var 2))
    (var 0 - var 2) rfl] at e
  exact e

theorem nested_error (x s t : Int) {i : Nat} (h : i ≤ 15) :
    mag (x-restore t i) ≤ mag (x-restore s i) + mag (s-t)*1000000 :=
  ile_trans_af (dequant_triangle _ _ _) (iadd_le_iadd_af (ile_refl_af _) (nested_scale_error s t h))

theorem two_code_error (s t : Int) {i : Nat} (h : i ≤ 15) (j : Nat) :
    mag (restore s i-restore t j) ≤ mag (s-t)*1000000 + mag t*mag (level i-level j) := by
  rw [← level_error]
  exact ile_trans_af (dequant_triangle _ _ _) (iadd_le_iadd_af (nested_scale_error s t h) (ile_refl_af _))

theorem endpoint_attains (s t : Int) : mag (restore s 15-restore t 15) = mag (s-t)*1000000 := by
  rw [restore_difference, mag_product]
  rfl

theorem sign_symmetric_error (x y : Int) : mag (x-y) = mag (y-x) := by
  rw [show x-y = -(y-x) from poly_eq_of_norm (values [x, y])
    (var 0 - var 1)
    (-(var 1 - var 0)) rfl, mag_neg]

theorem reverse_error (x y : Int) : mag x-mag y ≤ mag (x-y) := by
  apply ile_of_sub_nonneg
  have e := mag_triangle (x-y) y
  rw [show x-y+y = x from poly_eq_of_norm (values [x, y])
    (var 0 - var 1 + var 1)
    (var 0) rfl] at e
  have k (a b c : Int) : a-(b-c) = a+c-b :=
    poly_eq_of_norm (values [a, b, c])
    (var 0 - (var 1 - var 2))
    (var 0 + var 2 - var 1) rfl
  rw [k]
  exact isub_nonneg_of_le e

theorem block_error (is : List I) (x y z : I → Int) :
    mass is (fun i => x i-z i) ≤ mass is (fun i => x i-y i) + mass is (fun i => y i-z i) := by
  unfold mass
  rw [← total_add]
  exact total_mono is (fun _ => dequant_triangle _ _ _)

theorem score_error (is : List I) (x y v : I → Int) :
    mag (dot is x v - dot is y v) ≤ total is (fun i => mag (x i-y i)*mag (v i)) := by
  unfold dot
  rw [← total_difference]
  apply ile_trans_af (absmean_subadditive is _)
  apply total_mono
  intro i
  change mag (x i*v i-y i*v i) ≤ _
  rw [← isub_mul, mag_product]
  exact ile_refl_af _

theorem score_error_squared (is : List I) (x y v : I → Int) :
    sq (dot is x v - dot is y v) ≤ total is (fun i => sq (x i-y i))*dot is v v := by
  have e : dot is x v - dot is y v = dot is (fun i => x i-y i) v := by
    unfold dot
    rw [← total_difference]
    exact total_congr is (fun _ => (isub_mul _ _ _).symm)
  rw [e]
  exact finite_cauchy _ _ _

/-! ## Error energy and correlated residuals -/

theorem nested_energy (x t c s : Int) :
    sq (x - (t*c)) = sq (x - (s*c)) + (2*(x - (s*c))*(s - t)*c) + (sq (s - t)*sq c) :=
  poly_eq_of_norm (values [x, t, c, s])
    ((var 0 - (var 1*var 2))*(var 0 - (var 1*var 2)))
    ((var 0 - (var 3*var 2))*(var 0 - (var 3*var 2)) + (2*(var 0 - (var 3*var 2))*(var 3 - var 1)*var 2)
      + ((var 3 - var 1)*(var 3 - var 1)*(var 2*var 2))) rfl

theorem energy_envelope (x y z : Int) :
    2*(sq (x - y) + sq (y - z)) - sq (x - z) = sq (x - (2*y) + z) :=
  poly_eq_of_norm (values [x, y, z])
    (2*((var 0 - var 1)*(var 0 - var 1) + ((var 1 - var 2)*(var 1 - var 2))) - ((var 0 - var 2)*(var 0 -
      var 2)))
    ((var 0 - (2*var 1) + var 2)*(var 0 - (2*var 1) + var 2)) rfl

theorem opposite_scale_errors (x s d c : Int) :
    sq (x - ((s + d)*c)) + sq (x - ((s - d)*c)) = 2*sq (x - (s*c)) + (2*sq (d*c)) :=
  poly_eq_of_norm (values [x, s, d, c])
    ((var 0 - ((var 1 + var 2)*var 3))*(var 0 - ((var 1 + var 2)*var 3)) + ((var 0 - ((var 1 - var
      2)*var 3))*(var 0 - ((var 1 - var 2)*var 3))))
    (2*((var 0 - (var 1*var 3))*(var 0 - (var 1*var 3))) + (2*(var 2*var 3*(var 2*var 3)))) rfl

theorem scale_code_cross (s d c e : Int) :
    (s + d)*(c + e) - (s*c) = s*e + (d*c) + (d*e) :=
  poly_eq_of_norm (values [s, d, c, e])
    ((var 0 + var 1)*(var 2 + var 3) - (var 0*var 2))
    (var 0*var 3 + (var 1*var 2) + (var 1*var 3)) rfl

theorem shared_scale_shift (x t c s : Int) :
    (x - (t*c))*c - ((x - (s*c))*c) = (s - t)*sq c :=
  poly_eq_of_norm (values [x, t, c, s])
    ((var 0 - (var 1*var 2))*var 2 - ((var 0 - (var 3*var 2))*var 2))
    ((var 3 - var 1)*(var 2*var 2)) rfl

theorem nested_energy_bound (x y z : Int) :
    sq (x-z) ≤ 2*(sq (x-y)+sq (y-z)) := by
  apply ile_of_sub_nonneg
  rw [energy_envelope]
  exact isq_nonneg_af _

end ExactCert9.Precision
