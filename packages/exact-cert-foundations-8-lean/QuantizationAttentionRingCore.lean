-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Channel scaling, curvature, compressed attention and causal scheduling

Shared integer and polynomial certificates adapted from NetworkFlowMatchingOrderCore
in exact-cert-foundations-7-lean.
-/

namespace ExactCert8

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

end ExactCert8

namespace ExactCert8.Attention

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {I J K : Type}

/-! ## SmoothQuant and channel maxima

A scaled activation row u represents x/s in units of 1/d. A weight
column w becomes s*w. The channel and output indices are arbitrary. -/

def scaled (s w : I → Int) (i : I) := s i * w i

def Smooth (d : Int) (x u s : I → Int) := ∀ i, u i*s i = d*x i

theorem smooth_lane {d x u s : Int} (h : u*s = d*x) (w : Int) :
    u*(s*w) = d*(x*w) := by
  rw [← imul_assoc, h, imul_assoc]

theorem smooth_dot (is : List I) {d : Int} {x u s : I → Int} (h : Smooth d x u s)
    (w : I → Int) : dot is u (scaled s w) = d * dot is x w := by
  unfold dot
  rw [← total_scale]
  exact total_congr is (fun i => smooth_lane (h i) (w i))

theorem smooth_matrix (is : List I) (d : Int) (x u : J → I → Int) (s : I → Int)
    (w : I → K → Int) (h : ∀ j, Smooth d (x j) (u j) s) (j : J) (k : K) :
    total is (fun i => u j i * (s i * w i k)) =
    d * total is (fun i => x j i * w i k) :=
  smooth_dot is (h j) (fun i => w i k)

theorem successive_scalings {d e : Int} {x u v s t : I → Int}
    (h : Smooth d x u s) (k : Smooth e u v t) : Smooth (e*d) x v (scaled t s) := by
  intro i
  unfold scaled
  rw [← imul_assoc, k i, imul_assoc, h i, imul_assoc]

theorem smooth_unique {d : Int} {x u v s : I → Int} (h : Smooth d x u s)
    (k : Smooth d x v s) (i : I) (hi : s i ≠ 0) : u i = v i := by
  apply imul_cancel_ne_zero_af hi
  rw [imul_comm, h i, imul_comm (s i) (v i), k i]

theorem smooth_sum {d : Int} {x y u v s : I → Int} (h : Smooth d x u s)
    (k : Smooth d y v s) : Smooth d (fun i => x i+y i) (fun i => u i+v i) s := by
  intro i
  rw [iadd_mul, h i, k i, imul_add]

theorem smooth_transfer {d : Int} {x u s : I → Int} (h : Smooth d x u s)
    (z : I → Int) : Smooth d (scaled z x) (scaled z u) s := by
  intro i
  unfold scaled
  rw [imul_assoc, h i, ← imul_assoc, imul_comm (z i), imul_assoc]

theorem smooth_reverse {d : Int} {x u s : I → Int} (h : Smooth d x u s)
    (i : I) : x i*d = s i*u i := by
  rw [imul_comm, ← h i, imul_comm]

def Peak (v : I → Int) (m : Int) := (∀ i, v i ≤ m) ∧ ∃ i, v i = m

theorem peak_unique {v : I → Int} {m n : Int} (h : Peak v m) (k : Peak v n) : m = n := by
  rcases h.2 with ⟨i, rfl⟩
  rcases k.2 with ⟨j, rfl⟩
  exact ile_antisymm (k.1 i) (h.1 j)

theorem peak_scale {v : I → Int} {m s : Int} (h : Peak v m) (hs : 0 ≤ s) :
    Peak (fun i => s*v i) (s*m) := by
  rcases h.2 with ⟨i, hi⟩
  exact ⟨fun j => imul_le_left hs (h.1 j), i, congrArg (s*·) hi⟩

theorem peak_transport {v w : I → Int} {m : Int} (h : Peak v m) (hw : ∀ i, v i = w i) :
    Peak w m := by
  rcases h.2 with ⟨i, hi⟩
  exact ⟨fun j => (hw j) ▸ h.1 j, i, (hw i).symm.trans hi⟩

theorem rescaled_maximum {v w : I → Int} {m n s : Int}
    (hv : Peak v m) (hw : Peak w n) (hs : 0 ≤ s) (h : ∀ i, s*w i = v i) : s*n = m :=
  peak_unique (peak_transport (peak_scale hw hs) h) hv

theorem channel_balance {x w s : Int} (hs : s ≠ 0) {u : Int} (h : s*u = x) :
    u = s*w ↔ s*s*w = x := by
  constructor
  · intro e
    rw [imul_assoc, ← e, h]
  · intro e
    apply imul_cancel_ne_zero_af hs
    rw [h, ← imul_assoc, e]

theorem balance_peaks {v z : I → Int} {s x u w : Int}
    (hv : Peak v x) (hz : Peak z u) (hs : 0 < s) (h : ∀ i, s*z i = v i) :
    u = s*w ↔ s*s*w = x :=
  channel_balance (pos_ne hs) (rescaled_maximum hv hz (pos_nonneg hs) h)

theorem balanced_product {x w s : Int} (h : s*s*w = x) : sq (s*w) = x*w := by
  rw [← h, sq, imul_four_swap, imul_assoc (s*s)]

theorem rational_balance {x w p q : Int} (h : p*p*w = q*q*x) :
    (p*w)*p = (q*x)*q := by
  rw [imul_comm (p*w) p, ← imul_assoc, h, imul_comm (q*x) q, ← imul_assoc]

theorem uniform_range {u v x y s : Int} (hx : s*u = x) (hy : s*v = y) :
    u*y = x*v := by
  rw [← hx, ← hy, ← imul_assoc, imul_comm u s, imul_assoc]

theorem uniform_outlier {u v s k : Int} (hs : s ≠ 0) (h : s*u = k*(s*v)) : u = k*v := by
  apply imul_cancel_ne_zero_af hs
  rw [h, ← imul_assoc, imul_comm k s, imul_assoc]

theorem uniform_cannot_compress {u v s k : Int} (hs : s ≠ 0) (h : s*u = k*(s*v)) :
    ¬ u < k*v := by
  rw [uniform_outlier hs h]
  exact fun ht => exclude_le ht (ile_refl_af _)

/-- A row (128,4) keeps its 32:1 range at common scale 2.
Independent scales 8 and 2 give (16,2) at unchanged dot product. -/
theorem outlier_contrast :
    Smooth 1 (fun i : Bool => if i then 128 else 4)
      (fun i => if i then 64 else 2) (fun _ => 2) ∧
    Smooth 1 (fun i : Bool => if i then 128 else 4)
      (fun i => if i then 16 else 2) (fun i => if i then 8 else 2) ∧
    (128 : Int) = 32*4 ∧ (64 : Int) = 32*2 ∧ (16 : Int) < 32*2 := by
  refine ⟨?_, ?_, by decide⟩ <;> intro i <;> cases i <;> rfl

theorem zero_channel_obstruction {x d : Int} (hd : d ≠ 0) (hx : x ≠ 0) (u : Int) :
    u*0 ≠ d*x := by
  intro h
  rw [imul_zero] at h
  exact hx (imul_cancel_ne_zero_af hd (h.symm.trans (imul_zero _).symm))

theorem balance_gap (s x w : Int) :
    sq (x-s*s*w) = (sq x)+(sq (s*s*w))-2*s*s*x*w :=
  poly_eq_of_norm (values [s, x, w])
    (((var 1-var 0*var 0*var 2)*(var 1-var 0*var 0*var 2)))
    ((var 1*var 1)+((var 0*var 0*var 2)*(var 0*var 0*var 2))-2*var 0*var 0*var 1*var 2) rfl

theorem balanced_norm_defect (u s w : Int) :
    (sq u)+(sq (s*w))-2*(s*u)*w = sq (u-s*w) :=
  poly_eq_of_norm (values [u, s, w])
    ((var 0*var 0)+((var 1*var 2)*(var 1*var 2))-2*(var 1*var 0)*var 2)
    (((var 0-var 1*var 2)*(var 0-var 1*var 2))) rfl

theorem two_scale_comparison (s t w : Int) :
    s*s*w-t*t*w = (s-t)*((s+t)*w) :=
  poly_eq_of_norm (values [s, t, w])
    (var 0*var 0*var 2-var 1*var 1*var 2)
    ((var 0-var 1)*((var 0+var 1)*var 2)) rfl

theorem scale_mismatch (s t w x : Int) :
    x*(t*w)-s*(x*w) = (t-s)*x*w :=
  poly_eq_of_norm (values [s, t, w, x])
    (var 3*(var 1*var 2)-var 0*(var 3*var 2))
    ((var 1-var 0)*var 3*var 2) rfl

theorem pairwise_drift (u v s t a b : Int) :
    (u+v)*(s*a+t*b)-(u*s*a+v*t*b) = u*t*b+v*s*a :=
  poly_eq_of_norm (values [u, v, s, t, a, b])
    ((var 0+var 1)*(var 2*var 4+var 3*var 5)-(var 0*var 2*var 4+var 1*var 3*var 5))
    (var 0*var 3*var 5+var 1*var 2*var 4) rfl

theorem balanced_norm_lower (u s w : Int) : 2*(s*u)*w ≤ sq u+sq (s*w) := by
  apply ile_of_sub_nonneg
  rw [balanced_norm_defect]
  exact isq_nonneg_af _

theorem balance_strict {s t w : Int} (ht : 0 ≤ t) (hs : 0 < s) (hw : 0 < w) (h : t < s) :
    t*t*w < s*s*w := by
  apply lt_of_gap
  rw [two_scale_comparison]
  exact imul_pos_af (gap_pos h) (imul_pos_af (ilt_add_pos_nonneg hs ht) hw)

theorem balance_unique {s t w : Int} (ht : 0 < t) (hs : 0 < s) (hw : 0 < w)
    (h : s*s*w = t*t*w) : s = t := by
  apply imul_cancel_ne_zero_af (pos_ne (imul_pos_af (ilt_add_pos_nonneg hs (pos_nonneg ht)) hw))
  apply isub_eq_zero_iff.mp
  rw [← imul_sub, imul_comm, ← two_scale_comparison, h, isub_self]

/-! ## Activation-aware rounding

The nonnegative grid has L intervals. Round L*z/peak to nearest,
breaking midpoint ties upward. Residuals carry the common factor L.
Scaling only the first weight by s divides its activation by s. For
independent test rows (4,0) and (0,1), loss carries an extra s². -/

def code (l m z : Nat) := (2*l*z + m) / (2*m)
def residual (l m z : Nat) := Int.ofNat (m * code l m z) - Int.ofNat (l*z)
def grid (s w v : Nat) := max (s*w) v
def salient (l s w v : Nat) := residual l (grid s w v) (s*w)
def other (l s w v : Nat) := residual l (grid s w v) v

def loss (l s w v : Nat) :=
  16*sq (salient l s w v) + sq (Int.ofNat s)*sq (other l s w v)

def Better (l w v s t : Nat) :=
  loss l s w v * sq (Int.ofNat t) < loss l t w v * sq (Int.ofNat s)

theorem awq_tradeoff :
    sq (salient 7 2 2 3) < 4*sq (salient 7 1 2 3) ∧
    sq (other 7 1 2 3) < sq (other 7 2 2 3) := by decide

theorem awq_codes :
    grid 1 2 3 = 3 ∧ grid 2 2 3 = 4 ∧ code 7 3 2 = 5 ∧ code 7 4 3 = 5 := by decide

theorem awq_net_improvement : Better 7 2 3 2 1 := by unfold Better; decide

theorem awq_net_regression :
    sq (other 3 2 1 1) > sq (other 3 1 1 1) ∧ Better 3 1 1 1 2 := by
  unfold Better
  decide

/-! With activation ratio four, α = 0, 1/2, 1 gives s = 1, 2, 4. -/

theorem left_endpoint_best : Better 3 1 1 1 2 ∧ Better 3 1 1 1 4 := by
  unfold Better
  decide

theorem right_endpoint_best : Better 3 1 4 4 1 ∧ Better 3 1 4 4 2 := by
  unfold Better
  decide

theorem interior_best : Better 3 1 2 2 1 ∧ Better 3 1 2 2 4 := by
  unfold Better
  decide

theorem no_universal_interior :
    ¬ ∀ w v : Nat, loss 3 2 w v ≤ 4*loss 3 1 w v := by
  intro h
  exact exclude_le (by decide : 4*loss 3 1 1 1 < loss 3 2 1 1) (h 1 1)

theorem no_universal_saliency :
    ¬ ∀ w v : Nat, sq (other 7 2 w v) ≤ sq (other 7 1 w v) :=
  fun h => exclude_le awq_tradeoff.2 (h 2 3)

theorem rounding_cross_term (l m z : Nat) :
    residual l m z + Int.ofNat (l*z) = Int.ofNat (m*code l m z) := by
  unfold residual
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

def distort (x y s a b : Int) := x*a+s*y*b

theorem salient_residual (x s w a : Int) :
    x*(s*w+a)-s*(x*w) = x*a :=
  poly_eq_of_norm (values [x, s, w, a])
    (var 0*(var 1*var 2+var 3)-var 1*(var 0*var 2))
    (var 0*var 3) rfl

theorem awq_pair_error (x y s w v a b : Int) :
    x*(s*w+a)+s*y*(v+b)-s*(x*w+y*v) = distort x y s a b :=
  poly_eq_of_norm (values [x, y, s, w, v, a, b])
    (var 0*(var 2*var 3+var 5)+var 2*var 1*(var 4+var 6)-var 2*(var 0*var 3+var 1*var 4))
    ((var 0*var 5+var 2*var 1*var 6)) rfl

theorem correlated_loss (x y s a b : Int) :
    sq (distort x y s a b) = (sq (x*a))+(sq (s*y*b))+2*s*x*y*a*b :=
  poly_eq_of_norm (values [x, y, s, a, b])
    (((var 0*var 3+var 2*var 1*var 4)*(var 0*var 3+var 2*var 1*var 4)))
    (((var 0*var 3)*(var 0*var 3))+((var 2*var 1*var 4)*(var 2*var 1*var 4))+2*var 2*var 0*var 1*var 3*var
    4) rfl

theorem decorrelated_loss (x y s a b : Int) :
    (sq (distort x y s a b))+(sq (distort x (-y) s a b)) = 2*((sq (x*a))+(sq (s*y*b))) :=
  poly_eq_of_norm (values [x, y, s, a, b])
    (((var 0*var 3+var 2*var 1*var 4)*(var 0*var 3+var 2*var 1*var 4))+((var 0*var 3+var 2*(-var 1)*var
    4)*(var 0*var 3+var 2*(-var 1)*var 4)))
    (2*(((var 0*var 3)*(var 0*var 3))+((var 2*var 1*var 4)*(var 2*var 1*var 4)))) rfl

theorem awq_orthogonal_rows (s a b : Int) :
    (sq (distort 4 0 s a b))+(sq (distort 0 1 s a b)) = 16*(sq a)+(sq s)*(sq b) :=
  poly_eq_of_norm (values [s, a, b])
    (((4*var 1+var 0*0*var 2)*(4*var 1+var 0*0*var 2))+((0*var 1+var 0*1*var 2)*(0*var 1+var 0*1*var 2)))
    (16*(var 1*var 1)+(var 0*var 0)*(var 2*var 2)) rfl

theorem saliency_gain (s t x a : Int) :
    (sq t)*(sq (x*a))-(sq s)*(sq (x*a)) = (t-s)*(t+s)*(sq (x*a)) :=
  poly_eq_of_norm (values [s, t, x, a])
    ((var 1*var 1)*((var 2*var 3)*(var 2*var 3))-(var 0*var 0)*((var 2*var 3)*(var 2*var 3)))
    ((var 1-var 0)*(var 1+var 0)*((var 2*var 3)*(var 2*var 3))) rfl

theorem saliency_tradeoff (s a b c f : Int) :
    (sq s)*((sq a)+(sq b))-((sq c)+(sq (s*f))) = (s*a-c)*(s*a+c)-(sq s)*(f-b)*(f+b) :=
  poly_eq_of_norm (values [s, a, b, c, f])
    ((var 0*var 0)*((var 1*var 1)+(var 2*var 2))-((var 3*var 3)+((var 0*var 4)*(var 0*var 4))))
    ((var 0*var 1-var 3)*(var 0*var 1+var 3)-(var 0*var 0)*(var 4-var 2)*(var 4+var 2)) rfl

theorem round_up_gap (m a : Int) :
    (sq (a+m))-(sq a) = m*(m+2*a) :=
  poly_eq_of_norm (values [m, a])
    (((var 1+var 0)*(var 1+var 0))-(var 1*var 1))
    (var 0*(var 0+2*var 1)) rfl

theorem round_down_gap (m a : Int) :
    (sq (a-m))-(sq a) = m*(m-2*a) :=
  poly_eq_of_norm (values [m, a])
    (((var 1-var 0)*(var 1-var 0))-(var 1*var 1))
    (var 0*(var 0-2*var 1)) rfl

theorem neighbor_difference (z l m i : Int) :
    (sq (m*(i+1)-l*z))-(sq (m*i-l*z)) = m*(m*(2*i+1)-2*l*z) :=
  poly_eq_of_norm (values [z, l, m, i])
    (((var 2*(var 3+1)-var 1*var 0)*(var 2*(var 3+1)-var 1*var 0))-((var 2*var 3-var 1*var 0)*(var 2*var
    3-var 1*var 0)))
    (var 2*(var 2*(2*var 3+1)-2*var 1*var 0)) rfl

theorem interference_sign (x y a b : Int) :
    (sq (x*a+y*b))-(sq (x*a-y*b)) = 4*x*y*a*b :=
  poly_eq_of_norm (values [x, y, a, b])
    (((var 0*var 2+var 1*var 3)*(var 0*var 2+var 1*var 3))-((var 0*var 2-var 1*var 3)*(var 0*var 2-var 1*var
    3)))
    (4*var 0*var 1*var 2*var 3) rfl

theorem grid_local_minimum {a m : Int} (hm : 0 ≤ m) (lo : 0 ≤ m+2*a) (hi : 2*a ≤ m) :
    sq a ≤ sq (a+m) ∧ sq a ≤ sq (a-m) := by
  constructor
  · apply ile_of_sub_nonneg
    rw [round_up_gap]
    exact imul_nonneg_af hm lo
  · apply ile_of_sub_nonneg
    rw [round_down_gap]
    exact imul_nonneg_af hm (isub_nonneg_of_le hi)

theorem midpoint_tie (z l m i : Int) (h : m*(2*i+1) = 2*l*z) :
    sq (m*(i+1)-l*z) = sq (m*i-l*z) := by
  apply isub_eq_zero_iff.mp
  rw [neighbor_difference, h, isub_self, imul_zero]

theorem awq_rows (l s w v : Nat) :
    sq (distort 4 0 (Int.ofNat s) (salient l s w v) (other l s w v)) +
    sq (distort 0 1 (Int.ofNat s) (salient l s w v) (other l s w v)) = loss l s w v :=
  awq_orthogonal_rows _ _ _

/-! ## Curvature and elimination

Write the symmetric Hessian as rows (a,b,c), (b,e,f), (c,f,g).
The Schur numerator pivot*z-x*y has denominator pivot. This convention
also works on the inverse Hessian after deleting a quantized column. -/

def det (a b e : Int) := a*e-b*b

def schur (a x y z : Int) := a*z-x*y

def coB (b c f g : Int) := c*f-b*g

def coC (b c e f : Int) := b*f-c*e

def volume (a b c e f g : Int) := a*(det e f g)+b*(coB b c f g)+c*(coC b c e f)

def quad (a b e x y : Int) := a*x*x+2*b*x*y+e*y*y

def form (a b c e f g x y z : Int) := (quad a b e x y)+2*c*x*z+2*f*y*z+g*z*z

theorem gram_curvature (u v r t x y : Int) :
    quad (u*u+r*r) (u*v+r*t) (v*v+t*t) x y = (sq (u*x+v*y))+(sq (r*x+t*y)) :=
  poly_eq_of_norm (values [u, v, r, t, x, y])
    (((var 0*var 0+var 2*var 2)*var 4*var 4+2*(var 0*var 1+var 2*var 3)*var 4*var 5+(var 1*var 1+var 3*var
    3)*var 5*var 5))
    (((var 0*var 4+var 1*var 5)*(var 0*var 4+var 1*var 5))+((var 2*var 4+var 3*var 5)*(var 2*var 4+var 3*var
    5))) rfl

theorem gram_determinant (u v r t : Int) :
    det (u*u+r*r) (u*v+r*t) (v*v+t*t) = sq (u*t-r*v) :=
  poly_eq_of_norm (values [u, v, r, t])
    (((var 0*var 0+var 2*var 2)*(var 1*var 1+var 3*var 3)-(var 0*var 1+var 2*var 3)*(var 0*var 1+var 2*var
    3)))
    (((var 0*var 3-var 2*var 1)*(var 0*var 3-var 2*var 1))) rfl

theorem gram_append (a b e u v : Int) :
    det (a+u*u) (b+u*v) (e+v*v) = (det a b e)+(quad e (-b) a u v) :=
  poly_eq_of_norm (values [a, b, e, u, v])
    (((var 0+var 3*var 3)*(var 2+var 4*var 4)-(var 1+var 3*var 4)*(var 1+var 3*var 4)))
    ((var 0*var 2-var 1*var 1)+(var 2*var 3*var 3+2*(-var 1)*var 3*var 4+var 0*var 4*var 4)) rfl

theorem inverse_diagonal (a b e : Int) :
    a*e+b*(-b) = det a b e :=
  poly_eq_of_norm (values [a, b, e])
    (var 0*var 2+var 1*(-var 1))
    ((var 0*var 2-var 1*var 1)) rfl

theorem inverse_off_diagonal (a b : Int) :
    a*(-b)+b*a = 0 :=
  poly_eq_of_norm (values [a, b])
    (var 0*(-var 1)+var 1*var 0)
    (0) rfl

theorem inverse_involution (a b e : Int) :
    det e (-b) a = det a b e :=
  poly_eq_of_norm (values [a, b, e])
    ((var 2*var 0-(-var 1)*(-var 1)))
    ((var 0*var 2-var 1*var 1)) rfl

theorem cholesky_two (p q r x y : Int) :
    quad (p*p) (p*q) (q*q+r*r) x y = (sq (p*x+q*y))+(sq (r*y)) :=
  poly_eq_of_norm (values [p, q, r, x, y])
    (((var 0*var 0)*var 3*var 3+2*(var 0*var 1)*var 3*var 4+(var 1*var 1+var 2*var 2)*var 4*var 4))
    (((var 0*var 3+var 1*var 4)*(var 0*var 3+var 1*var 4))+((var 2*var 4)*(var 2*var 4))) rfl

theorem cholesky_two_det (p q r : Int) :
    det (p*p) (p*q) (q*q+r*r) = sq (p*r) :=
  poly_eq_of_norm (values [p, q, r])
    (((var 0*var 0)*(var 1*var 1+var 2*var 2)-(var 0*var 1)*(var 0*var 1)))
    (((var 0*var 2)*(var 0*var 2))) rfl

theorem cholesky_three (p q r s t u x y z : Int) :
    form (p*p) (p*q) (p*s) (q*q+r*r) (q*s+r*t) (s*s+t*t+u*u) x y z =
      (sq (p*x+q*y+s*z))+(sq (r*y+t*z))+(sq (u*z)) :=
  poly_eq_of_norm (values [p, q, r, s, t, u, x, y, z])
    ((((var 0*var 0)*var 6*var 6+2*(var 0*var 1)*var 6*var 7+(var 1*var 1+var 2*var 2)*var 7*var 7)+2*(var
    0*var 3)*var 6*var 8+2*(var 1*var 3+var 2*var 4)*var 7*var 8+(var 3*var 3+var 4*var 4+var 5*var 5)*var
    8*var 8))
    (((var 0*var 6+var 1*var 7+var 3*var 8)*(var 0*var 6+var 1*var 7+var 3*var 8))+((var 2*var 7+var 4*var
    8)*(var 2*var 7+var 4*var 8))+((var 5*var 8)*(var 5*var 8))) rfl

theorem cholesky_trailing_cross (p q r s t : Int) :
    schur (p*p) (p*q) (p*s) (q*s+r*t) = p*p*r*t :=
  poly_eq_of_norm (values [p, q, r, s, t])
    (((var 0*var 0)*(var 1*var 3+var 2*var 4)-(var 0*var 1)*(var 0*var 3)))
    (var 0*var 0*var 2*var 4) rfl

theorem cholesky_trailing_square (p s t u : Int) :
    det (p*p) (p*s) (s*s+t*t+u*u) = p*p*(t*t+u*u) :=
  poly_eq_of_norm (values [p, s, t, u])
    (((var 0*var 0)*(var 1*var 1+var 2*var 2+var 3*var 3)-(var 0*var 1)*(var 0*var 1)))
    (var 0*var 0*(var 2*var 2+var 3*var 3)) rfl

theorem cholesky_volume (p q r s t u : Int) :
    volume (p*p) (p*q) (p*s) (q*q+r*r) (q*s+r*t) (s*s+t*t+u*u) = sq (p*r*u) :=
  poly_eq_of_norm (values [p, q, r, s, t, u])
    (((var 0*var 0)*((var 1*var 1+var 2*var 2)*(var 3*var 3+var 4*var 4+var 5*var 5)-(var 1*var 3+var 2*var
    4)*(var 1*var 3+var 2*var 4))+(var 0*var 1)*((var 0*var 3)*(var 1*var 3+var 2*var 4)-(var 0*var
    1)*(var 3*var 3+var 4*var 4+var 5*var 5))+(var 0*var 3)*((var 0*var 1)*(var 1*var 3+var 2*var 4)-(var
    0*var 3)*(var 1*var 1+var 2*var 2))))
    (((var 0*var 2*var 5)*(var 0*var 2*var 5))) rfl

theorem schur_first_column (p x : Int) :
    schur p x p x = 0 :=
  poly_eq_of_norm (values [p, x])
    ((var 0*var 1-var 1*var 0))
    (0) rfl

theorem schur_symmetry (p x y z : Int) :
    schur p x y z = schur p y x z :=
  poly_eq_of_norm (values [p, x, y, z])
    ((var 0*var 3-var 1*var 2))
    ((var 0*var 3-var 2*var 1)) rfl

theorem schur_den_scale (p x y z k : Int) :
    schur (k*p) (k*x) (k*y) (k*z) = (sq k)*(schur p x y z) :=
  poly_eq_of_norm (values [p, x, y, z, k])
    (((var 4*var 0)*(var 4*var 3)-(var 4*var 1)*(var 4*var 2)))
    ((var 4*var 4)*(var 0*var 3-var 1*var 2)) rfl

theorem schur_lift (p x y z r t : Int) :
    schur p (x+p*r) (y+p*t) (z+r*y+t*x+p*r*t) = schur p x y z :=
  poly_eq_of_norm (values [p, x, y, z, r, t])
    ((var 0*(var 3+var 4*var 2+var 5*var 1+var 0*var 4*var 5)-(var 1+var 0*var 4)*(var 2+var 0*var 5)))
    ((var 0*var 3-var 1*var 2)) rfl

theorem schur_composition (a b c e f g : Int) :
    det (det a b e) (schur a b c f) (det a c g) = a*(volume a b c e f g) :=
  poly_eq_of_norm (values [a, b, c, e, f, g])
    (((var 0*var 3-var 1*var 1)*(var 0*var 5-var 2*var 2)-(var 0*var 4-var 1*var 2)*(var 0*var 4-var 1*var
    2)))
    (var 0*(var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var
    3))) rfl

theorem schur_completion (a b e x y : Int) :
    a*(quad a b e x y) = (sq (a*x+b*y))+(det a b e)*(sq y) :=
  poly_eq_of_norm (values [a, b, e, x, y])
    (var 0*(var 0*var 3*var 3+2*var 1*var 3*var 4+var 2*var 4*var 4))
    (((var 0*var 3+var 1*var 4)*(var 0*var 3+var 1*var 4))+(var 0*var 2-var 1*var 1)*(var 4*var 4)) rfl

theorem schur_three_completion (a b c e f g x y z : Int) :
    a*(form a b c e f g x y z) =
      (sq (a*x+b*y+c*z))+(quad (det a b e) (schur a b c f) (det a c g) y z) :=
  poly_eq_of_norm (values [a, b, c, e, f, g, x, y, z])
    (var 0*((var 0*var 6*var 6+2*var 1*var 6*var 7+var 3*var 7*var 7)+2*var 2*var 6*var 8+2*var 4*var 7*var
    8+var 5*var 8*var 8))
    (((var 0*var 6+var 1*var 7+var 2*var 8)*(var 0*var 6+var 1*var 7+var 2*var 8))+((var 0*var 3-var 1*var
    1)*var 7*var 7+2*(var 0*var 4-var 1*var 2)*var 7*var 8+(var 0*var 5-var 2*var 2)*var 8*var 8)) rfl

theorem rank_one_entry (p x y z : Int) :
    p*z-(schur p x y z) = x*y :=
  poly_eq_of_norm (values [p, x, y, z])
    (var 0*var 3-(var 0*var 3-var 1*var 2))
    (var 1*var 2) rfl

theorem rank_one_minor (p x y z w : Int) :
    (p*z-(schur p x y z))*(p*w-(schur p y x w)) = (sq x)*(sq y) :=
  poly_eq_of_norm (values [p, x, y, z, w])
    ((var 0*var 3-(var 0*var 3-var 1*var 2))*(var 0*var 4-(var 0*var 4-var 2*var 1)))
    ((var 1*var 1)*(var 2*var 2)) rfl

theorem adjugate_second_row (b c e f g : Int) :
    b*(det e f g)+e*(coB b c f g)+f*(coC b c e f) = 0 :=
  poly_eq_of_norm (values [b, c, e, f, g])
    (var 0*(var 2*var 4-var 3*var 3)+var 2*(var 1*var 3-var 0*var 4)+var 3*(var 0*var 3-var 1*var 2))
    (0) rfl

theorem adjugate_third_row (b c e f g : Int) :
    c*(det e f g)+f*(coB b c f g)+g*(coC b c e f) = 0 :=
  poly_eq_of_norm (values [b, c, e, f, g])
    (var 1*(var 2*var 4-var 3*var 3)+var 3*(var 1*var 3-var 0*var 4)+var 4*(var 0*var 3-var 1*var 2))
    (0) rfl

theorem inverse_schur_diagonal (a b c e f g : Int) :
    det (det e f g) (coB b c f g) (det a c g) = g*(volume a b c e f g) :=
  poly_eq_of_norm (values [a, b, c, e, f, g])
    (((var 3*var 5-var 4*var 4)*(var 0*var 5-var 2*var 2)-(var 2*var 4-var 1*var 5)*(var 2*var 4-var 1*var
    5)))
    (var 5*(var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var
    3))) rfl

theorem inverse_schur_cross (a b c e f g : Int) :
    schur (det e f g) (coB b c f g) (coC b c e f) (b*c-a*f) = -f*(volume a b c e f g) :=
  poly_eq_of_norm (values [a, b, c, e, f, g])
    (((var 3*var 5-var 4*var 4)*(var 1*var 2-var 0*var 4)-(var 2*var 4-var 1*var 5)*(var 1*var 4-var 2*var
    3)))
    (-var 4*(var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var
    3))) rfl

theorem elimination_order (a b c e f g : Int) :
    volume a b c e f g = volume e b f a c g :=
  poly_eq_of_norm (values [a, b, c, e, f, g])
    ((var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var 3)))
    ((var 3*(var 0*var 5-var 2*var 2)+var 1*(var 4*var 2-var 1*var 5)+var 4*(var 1*var 2-var 4*var 0))) rfl

theorem elimination_reflection (a b c e f g : Int) :
    volume a b c e f g = volume a c b g f e :=
  poly_eq_of_norm (values [a, b, c, e, f, g])
    ((var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var 3)))
    ((var 0*(var 5*var 3-var 4*var 4)+var 2*(var 1*var 4-var 2*var 3)+var 1*(var 2*var 4-var 1*var 5))) rfl

theorem rank_one_energy (a b e x y u v : Int) :
    quad (a-u*u) (b-u*v) (e-v*v) x y = (quad a b e x y)-(sq (u*x+v*y)) :=
  poly_eq_of_norm (values [a, b, e, x, y, u, v])
    (((var 0-var 5*var 5)*var 3*var 3+2*(var 1-var 5*var 6)*var 3*var 4+(var 2-var 6*var 6)*var 4*var 4))
    ((var 0*var 3*var 3+2*var 1*var 3*var 4+var 2*var 4*var 4)-((var 5*var 3+var 6*var 4)*(var 5*var 3+var
    6*var 4))) rfl

theorem rank_one_determinant (a b e u v : Int) :
    det (a-u*u) (b-u*v) (e-v*v) = (det a b e)-(quad e (-b) a u v) :=
  poly_eq_of_norm (values [a, b, e, u, v])
    (((var 0-var 3*var 3)*(var 2-var 4*var 4)-(var 1-var 3*var 4)*(var 1-var 3*var 4)))
    ((var 0*var 2-var 1*var 1)-(var 2*var 3*var 3+2*(-var 1)*var 3*var 4+var 0*var 4*var 4)) rfl

theorem gram_nonnegative (u v r t : Int) : 0 ≤ det (u*u+r*r) (u*v+r*t) (v*v+t*t) := by
  rw [gram_determinant]
  exact isq_nonneg_af _

theorem gram_independent {u v r t : Int} (h : u*t ≠ r*v) :
    0 < det (u*u+r*r) (u*v+r*t) (v*v+t*t) := by
  rw [gram_determinant]
  exact isq_pos_of_ne_zero_af (fun e => h (isub_eq_zero_iff.mp e))

theorem curvature_bound {a b e : Int} (h : 0 ≤ det a b e) (x y : Int) :
    sq (a*x+b*y) ≤ a*quad a b e x y := by
  rw [schur_completion]
  have hn := imul_nonneg_af h (isq_nonneg_af y)
  have hk := iadd_le_iadd_af (ile_refl_af (sq (a*x+b*y))) hn
  rw [iadd_zero] at hk
  exact hk

theorem schur_decrease (p x z : Int) : schur p x x z ≤ p*z := by
  apply ile_of_sub_nonneg
  rw [rank_one_entry]
  exact isq_nonneg_af _

theorem schur_strict (p z : Int) {x : Int} (hx : x ≠ 0) : schur p x x z < p*z := by
  apply lt_of_gap
  rw [rank_one_entry]
  exact isq_pos_of_ne_zero_af hx

theorem cholesky_positive {p q r : Int} (hp : 0 < p) (hr : 0 < r) :
    0 < det (p*p) (p*q) (q*q+r*r) := by
  rw [cholesky_two_det]
  exact isq_pos_of_ne_zero_af (pos_ne (imul_pos_af hp hr))

/-! ## Quantization compensation

Let δ = w - ŵ. With an inverse column (P,X,Y), the update numerator
at another coordinate is -δX over P. For the full three-coordinate
system the cofactor column is a common multiple of the inverse column.
Here x,y,z in the quadratic form denote changes to the weights. -/

def shift (r x : Int) := -r*x

def stepB (r b c f g : Int) := (shift r (coB b c f g))

def stepC (r b c e f : Int) := (shift r (coC b c e f))

theorem pivot_landing (p w v : Int) :
    p*w+(shift (w-v) p) = p*v :=
  poly_eq_of_norm (values [p, w, v])
    (var 0*var 1+(-(var 1-var 2)*var 0))
    (var 0*var 2) rfl

theorem compensate_formula (p x w v : Int) :
    p*(shift (w-v) x) = (shift (w-v) p)*x :=
  poly_eq_of_norm (values [p, x, w, v])
    (var 0*(-(var 2-var 3)*var 1))
    ((-(var 2-var 3)*var 0)*var 1) rfl

theorem compensation_rescale (h x w v : Int) :
    shift (w-v) (h*x) = h*(shift (w-v) x) :=
  poly_eq_of_norm (values [h, x, w, v])
    ((-(var 2-var 3)*(var 0*var 1)))
    (var 0*(-(var 2-var 3)*var 1)) rfl

theorem compensation_chain (p x w v u : Int) :
    p*(shift (w-v) x)+p*(shift (v-u) x) = p*(shift (w-u) x) :=
  poly_eq_of_norm (values [p, x, w, v, u])
    (var 0*(-(var 2-var 3)*var 1)+var 0*(-(var 3-var 4)*var 1))
    (var 0*(-(var 2-var 4)*var 1)) rfl

theorem compensation_reversal (w v x : Int) :
    (shift (w-v) x)+(shift (v-w) x) = 0 :=
  poly_eq_of_norm (values [w, v, x])
    ((-(var 0-var 1)*var 2)+(-(var 1-var 0)*var 2))
    (0) rfl

theorem compensate_two (b e r : Int) :
    -b*r*e+e*(shift r (-b)) = 0 :=
  poly_eq_of_norm (values [b, e, r])
    (-var 0*var 2*var 1+var 1*(-var 2*(-var 0)))
    (0) rfl

theorem compensated_energy (a b e r : Int) :
    quad a b e (-r*e) (shift r (-b)) = e*(det a b e)*(sq r) :=
  poly_eq_of_norm (values [a, b, e, r])
    ((var 0*(-var 3*var 2)*(-var 3*var 2)+2*var 1*(-var 3*var 2)*(-var 3*(-var 1))+var 2*(-var 3*(-var
    1))*(-var 3*(-var 1))))
    (var 2*(var 0*var 2-var 1*var 1)*(var 3*var 3)) rfl

theorem compensated_gain (a b e r : Int) :
    (quad a b e (-r*e) 0)-(quad a b e (-r*e) (shift r (-b))) = e*(sq (b*r)) :=
  poly_eq_of_norm (values [a, b, e, r])
    ((var 0*(-var 3*var 2)*(-var 3*var 2)+2*var 1*(-var 3*var 2)*0+var 2*0*0)-(var 0*(-var 3*var 2)*(-var
    3*var 2)+2*var 1*(-var 3*var 2)*(-var 3*(-var 1))+var 2*(-var 3*(-var 1))*(-var 3*(-var 1))))
    (var 2*((var 1*var 3)*(var 1*var 3))) rfl

theorem compensated_perturbation (a b e r t : Int) :
    (quad a b e (-r*e) ((shift r (-b))+t))-(quad a b e (-r*e) (shift r (-b))) = e*(sq t) :=
  poly_eq_of_norm (values [a, b, e, r, t])
    ((var 0*(-var 3*var 2)*(-var 3*var 2)+2*var 1*(-var 3*var 2)*((-var 3*(-var 1))+var 4)+var 2*((-var
    3*(-var 1))+var 4)*((-var 3*(-var 1))+var 4))-(var 0*(-var 3*var 2)*(-var 3*var 2)+2*var 1*(-var 3*var
    2)*(-var 3*(-var 1))+var 2*(-var 3*(-var 1))*(-var 3*(-var 1))))
    (var 2*(var 4*var 4)) rfl

theorem compensate_three_y (b c e f g r : Int) :
    -b*r*(det e f g)+e*(stepB r b c f g)+f*(stepC r b c e f) = 0 :=
  poly_eq_of_norm (values [b, c, e, f, g, r])
    (-var 0*var 5*(var 2*var 4-var 3*var 3)+var 2*((-var 5*(var 1*var 3-var 0*var 4)))+var 3*((-var 5*(var
    0*var 3-var 1*var 2))))
    (0) rfl

theorem compensate_three_z (b c e f g r : Int) :
    -c*r*(det e f g)+f*(stepB r b c f g)+g*(stepC r b c e f) = 0 :=
  poly_eq_of_norm (values [b, c, e, f, g, r])
    (-var 1*var 5*(var 2*var 4-var 3*var 3)+var 3*((-var 5*(var 1*var 3-var 0*var 4)))+var 4*((-var 5*(var
    0*var 3-var 1*var 2))))
    (0) rfl

theorem compensate_three_pivot (a b c e f g r : Int) :
    -a*r*(det e f g)+b*(stepB r b c f g)+c*(stepC r b c e f) = -r*(volume a b c e f g) :=
  poly_eq_of_norm (values [a, b, c, e, f, g, r])
    (-var 0*var 6*(var 3*var 5-var 4*var 4)+var 1*((-var 6*(var 2*var 4-var 1*var 5)))+var 2*((-var 6*(var
    1*var 4-var 2*var 3))))
    (-var 6*(var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var
    3))) rfl

theorem compensate_cross (a b c e f g x y z u v : Int) :
    (form a b c e f g x (y+u) (z+v))-(form a b c e f g x y z) =
      (quad e f g u v)+2*u*(b*x+e*y+f*z)+2*v*(c*x+f*y+g*z) :=
  poly_eq_of_norm (values [a, b, c, e, f, g, x, y, z, u, v])
    (((var 0*var 6*var 6+2*var 1*var 6*(var 7+var 9)+var 3*(var 7+var 9)*(var 7+var 9))+2*var 2*var 6*(var
    8+var 10)+2*var 4*(var 7+var 9)*(var 8+var 10)+var 5*(var 8+var 10)*(var 8+var 10))-((var 0*var 6*var
    6+2*var 1*var 6*var 7+var 3*var 7*var 7)+2*var 2*var 6*var 8+2*var 4*var 7*var 8+var 5*var 8*var 8))
    ((var 3*var 9*var 9+2*var 4*var 9*var 10+var 5*var 10*var 10)+2*var 9*(var 1*var 6+var 3*var 7+var 4*var
    8)+2*var 10*(var 2*var 6+var 4*var 7+var 5*var 8)) rfl

theorem quadratic_gradient (a b c e f g x y z : Int) :
    form a b c e f g x y z = x*(a*x+b*y+c*z)+y*(b*x+e*y+f*z)+z*(c*x+f*y+g*z) :=
  poly_eq_of_norm (values [a, b, c, e, f, g, x, y, z])
    (((var 0*var 6*var 6+2*var 1*var 6*var 7+var 3*var 7*var 7)+2*var 2*var 6*var 8+2*var 4*var 7*var 8+var
    5*var 8*var 8))
    (var 6*(var 0*var 6+var 1*var 7+var 2*var 8)+var 7*(var 1*var 6+var 3*var 7+var 4*var 8)+var 8*(var
    2*var 6+var 4*var 7+var 5*var 8)) rfl

theorem direct_compensation (p x y r : Int) :
    y*(shift r x)-x*(shift r y) = 0 :=
  poly_eq_of_norm (values [p, x, y, r])
    (var 2*(-var 3*var 1)-var 1*(-var 3*var 2))
    (0) rfl

theorem inverse_stationarity (p x y r b e f : Int) :
    b*(shift r p)+e*(shift r x)+f*(shift r y) = -r*(b*p+e*x+f*y) :=
  poly_eq_of_norm (values [p, x, y, r, b, e, f])
    (var 4*(-var 3*var 0)+var 5*(-var 3*var 1)+var 6*(-var 3*var 2))
    (-var 3*(var 4*var 0+var 5*var 1+var 6*var 2)) rfl

theorem inverse_first_component (p x y a b c r : Int) :
    (shift r p)*(a*(shift r p)+b*(shift r x)+c*(shift r y)) = r*r*p*(a*p+b*x+c*y) :=
  poly_eq_of_norm (values [p, x, y, a, b, c, r])
    ((-var 6*var 0)*(var 3*(-var 6*var 0)+var 4*(-var 6*var 1)+var 5*(-var 6*var 2)))
    (var 6*var 6*var 0*(var 3*var 0+var 4*var 1+var 5*var 2)) rfl

theorem sequential_compensation (p x y z u r t : Int) :
    z*(shift r y)+(shift t (schur p x y u)) = (shift (r*z-t*x) y)+p*(shift t u) :=
  poly_eq_of_norm (values [p, x, y, z, u, r, t])
    (var 3*(-var 5*var 2)+(-var 6*(var 0*var 4-var 1*var 2)))
    ((-(var 5*var 3-var 6*var 1)*var 2)+var 0*(-var 6*var 4)) rfl

theorem stationary_difference {a b c e f g x y z : Int}
    (hy : b*x+e*y+f*z = 0) (hz : c*x+f*y+g*z = 0) (u v : Int) :
    form a b c e f g x (y+u) (z+v)-form a b c e f g x y z = quad e f g u v := by
  rw [compensate_cross, hy, hz, imul_zero, imul_zero, iadd_zero, iadd_zero]

theorem compensated_minimum {a b e : Int} (he : 0 ≤ e) (r t : Int) :
    quad a b e (-r*e) (shift r (-b)) ≤ quad a b e (-r*e) (shift r (-b)+t) := by
  apply ile_of_sub_nonneg
  rw [compensated_perturbation]
  exact imul_nonneg_af he (isq_nonneg_af _)

theorem compensated_unique {a b e t : Int} (he : 0 < e) (ht : t ≠ 0) (r : Int) :
    quad a b e (-r*e) (shift r (-b)) < quad a b e (-r*e) (shift r (-b)+t) := by
  apply lt_of_gap
  rw [compensated_perturbation]
  exact imul_pos_af he (isq_pos_of_ne_zero_af ht)

theorem three_update_stationary {p x y b e f : Int} (h : b*p+e*x+f*y = 0) (r : Int) :
    b*shift r p+e*shift r x+f*shift r y = 0 := by
  rw [inverse_stationarity, h, imul_zero]

theorem three_update_invariance {p x y b c e f g : Int}
    (hy : b*p+e*x+f*y = 0) (hz : c*p+f*x+g*y = 0) (a r u v : Int) :
    form a b c e f g (shift r p) (shift r x+u) (shift r y+v) -
    form a b c e f g (shift r p) (shift r x) (shift r y) = quad e f g u v :=
  stationary_difference (three_update_stationary hy r) (three_update_stationary hz r) u v

theorem three_update_energy {p x y a b c e f g k : Int}
    (hx : a*p+b*x+c*y = k) (hy : b*p+e*x+f*y = 0) (hz : c*p+f*x+g*y = 0) (r : Int) :
    form a b c e f g (shift r p) (shift r x) (shift r y) = r*r*p*k := by
  rw [quadratic_gradient, three_update_stationary hy r, three_update_stationary hz r,
      imul_zero, imul_zero, iadd_zero, iadd_zero, inverse_first_component, hx]

theorem cofactor_loss (a b c e f g r : Int) :
    form a b c e f g (shift r (det e f g)) (stepB r b c f g) (stepC r b c e f) =
      r*r*det e f g*volume a b c e f g :=
  three_update_energy (a := a) (x := coB b c f g) (y := coC b c e f)
    rfl (adjugate_second_row b c e f g) (adjugate_third_row b c e f g) r

theorem compensated_three_minimum {p x y b c e f g : Int}
    (hy : b*p+e*x+f*y = 0) (hz : c*p+f*x+g*y = 0)
    (he : 0 < e) (hd : 0 ≤ det e f g) (a r u v : Int) :
    form a b c e f g (shift r p) (shift r x) (shift r y) ≤
    form a b c e f g (shift r p) (shift r x+u) (shift r y+v) := by
  apply ile_of_sub_nonneg
  rw [three_update_invariance hy hz]
  have h := ile_trans_af (isq_nonneg_af _) (curvature_bound hd u v)
  rcases ile_total 0 (quad e f g u v) with k|k
  · exact k
  · have hk := imul_le_left (pos_nonneg he) k
    rw [imul_zero] at hk
    have eq := imul_cancel_ne_zero_af (pos_ne he) ((ile_antisymm hk h).trans (imul_zero _).symm)
    rw [eq]
    exact ile_refl_af _

/-! ## Degenerate calibration and damping -/

theorem singular_rank_one (u v : Int) :
    det (u*u) (u*v) (v*v) = 0 :=
  poly_eq_of_norm (values [u, v])
    (((var 0*var 0)*(var 1*var 1)-(var 0*var 1)*(var 0*var 1)))
    (0) rfl

theorem flat_direction (u v : Int) :
    quad (u*u) (u*v) (v*v) v (-u) = 0 :=
  poly_eq_of_norm (values [u, v])
    (((var 0*var 0)*var 1*var 1+2*(var 0*var 1)*var 1*(-var 0)+(var 1*var 1)*(-var 0)*(-var 0)))
    (0) rfl

theorem damping_volume (a b e l : Int) :
    det (a+l) b (e+l) = (det a b e)+l*(a+e)+l*l :=
  poly_eq_of_norm (values [a, b, e, l])
    (((var 0+var 3)*(var 2+var 3)-var 1*var 1))
    ((var 0*var 2-var 1*var 1)+var 3*(var 0+var 2)+var 3*var 3) rfl

theorem damping_energy (a b e l x y : Int) :
    quad (a+l) b (e+l) x y = (quad a b e x y)+l*((sq x)+(sq y)) :=
  poly_eq_of_norm (values [a, b, e, l, x, y])
    (((var 0+var 3)*var 4*var 4+2*var 1*var 4*var 5+(var 2+var 3)*var 5*var 5))
    ((var 0*var 4*var 4+2*var 1*var 4*var 5+var 2*var 5*var 5)+var 3*((var 4*var 4)+(var 5*var 5))) rfl

theorem damped_rank_one (u v l : Int) :
    det (u*u+l) (u*v) (v*v+l) = l*(u*u+v*v+l) :=
  poly_eq_of_norm (values [u, v, l])
    (((var 0*var 0+var 2)*(var 1*var 1+var 2)-(var 0*var 1)*(var 0*var 1)))
    (var 2*(var 0*var 0+var 1*var 1+var 2)) rfl

theorem ridge_flat_mode (u v l : Int) :
    quad (u*u+l) (u*v) (v*v+l) v (-u) = l*(u*u+v*v) :=
  poly_eq_of_norm (values [u, v, l])
    (((var 0*var 0+var 2)*var 1*var 1+2*(var 0*var 1)*var 1*(-var 0)+(var 1*var 1+var 2)*(-var 0)*(-var 0)))
    (var 2*(var 0*var 0+var 1*var 1)) rfl

theorem ridge_inverse_gap (u v l : Int) :
    (det (u*u+l) (u*v) (v*v+l))-l*(v*v+l) = l*u*u :=
  poly_eq_of_norm (values [u, v, l])
    (((var 0*var 0+var 2)*(var 1*var 1+var 2)-(var 0*var 1)*(var 0*var 1))-var 2*(var 1*var 1+var 2))
    (var 2*var 0*var 0) rfl

theorem damping_three (a b c e f g l : Int) :
    volume (a+l) b c (e+l) f (g+l) =
      (volume a b c e f g)+l*((det a b e)+(det a c g)+(det e f g))+l*l*(a+e+g)+l*l*l :=
  poly_eq_of_norm (values [a, b, c, e, f, g, l])
    (((var 0+var 6)*((var 3+var 6)*(var 5+var 6)-var 4*var 4)+var 1*(var 2*var 4-var 1*(var 5+var 6))+var
    2*(var 1*var 4-var 2*(var 3+var 6))))
    ((var 0*(var 3*var 5-var 4*var 4)+var 1*(var 2*var 4-var 1*var 5)+var 2*(var 1*var 4-var 2*var 3))+var
    6*((var 0*var 3-var 1*var 1)+(var 0*var 5-var 2*var 2)+(var 3*var 5-var 4*var 4))+var 6*var 6*(var
    0+var 3+var 5)+var 6*var 6*var 6) rfl

theorem singular_limit (n : Int) :
    det (n+1) n (n+1) = 2*n+1 :=
  poly_eq_of_norm (values [n])
    (((var 0+1)*(var 0+1)-var 0*var 0))
    (2*var 0+1) rfl

def InverseColumn (a b e d x y : Int) := a*x+b*y = 0 ∧ b*x+e*y = d

theorem zero_pivot_obstruction {d : Int} (hd : d ≠ 0) (x y : Int) :
    ¬ InverseColumn d 0 0 d x y := by
  intro h
  have hz := h.2
  rw [izero_mul, izero_mul, iadd_zero] at hz
  exact hd hz.symm

theorem singular_no_right_inverse {d : Int} (hd : d ≠ 0) (u : Int) :
    ¬ ∃ x y : Int, InverseColumn u u u d x y := by
  rintro ⟨x,y,h,k⟩
  exact hd (k.symm.trans h)

theorem inverse_col_det {a b e d x y : Int} (h : InverseColumn a b e d x y) :
    det a b e * y = a*d := by
  have z : det a b e*y = a*(b*x+e*y)-b*(a*x+b*y) :=
    poly_eq_of_norm (values [a,b,e,x,y])
      ((var 0*var 2-var 1*var 1)*var 4)
      (var 0*(var 1*var 3+var 2*var 4)-var 1*(var 0*var 3+var 1*var 4)) rfl
  rw [z, h.1, h.2, imul_zero, Int.sub_eq_add_neg, show -(0 : Int) = 0 from rfl, iadd_zero]

theorem damped_positive (u v : Int) {l : Int} (hl : 0 < l) :
    0 < det (u*u+l) (u*v) (v*v+l) := by
  rw [damped_rank_one]
  exact imul_pos_af hl (ilt_add_nonneg_pos (ile_add_nonneg (isq_nonneg_af u)
    (isq_nonneg_af v)) hl)

theorem ridge_coercive {l : Int} (hl : 0 < l) {x : Int} (hx : x ≠ 0) (y u v : Int) :
    0 < quad (u*u+l) (u*v) (v*v+l) x y := by
  rw [damping_energy]
  have hg : quad (u*u) (u*v) (v*v) x y = sq (u*x+v*y) :=
    poly_eq_of_norm (values [u,v,x,y])
      (var 0*var 0*var 2*var 2+2*(var 0*var 1)*var 2*var 3+var 1*var 1*var 3*var 3)
      ((var 0*var 2+var 1*var 3)*(var 0*var 2+var 1*var 3)) rfl
  rw [hg]
  exact ilt_add_nonneg_pos (isq_nonneg_af _) (imul_pos_af hl
    (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hx) (isq_nonneg_af _)))

/-! For H = diag(1,1/n), the second inverse entry equals n.
At the limiting zero pivot an inverse cannot exist. -/

theorem inverse_diagonal_column (n : Int) : InverseColumn n 0 1 n 0 n := by
  unfold InverseColumn
  rw [imul_zero, izero_mul, izero_mul, ione_mul, izero_add, izero_add]
  exact ⟨rfl, rfl⟩

theorem inverse_unbounded (k : Int) :
    ∃ n x y : Int, 0 < n ∧ InverseColumn n 0 1 n x y ∧ k < y := by
  rcases ile_total 0 k with h|h
  · exact ⟨k+1, 0, k+1, ilt_add_nonneg_pos h (by decide), inverse_diagonal_column _,
      (ilt_iff_exists_succ _ _).mpr ⟨0,rfl⟩⟩
  · exact ⟨1, 0, 1, by decide, inverse_diagonal_column _, lt_of_gap (ilt_add_pos_nonneg (by decide)
      (by have hk := isub_nonneg_of_le h; rw [Int.sub_eq_add_neg, izero_add] at hk; exact hk))⟩

/-! ## Latent attention

The entries of W are indexed by output lane i and latent coordinate j.
Summation over tokens is a third, independent contraction. This permits
both key absorption and postponing the value projection until after
the weighted reduction. -/

def project (js : List J) (w : I → J → Int) (c : J → Int) (i : I) := dot js (w i) c

def absorb (is : List I) (q : I → Int) (w : I → J → Int) (j : J) :=
  dot is q (fun i => w i j)

theorem sum_swap (is : List I) (js : List J) (v : I → J → Int) :
    total is (fun i => total js (v i)) = total js (fun j => total is (fun i => v i j)) := by
  induction is with
  | nil => exact (total_zero js).symm
  | cons i is ih =>
    rw [total]
    exact (congrArg (total js (v i)+·) ih).trans
      (total_add js (v i) (fun j => total is (fun k => v k j))).symm

theorem dot_scale (is : List I) (x y : I → Int) (s : Int) :
    dot is x (fun i => s*y i) = s * dot is x y := by
  unfold dot
  rw [← total_scale]
  apply total_congr
  intro i
  rw [← imul_assoc, imul_comm (x i), imul_assoc]

theorem dot_sum (is : List I) (x y z : I → Int) :
    dot is x (fun i => y i+z i) = dot is x y + dot is x z := by
  unfold dot
  rw [← total_add]
  exact total_congr is (fun i => imul_add (x i) (y i) (z i))

theorem dot_zero (is : List I) (x : I → Int) : dot is x (fun _ => 0) = 0 :=
  (total_congr is (fun i => imul_zero (x i))).trans (total_zero is)

theorem latent_merge (js : List J) (w : I → J → Int) (c f : J → Int) (i : I) :
    project js w (fun j => c j+f j) i = project js w c i + project js w f i :=
  dot_sum js (w i) c f

theorem query_merge (is : List I) (w : I → J → Int) (q r : I → Int) (j : J) :
    absorb is (fun i => q i+r i) w j = absorb is q w j + absorb is r w j := by
  unfold absorb dot
  rw [← total_add]
  exact total_congr is (fun i => iadd_mul _ _ _)

theorem mla_absorption (is : List I) (js : List J) (q : I → Int) (w : I → J → Int)
    (c : J → Int) : dot js (absorb is q w) c = dot is q (project js w c) := by
  induction is with
  | nil => exact (dot_comm js _ _).trans (dot_zero js c)
  | cons i is ih =>
    change dot js (fun j => q i*w i j + absorb is q w j) c =
      q i*dot js (w i) c + dot is q (project js w c)
    rw [dot_comm js, dot_sum, dot_scale, dot_comm js c (w i), dot_comm js c, ih]

def pool (ks : List K) (a : K → Int) (v : K → J → Int) (j : J) :=
  dot ks a (fun k => v k j)

theorem mla_values (ks : List K) (js : List J) (a : K → Int) (v : K → J → Int)
    (w : I → J → Int) (i : I) :
    pool ks a (fun k => project js w (v k)) i = project js w (pool ks a v) i := by
  unfold pool project
  change dot ks a (fun k => dot js (w i) (v k)) = dot js (w i) (absorb ks a v)
  rw [dot_comm js (w i) (absorb ks a v), mla_absorption]
  unfold dot
  exact total_congr ks (fun k => congrArg (a k*·) (dot_comm js (w i) (v k)))

theorem mla_score_pool (is : List I) (js : List J) (ks : List K) (a : K → Int)
    (v : K → J → Int) (w : I → J → Int) (q : I → Int) :
    dot ks a (fun k => dot is q (project js w (v k))) =
    dot js (absorb is q w) (pool ks a v) := by
  change _ = project js (fun _ : Unit => absorb is q w) (pool ks a v) ()
  rw [← mla_values ks js a v (fun _ : Unit => absorb is q w) ()]
  exact total_congr ks (fun k => congrArg (a k*·) (mla_absorption is js q w (v k)).symm)

theorem low_rank_chain (is : List I) (js : List J) (ks : List K) (q : I → Int)
    (w : I → J → Int) (v : J → K → Int) (c : K → Int) :
    dot ks (absorb js (absorb is q w) v) c = dot is q (project js w (project ks v c)) := by
  rw [mla_absorption, mla_absorption]

theorem latent_kernel (is : List I) (js : List J) (q : I → Int) (w : I → J → Int)
    (c : J → Int) (h : ∀ i, project js w c i = 0) :
    dot js (absorb is q w) c = 0 := by
  rw [mla_absorption]
  exact (total_congr is (fun i => congrArg (q i*·) (h i))).trans (dot_zero is q)

theorem latent_rescale (is : List I) (js : List J) (q : I → Int) (w : I → J → Int)
    (c : J → Int) (s : Int) :
    dot is q (project js w (fun j => s*c j)) = s*dot is q (project js w c) := by
  rw [← mla_absorption, dot_scale, mla_absorption]

theorem latent_delta (is : List I) (js : List J) (q : I → Int) (w : I → J → Int)
    (c f : J → Int) :
    dot is q (project js w (fun j => c j+f j)) =
    dot is q (project js w c) + dot js (absorb is q w) f := by
  rw [← mla_absorption, dot_sum, mla_absorption is js q w c]

theorem latent_gauge (is : List I) (js : List J) (q : I → Int) (w : I → J → Int)
    {c f s : J → Int} {d : Int} (h : Smooth d c f s) :
    dot is q (project js (fun i => scaled s (w i)) f) = d*dot is q (project js w c) := by
  rw [← dot_scale]
  apply total_congr
  intro i
  apply congrArg (q i * ·)
  exact (dot_comm js _ _).trans ((smooth_dot js h (w i)).trans (congrArg (d*·) (dot_comm js c (w i))))

def rot (a b x y : Int) := a*x-b*y

def skew (a b x y : Int) := b*x+a*y

def cache (n h k v : Int) := n*h*(k+v)

def latent (n r p : Int) := n*(r+p)

def expandCost (n h k r : Int) := 2*n*h*(k*r+k)

def absorbCost (n h k r : Int) := 2*h*(k*r+n*r)

theorem rotated_score (a b x y u v : Int) :
    (rot a b x y)*(rot a b u v)+(skew a b x y)*(skew a b u v) = (a*a+b*b)*(x*u+y*v) :=
  poly_eq_of_norm (values [a, b, x, y, u, v])
    ((var 0*var 2-var 1*var 3)*(var 0*var 4-var 1*var 5)+(var 1*var 2+var 0*var 3)*(var 1*var 4+var 0*var
    5))
    ((var 0*var 0+var 1*var 1)*(var 2*var 4+var 3*var 5)) rfl

theorem relative_phase (a b c f x y u v : Int) :
    (rot a b x y)*(rot c f u v)+(skew a b x y)*(skew c f u v) =
      (a*c+b*f)*(x*u+y*v)+(a*f-b*c)*(y*u-x*v) :=
  poly_eq_of_norm (values [a, b, c, f, x, y, u, v])
    ((var 0*var 4-var 1*var 5)*(var 2*var 6-var 3*var 7)+(var 1*var 4+var 0*var 5)*(var 3*var 6+var 2*var
    7))
    ((var 0*var 2+var 1*var 3)*(var 4*var 6+var 5*var 7)+(var 0*var 3-var 1*var 2)*(var 5*var 6-var 4*var
    7)) rfl

theorem phase_obstruction (a b x y u v : Int) :
    (rot a b u v)*x+(skew a b u v)*y-a*(x*u+y*v) = b*(y*u-x*v) :=
  poly_eq_of_norm (values [a, b, x, y, u, v])
    ((var 0*var 4-var 1*var 5)*var 2+(var 1*var 4+var 0*var 5)*var 3-var 0*(var 2*var 4+var 3*var 5))
    (var 1*(var 3*var 4-var 2*var 5)) rfl

theorem cache_gap (n h k v r p : Int) :
    (cache n h k v)-(latent n r p) = n*(h*(k+v)-r-p) :=
  poly_eq_of_norm (values [n, h, k, v, r, p])
    ((var 0*var 1*(var 2+var 3))-(var 0*(var 4+var 5)))
    (var 0*(var 1*(var 2+var 3)-var 4-var 5)) rfl

theorem cache_extra_head (n h k v : Int) :
    (cache n (h+1) k v)-(cache n h k v) = n*(k+v) :=
  poly_eq_of_norm (values [n, h, k, v])
    ((var 0*(var 1+1)*(var 2+var 3))-(var 0*var 1*(var 2+var 3)))
    (var 0*(var 2+var 3)) rfl

theorem cache_width_trade (n r p t : Int) :
    latent n (r+t) (p-t) = latent n r p :=
  poly_eq_of_norm (values [n, r, p, t])
    ((var 0*((var 1+var 3)+(var 2-var 3))))
    ((var 0*(var 1+var 2))) rfl

theorem cache_ratio (n m h k v r p : Int) :
    (cache n h k v)*(latent m r p) = (cache m h k v)*(latent n r p) :=
  poly_eq_of_norm (values [n, m, h, k, v, r, p])
    ((var 0*var 2*(var 3+var 4))*(var 1*(var 5+var 6)))
    ((var 1*var 2*(var 3+var 4))*(var 0*(var 5+var 6))) rfl

theorem mla_flop_gap (n h k r : Int) :
    (expandCost n h k r)-(absorbCost n h k r) = 2*h*(n*(k*r+k-r)-k*r) :=
  poly_eq_of_norm (values [n, h, k, r])
    ((2*var 0*var 1*(var 2*var 3+var 2))-(2*var 1*(var 2*var 3+var 0*var 3)))
    (2*var 1*(var 0*(var 2*var 3+var 2-var 3)-var 2*var 3)) rfl

theorem mla_decode_increment (n h k r : Int) :
    (absorbCost (n+1) h k r)-(absorbCost n h k r) = 2*h*r :=
  poly_eq_of_norm (values [n, h, k, r])
    ((2*var 1*(var 2*var 3+(var 0+1)*var 3))-(2*var 1*(var 2*var 3+var 0*var 3)))
    (2*var 1*var 3) rfl

theorem mla_single_token (h k r : Int) :
    (expandCost 1 h k r)-(absorbCost 1 h k r) = 2*h*(k-r) :=
  poly_eq_of_norm (values [h, k, r])
    ((2*1*var 0*(var 1*var 2+var 1))-(2*var 0*(var 1*var 2+1*var 2)))
    (2*var 0*(var 1-var 2)) rfl

theorem cache_reduction {n h k v r p : Int} (hn : 0 < n) (hkv : p < h*(k+v)-r) :
    latent n r p < cache n h k v := by
  apply lt_of_gap
  rw [cache_gap]
  exact imul_pos_af hn (gap_pos hkv)

theorem mla_cheaper {n h k r : Int} (hh : 0 < h) (hk : k*r < n*(k*r+k-r)) :
    absorbCost n h k r < expandCost n h k r := by
  apply lt_of_gap
  rw [mla_flop_gap]
  exact imul_pos_af (imul_pos_af (by decide) hh) (gap_pos hk)

/-! ## Multi-token prediction

With b backbone FLOPs, h per head and m extra future tokens,
a shared pass evaluates one backbone. Repeated passes evaluate m+1.
For sequential auxiliary modules the extra cost per token is t. -/

def shared (b h m : Int) := b+(m+1)*h

def separate (b h m : Int) := (m+1)*(b+h)

def auxCost (b h m t : Int) := (shared b h m)+m*t

def budget (n b h m : Int) := n*(shared b h m)

theorem mtp_savings (b h m : Int) :
    (separate b h m)-(shared b h m) = m*b :=
  poly_eq_of_norm (values [b, h, m])
    (((var 2+1)*(var 0+var 1))-(var 0+(var 2+1)*var 1))
    (var 2*var 0) rfl

theorem mtp_marginal (b h m : Int) :
    (shared b h (m+1))-(shared b h m) = h :=
  poly_eq_of_norm (values [b, h, m])
    ((var 0+((var 2+1)+1)*var 1)-(var 0+(var 2+1)*var 1))
    (var 1) rfl

theorem mtp_overhead (b h m : Int) :
    (shared b h m)-(b+h) = m*h :=
  poly_eq_of_norm (values [b, h, m])
    ((var 0+(var 2+1)*var 1)-(var 0+var 1))
    (var 2*var 1) rfl

theorem mtp_amortization (b h m : Int) :
    (shared b h m)*(m+2)-(shared b h (m+1))*(m+1) = b :=
  poly_eq_of_norm (values [b, h, m])
    ((var 0+(var 2+1)*var 1)*(var 2+2)-(var 0+((var 2+1)+1)*var 1)*(var 2+1))
    (var 0) rfl

theorem mtp_joint_pass (b h m n : Int) :
    (shared b h m)+(shared b h n)-(shared b h (m+n+1)) = b :=
  poly_eq_of_norm (values [b, h, m, n])
    ((var 0+(var 2+1)*var 1)+(var 0+(var 3+1)*var 1)-(var 0+((var 2+var 3+1)+1)*var 1))
    (var 0) rfl

theorem mtp_aux_savings (b h m t : Int) :
    (separate b h m)-(auxCost b h m t) = m*(b-t) :=
  poly_eq_of_norm (values [b, h, m, t])
    (((var 2+1)*(var 0+var 1))-((var 0+(var 2+1)*var 1)+var 2*var 3))
    (var 2*(var 0-var 3)) rfl

theorem mtp_aux_budget (b h m t : Int) :
    (auxCost b h m t)-(b+h) = m*(h+t) :=
  poly_eq_of_norm (values [b, h, m, t])
    (((var 0+(var 2+1)*var 1)+var 2*var 3)-(var 0+var 1))
    (var 2*(var 1+var 3)) rfl

theorem mtp_head_threshold (b h m : Int) :
    (shared b h m)-2*(b+h) = (m-1)*h-b :=
  poly_eq_of_norm (values [b, h, m])
    ((var 0+(var 2+1)*var 1)-2*(var 0+var 1))
    ((var 2-1)*var 1-var 0) rfl

theorem mtp_batch_savings (n b h m : Int) :
    n*(separate b h m)-(budget n b h m) = n*m*b :=
  poly_eq_of_norm (values [n, b, h, m])
    (var 0*((var 3+1)*(var 1+var 2))-(var 0*(var 1+(var 3+1)*var 2)))
    (var 0*var 3*var 1) rfl

theorem mtp_batch_split (n b h m u : Int) :
    budget (n+u) b h m = (budget n b h m)+(budget u b h m) :=
  poly_eq_of_norm (values [n, b, h, m, u])
    (((var 0+var 4)*(var 1+(var 3+1)*var 2)))
    ((var 0*(var 1+(var 3+1)*var 2))+(var 4*(var 1+(var 3+1)*var 2))) rfl

theorem mtp_padded_waste (b h m f : Int) :
    (shared b h (m+f))-(shared b h m) = f*h :=
  poly_eq_of_norm (values [b, h, m, f])
    ((var 0+((var 2+var 3)+1)*var 1)-(var 0+(var 2+1)*var 1))
    (var 3*var 1) rfl

theorem mtp_break_even (b h m t f : Int) :
    (separate b h (m-f))-(auxCost b h m t) = m*(b-t)-f*(b+h) :=
  poly_eq_of_norm (values [b, h, m, t, f])
    ((((var 2-var 4)+1)*(var 0+var 1))-((var 0+(var 2+1)*var 1)+var 2*var 3))
    (var 2*(var 0-var 3)-var 4*(var 0+var 1)) rfl

theorem mtp_width (n b h m d v : Int) :
    (budget n b (h+2*d*v) m)-(budget n b h m) = 2*n*(m+1)*d*v :=
  poly_eq_of_norm (values [n, b, h, m, d, v])
    ((var 0*(var 1+(var 3+1)*(var 2+2*var 4*var 5)))-(var 0*(var 1+(var 3+1)*var 2)))
    (2*var 0*(var 3+1)*var 4*var 5) rfl

theorem mtp_upper {b m : Int} (hb : 0 ≤ b) (hm : 0 ≤ m) (h : Int) :
    shared b h m ≤ separate b h m := by
  apply ile_of_sub_nonneg
  rw [mtp_savings]
  exact imul_nonneg_af hm hb

theorem mtp_lower {h m : Int} (hh : 0 ≤ h) (hm : 0 ≤ m) (b : Int) :
    b+h ≤ shared b h m := by
  apply ile_of_sub_nonneg
  rw [mtp_overhead]
  exact imul_nonneg_af hm hh

theorem mtp_strict_savings {b m : Int} (hb : 0 < b) (hm : 0 < m) (h : Int) :
    shared b h m < separate b h m := by
  apply lt_of_gap
  rw [mtp_savings]
  exact imul_pos_af hm hb

theorem mtp_sequential_bound {b m t : Int} (ht : t ≤ b) (hm : 0 ≤ m) (h : Int) :
    auxCost b h m t ≤ separate b h m := by
  apply ile_of_sub_nonneg
  rw [mtp_aux_savings]
  exact imul_nonneg_af hm (isub_nonneg_of_le ht)

theorem mtp_average_falls {b : Int} (hb : 0 < b) (h m : Int) :
    shared b h (m+1)*(m+1) < shared b h m*(m+2) := by
  apply lt_of_gap
  rw [mtp_amortization]
  exact hb

theorem mtp_bad_acceptance {b h m t f : Int} (hw : m*(b-t) < f*(b+h)) :
    separate b h (m-f) < auxCost b h m t := by
  apply lt_of_gap
  have hs := mtp_break_even b h m t f
  have hn := congrArg Neg.neg hs
  have swap (x y : Int) : -(x-y) = y-x := by
    rw [Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
    rfl
  rw [swap, swap] at hn
  rw [hn]
  exact gap_pos hw

/-! ## Token-cyclic scheduling

Queries are numbered from one. Rank r owns tokens r+1+jP for
0 ≤ j < B. The load of an individual token is its index, including
the diagonal. An arithmetic progression also models consecutive blocks. -/

def ramp (a step : Int) : Nat → Int
  | 0 => 0
  | n+1 => ramp a step n + (a+Int.ofNat n*step)

def cyclic (p r : Int) (n : Nat) := ramp (r+1) p n
def block (w : Nat) (r : Int) := ramp (r*Int.ofNat w+1) 1 w

def series (a s n : Int) := n*(2*a+(n-1)*s)

def cyclicTwice (p r b : Int) := (series (r+1) p b)

def tri2 (m : Int) := m*(m+1)

def continuous (r b : Int) := (series (r*b+1) 1 b)

theorem series_increment (a s n : Int) :
    (series a s n)+2*(a+n*s) = series a s (n+1) :=
  poly_eq_of_norm (values [a, s, n])
    ((var 2*(2*var 0+(var 2-1)*var 1))+2*(var 0+var 2*var 1))
    (((var 2+1)*(2*var 0+((var 2+1)-1)*var 1))) rfl

theorem series_concat (a s n m : Int) :
    series a s (n+m) = (series a s n)+(series (a+n*s) s m) :=
  poly_eq_of_norm (values [a, s, n, m])
    (((var 2+var 3)*(2*var 0+((var 2+var 3)-1)*var 1)))
    ((var 2*(2*var 0+(var 2-1)*var 1))+(var 3*(2*(var 0+var 2*var 1)+(var 3-1)*var 1))) rfl

theorem series_reverse (a s n : Int) :
    series (a+(n-1)*s) (-s) n = series a s n :=
  poly_eq_of_norm (values [a, s, n])
    ((var 2*(2*(var 0+(var 2-1)*var 1)+(var 2-1)*(-var 1))))
    ((var 2*(2*var 0+(var 2-1)*var 1))) rfl

theorem series_split_even (a s n : Int) :
    series a s (2*n) = (series a (2*s) n)+(series (a+s) (2*s) n) :=
  poly_eq_of_norm (values [a, s, n])
    (((2*var 2)*(2*var 0+((2*var 2)-1)*var 1)))
    ((var 2*(2*var 0+(var 2-1)*(2*var 1)))+(var 2*(2*(var 0+var 1)+(var 2-1)*(2*var 1)))) rfl

theorem cyclic_pair_total (p r b : Int) :
    (cyclicTwice p r b)+(cyclicTwice p (p-1-r) b) = 2*b*(p*b+1) :=
  poly_eq_of_norm (values [p, r, b])
    (((var 2*(2*(var 1+1)+(var 2-1)*var 0)))+((var 2*(2*((var 0-1-var 1)+1)+(var 2-1)*var 0))))
    (2*var 2*(var 0*var 2+1)) rfl

theorem cyclic_centered (p r b : Int) :
    (cyclicTwice p r b)-b*(p*b+1) = b*(2*r+1-p) :=
  poly_eq_of_norm (values [p, r, b])
    (((var 2*(2*(var 1+1)+(var 2-1)*var 0)))-var 2*(var 0*var 2+1))
    (var 2*(2*var 1+1-var 0)) rfl

theorem cyclic_total (p b : Int) :
    series (cyclicTwice p 0 b) (2*b) p = 2*(tri2 (p*b)) :=
  poly_eq_of_norm (values [p, b])
    ((var 0*(2*((var 1*(2*(0+1)+(var 1-1)*var 0)))+(var 0-1)*(2*var 1))))
    (2*((var 0*var 1)*((var 0*var 1)+1))) rfl

theorem cyclic_delta (p r t b : Int) :
    (cyclicTwice p r b)-(cyclicTwice p t b) = 2*(b*(r-t)) :=
  poly_eq_of_norm (values [p, r, t, b])
    (((var 3*(2*(var 1+1)+(var 3-1)*var 0)))-((var 3*(2*(var 2+1)+(var 3-1)*var 0))))
    (2*(var 3*(var 1-var 2))) rfl

theorem cyclic_spread (p b : Int) :
    (cyclicTwice p (p-1) b)-(cyclicTwice p 0 b) = 2*(b*(p-1)) :=
  poly_eq_of_norm (values [p, b])
    (((var 1*(2*((var 0-1)+1)+(var 1-1)*var 0)))-((var 1*(2*(0+1)+(var 1-1)*var 0))))
    (2*(var 1*(var 0-1))) rfl

theorem block_delta (r t b : Int) :
    (continuous r b)-(continuous t b) = 2*(b*b*(r-t)) :=
  poly_eq_of_norm (values [r, t, b])
    (((var 2*(2*(var 0*var 2+1)+(var 2-1)*1)))-((var 2*(2*(var 1*var 2+1)+(var 2-1)*1))))
    (2*(var 2*var 2*(var 0-var 1))) rfl

theorem block_prefix (r b : Int) :
    continuous r b = (tri2 ((r+1)*b))-(tri2 (r*b)) :=
  poly_eq_of_norm (values [r, b])
    (((var 1*(2*(var 0*var 1+1)+(var 1-1)*1))))
    ((((var 0+1)*var 1)*(((var 0+1)*var 1)+1))-((var 0*var 1)*((var 0*var 1)+1))) rfl

theorem cyclic_peak_saving (p b : Int) :
    (continuous (p-1) b)-(cyclicTwice p (p-1) b) = b*(b-1)*(p-1) :=
  poly_eq_of_norm (values [p, b])
    (((var 1*(2*((var 0-1)*var 1+1)+(var 1-1)*1)))-((var 1*(2*((var 0-1)+1)+(var 1-1)*var 0))))
    (var 1*(var 1-1)*(var 0-1)) rfl

theorem block_spread_ratio (p b : Int) :
    (continuous (p-1) b)-(continuous 0 b) = b*((cyclicTwice p (p-1) b)-(cyclicTwice p 0 b)) :=
  poly_eq_of_norm (values [p, b])
    (((var 1*(2*((var 0-1)*var 1+1)+(var 1-1)*1)))-((var 1*(2*(0*var 1+1)+(var 1-1)*1))))
    (var 1*(((var 1*(2*((var 0-1)+1)+(var 1-1)*var 0)))-((var 1*(2*(0+1)+(var 1-1)*var 0))))) rfl

theorem ramp_sum (a s : Int) (n : Nat) : 2*ramp a s n = series a s (Int.ofNat n) := by
  induction n with
  | zero => exact (izero_mul _).symm
  | succ n ih =>
    rw [ramp, imul_add, ih]
    exact series_increment a s (Int.ofNat n)

theorem cyclic_formula (p r : Int) (n : Nat) : 2*cyclic p r n = cyclicTwice p r (Int.ofNat n) :=
  ramp_sum _ _ _

theorem block_formula (r : Int) (n : Nat) : 2*block n r = continuous r (Int.ofNat n) :=
  ramp_sum _ _ _

theorem cyclic_difference (p r t : Int) (n : Nat) :
    cyclic p r n - cyclic p t n = Int.ofNat n*(r-t) := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_sub, cyclic_formula, cyclic_formula, cyclic_delta]

theorem cyclic_imbalance (p : Int) (n : Nat) :
    cyclic p (p-1) n - cyclic p 0 n = Int.ofNat n*(p-1) := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_sub, cyclic_formula, cyclic_formula, cyclic_spread]

theorem cyclic_monotone (p : Int) (n : Nat) {r t : Int} (h : t ≤ r) :
    cyclic p t n ≤ cyclic p r n := by
  apply ile_of_sub_nonneg
  rw [cyclic_difference]
  exact imul_nonneg_af (ile_nonneg_ofNat _) (isub_nonneg_of_le h)

theorem cyclic_extremes {p r : Int} (lo : 0 ≤ r) (hi : r ≤ p-1) (n : Nat) :
    cyclic p 0 n ≤ cyclic p r n ∧ cyclic p r n ≤ cyclic p (p-1) n :=
  ⟨cyclic_monotone _ _ lo, cyclic_monotone _ _ hi⟩

theorem cyclic_strict (p : Int) {r t : Int} (h : t < r) (n : Nat) :
    cyclic p t (n+1) < cyclic p r (n+1) := by
  apply lt_of_gap
  rw [cyclic_difference]
  exact imul_pos_af ((ilt_iff_exists_succ _ _).mpr ⟨n, (izero_add _).symm⟩) (gap_pos h)

theorem cyclic_three : cyclic 3 0 2 = 5 ∧ cyclic 3 1 2 = 7 ∧ cyclic 3 2 2 = 9 :=
  ⟨rfl, rfl, rfl⟩

theorem cyclic_complement (p r : Int) (n : Nat) :
    cyclic p r n + cyclic p (p-1-r) n = Int.ofNat n*(p*Int.ofNat n+1) := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_add, cyclic_formula, cyclic_formula, cyclic_pair_total, imul_assoc]

theorem block_imbalance (p : Int) (n : Nat) :
    block n (p-1) - block n 0 = Int.ofNat n*(cyclic p (p-1) n-cyclic p 0 n) := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_sub, block_formula, block_formula, block_spread_ratio, ← cyclic_formula,
      ← cyclic_formula, ← imul_sub, ← imul_assoc, imul_comm (Int.ofNat n) 2, imul_assoc]

theorem cyclic_peak_advantage {p : Int} (hp : 0 ≤ p-1) (n : Nat) :
    cyclic p (p-1) (n+1) ≤ block (n+1) (p-1) := by
  apply ile_of_sub_nonneg
  have hn : 0 ≤ Int.ofNat (n+1)-1 := by
    have h : Int.ofNat (n+1) = Int.ofNat n+1 := rfl
    rw [h, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]
    exact ile_nonneg_ofNat _
  have h := imul_nonneg_af (imul_nonneg_af (ile_nonneg_ofNat (n+1)) hn) hp
  rw [← cyclic_peak_saving, ← block_formula, ← cyclic_formula, ← imul_sub] at h
  rcases ile_total 0 (block (n+1) (p-1)-cyclic p (p-1) (n+1)) with k|k
  · exact k
  · have e := imul_le_left (by decide : (0 : Int) ≤ 2) k
    rw [imul_zero] at e
    exact (imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
      ((imul_zero 2).trans (ile_antisymm h e))) ▸ ile_refl_af _

/-! ## Mirrored striping

Each rank owns two blocks of width w. Reflection pairs the first
and last blocks, then the second and penultimate blocks, and so on. -/

def mirror (p r : Int) := 2*p-1-r

def fair (p w : Int) := w*(2*p*w+1)

def zig (p r : Int) (n : Nat) := block n r + block n (mirror p r)

theorem mirror_involution (p r : Int) :
    mirror p (mirror p r) = r :=
  poly_eq_of_norm (values [p, r])
    ((2*var 0-1-(2*var 0-1-var 1)))
    (var 1) rfl

theorem mirror_high_gap (p r : Int) :
    (mirror p r)-p = p-1-r :=
  poly_eq_of_norm (values [p, r])
    ((2*var 0-1-var 1)-var 0)
    (var 0-1-var 1) rfl

theorem mirror_end_gap (p r : Int) :
    2*p-1-(mirror p r) = r :=
  poly_eq_of_norm (values [p, r])
    (2*var 0-1-(2*var 0-1-var 1))
    (var 1) rfl

theorem mirror_separation (p r : Int) :
    (mirror p r)-r = 2*(p-1-r)+1 :=
  poly_eq_of_norm (values [p, r])
    ((2*var 0-1-var 1)-var 1)
    (2*(var 0-1-var 1)+1) rfl

theorem zigzag_pair (p r w : Int) :
    (continuous r w)+(continuous (mirror p r) w) = 2*(fair p w) :=
  poly_eq_of_norm (values [p, r, w])
    (((var 2*(2*(var 1*var 2+1)+(var 2-1)*1)))+((var 2*(2*((2*var 0-1-var 1)*var 2+1)+(var 2-1)*1))))
    (2*(var 2*(2*var 0*var 2+1))) rfl

theorem zigzag_conservation (p w : Int) :
    2*p*(fair p w) = tri2 (2*p*w) :=
  poly_eq_of_norm (values [p, w])
    (2*var 0*(var 1*(2*var 0*var 1+1)))
    (((2*var 0*var 1)*((2*var 0*var 1)+1))) rfl

theorem zigzag_cyclic_saving (p w : Int) :
    (cyclicTwice p (p-1) (2*w))-2*(fair p w) = 2*w*(p-1) :=
  poly_eq_of_norm (values [p, w])
    ((((2*var 1)*(2*((var 0-1)+1)+((2*var 1)-1)*var 0)))-2*(var 1*(2*var 0*var 1+1)))
    (2*var 1*(var 0-1)) rfl

theorem zigzag_contiguous_saving (p w : Int) :
    (continuous (p-1) (2*w))-2*(fair p w) = 4*(sq w)*(p-1) :=
  poly_eq_of_norm (values [p, w])
    ((((2*var 1)*(2*((var 0-1)*(2*var 1)+1)+((2*var 1)-1)*1)))-2*(var 1*(2*var 0*var 1+1)))
    (4*(var 1*var 1)*(var 0-1)) rfl

theorem zigzag_drift (p w r t : Int) :
    (continuous r w)+(continuous ((mirror p r)+t) w)-2*(fair p w) = 2*t*(sq w) :=
  poly_eq_of_norm (values [p, w, r, t])
    (((var 1*(2*(var 2*var 1+1)+(var 1-1)*1)))+((var 1*(2*(((2*var 0-1-var 2)+var 3)*var 1+1)+(var
    1-1)*1)))-2*(var 1*(2*var 0*var 1+1)))
    (2*var 3*(var 1*var 1)) rfl

theorem mirror_range {p r : Int} (lo : 0 ≤ r) (hi : r ≤ p-1) :
    p ≤ mirror p r ∧ mirror p r ≤ 2*p-1 := by
  constructor
  · apply ile_of_sub_nonneg
    rw [mirror_high_gap]
    exact isub_nonneg_of_le hi
  · apply ile_of_sub_nonneg
    rw [mirror_end_gap]
    exact lo

theorem mirror_surjective {p t : Int} (lo : p ≤ t) (hi : t ≤ 2*p-1) :
    ∃ r, 0 ≤ r ∧ r ≤ p-1 ∧ mirror p r = t := by
  refine ⟨mirror p t, isub_nonneg_of_le hi, ?_, mirror_involution _ _⟩
  apply ile_of_sub_nonneg
  rw [← mirror_high_gap, mirror_involution]
  exact isub_nonneg_of_le lo

theorem mirror_injective {p r s : Int} (h : mirror p r = mirror p s) : r = s := by
  rw [← mirror_involution p r, h, mirror_involution]

theorem zigzag_exact (p r : Int) (n : Nat) : zig p r n = fair p (Int.ofNat n) := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  unfold zig
  rw [imul_add, block_formula, block_formula, zigzag_pair]

theorem zigzag_perfect (p r s : Int) (n : Nat) : zig p r n - zig p s n = 0 := by
  rw [zigzag_exact, zigzag_exact, isub_self]

theorem zigzag_peak_mean (p r : Int) (n : Nat) :
    2*p*zig p r n = tri2 (2*p*Int.ofNat n) := by
  rw [zigzag_exact, zigzag_conservation]

theorem zigzag_variance (p : Int) (n : Nat) (rs : List Int) :
    total rs (fun r => sq (zig p r n - fair p (Int.ofNat n))) = 0 := by
  refine (total_congr rs ?_).trans (total_zero rs)
  intro r
  rw [zigzag_exact, isub_self]
  rfl

theorem zigzag_three : zig 3 0 1 = 7 ∧ zig 3 1 1 = 7 ∧ zig 3 2 1 = 7 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Ring visits

In round j, j ranks wrap around to a future block, and P-j ranks
see a causal block. The diagonal round wraps zero times. A pair of
distinct ranks contributes one masked visit and one useful visit.
The working set at a hop consists of two blocks, local and incoming. -/

def masked (p : Nat) := ramp 0 1 p
def useful (p : Nat) := ramp (Int.ofNat p) (-1) p
def allVisits (p : Nat) := sq (Int.ofNat p)
def remote (p : Nat) := Int.ofNat p * (Int.ofNat p-1)

def coverage (b j : Int) := b+j*b

def workSet (b : Int) := b+b

theorem remote_complement (p : Int) :
    (sq p)-p = p*(p-1) :=
  poly_eq_of_norm (values [p])
    ((var 0*var 0)-var 0)
    (var 0*(var 0-1)) rfl

theorem coverage_gap (p b j : Int) :
    p*b-(coverage b j) = (p-1-j)*b :=
  poly_eq_of_norm (values [p, b, j])
    (var 0*var 1-(var 1+var 2*var 1))
    ((var 0-1-var 2)*var 1) rfl

theorem coverage_last (p b : Int) :
    coverage b (p-1) = p*b :=
  poly_eq_of_norm (values [p, b])
    ((var 1+(var 0-1)*var 1))
    (var 0*var 1) rfl

theorem coverage_ratio (p b : Int) :
    2*(coverage b (p-1)) = p*(workSet b) :=
  poly_eq_of_norm (values [p, b])
    (2*(var 1+(var 0-1)*var 1))
    (var 0*(var 1+var 1)) rfl

theorem coverage_increment (b j : Int) :
    (coverage b (j+1))-(coverage b j) = b :=
  poly_eq_of_norm (values [b, j])
    ((var 0+(var 1+1)*var 0)-(var 0+var 1*var 0))
    (var 0) rfl

theorem coverage_overlap (p b : Int) :
    p*(workSet b)-p*b = coverage b (p-1) :=
  poly_eq_of_norm (values [p, b])
    (var 0*(var 1+var 1)-var 0*var 1)
    ((var 1+(var 0-1)*var 1)) rfl

theorem masked_series (p : Int) :
    series 0 1 p = p*(p-1) :=
  poly_eq_of_norm (values [p])
    ((var 0*(2*0+(var 0-1)*1)))
    (var 0*(var 0-1)) rfl

theorem useful_series (p : Int) :
    series p (-1) p = p*(p+1) :=
  poly_eq_of_norm (values [p])
    ((var 0*(2*var 0+(var 0-1)*(-1))))
    (var 0*(var 0+1)) rfl

theorem causal_partition (p : Int) :
    p*(p-1)+p*(p+1) = 2*(sq p) :=
  poly_eq_of_norm (values [p])
    (var 0*(var 0-1)+var 0*(var 0+1))
    (2*(var 0*var 0)) rfl

theorem masked_normalization (p : Int) :
    p*(p*(p-1)) = (p-1)*(sq p) :=
  poly_eq_of_norm (values [p])
    (var 0*(var 0*(var 0-1)))
    ((var 0-1)*(var 0*var 0)) rfl

theorem token_mask_budget (p b : Int) :
    p*(p-1)*(sq b)+p*b*(b-1) = p*b*(p*b-1) :=
  poly_eq_of_norm (values [p, b])
    (var 0*(var 0-1)*(var 1*var 1)+var 0*var 1*(var 1-1))
    (var 0*var 1*(var 0*var 1-1)) rfl

theorem causal_token_partition (p b : Int) :
    p*(p-1)*(sq b)+p*(tri2 b) = tri2 (p*b) :=
  poly_eq_of_norm (values [p, b])
    (var 0*(var 0-1)*(var 1*var 1)+var 0*(var 1*(var 1+1)))
    (((var 0*var 1)*((var 0*var 1)+1))) rfl

theorem masked_twice (p : Nat) : 2*masked p = remote p := by
  unfold masked remote
  rw [ramp_sum, masked_series]

theorem useful_twice (p : Nat) : 2*useful p = tri2 (Int.ofNat p) := by
  unfold useful tri2
  rw [ramp_sum, useful_series]

theorem all_visits_partition (p : Nat) : masked p + useful p = allVisits p := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_add, masked_twice, useful_twice]
  exact causal_partition _

theorem masked_remote_share (p : Nat) :
    2*Int.ofNat p*masked p = (Int.ofNat p-1)*allVisits p := by
  rw [imul_comm 2, imul_assoc, masked_twice]
  exact masked_normalization _

theorem useful_remote_share (p : Nat) : useful p - Int.ofNat p = masked p := by
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_sub, useful_twice, masked_twice]
  exact poly_eq_of_norm (values [Int.ofNat p]) (var 0*(var 0+1)-2*var 0) (var 0*(var 0-1)) rfl

theorem ring_per_hop (p : Nat) : 2*(useful p-Int.ofNat p) = Int.ofNat p*(Int.ofNat p-1) := by
  rw [useful_remote_share, masked_twice]
  rfl

theorem masked_increment (p : Nat) : masked (p+1) = masked p + Int.ofNat p := by
  unfold masked
  rw [ramp, imul_one, izero_add]

theorem early_stop {p b j : Int} (hb : 0 < b) (hj : j < p-1) : coverage b j < p*b := by
  apply lt_of_gap
  rw [coverage_gap]
  exact imul_pos_af (gap_pos hj) hb

theorem causal_pairs (p : Nat) (b : Int) :
    2*(masked p * sq b) + Int.ofNat p*tri2 b = tri2 (Int.ofNat p*b) := by
  rw [← imul_assoc, masked_twice]
  exact causal_token_partition _ _

theorem ring_three : masked 3 = 3 ∧ useful 3 = 6 ∧ allVisits 3 = 9 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Routing on the rank interval

The source reaching rank r in round j is r-j modulo p. Exchanging
the sought source and the round gives the inverse schedule. -/

def Rank (p r : Int) := 0 ≤ r ∧ r < p

def source (p r j : Int) := if j ≤ r then r-j else p+r-j

theorem source_near (p : Int) {r j : Int} (h : j ≤ r) : source p r j = r-j :=
  ite_eq_left h

theorem source_wrap (p : Int) {r j : Int} (h : r < j) : source p r j = p+r-j :=
  ite_eq_right (exclude_le h)

private theorem rank_split (r j : Int) : j ≤ r ∨ r < j := by
  rcases ile_total j r with h|h
  · exact Or.inl h
  · rcases (izdiff_le_iff_nonneg _ _).mp h with ⟨n, e⟩
    cases n with
    | zero =>
      change j = r+0 at e
      rw [iadd_zero] at e
      exact Or.inl (e.symm ▸ ile_refl_af _)
    | succ n => exact Or.inr ((ilt_iff_exists_succ _ _).mpr ⟨n,e⟩)

theorem source_causal {p r j : Int} (hj : 0 ≤ j) (h : j ≤ r) : source p r j ≤ r := by
  rw [source_near p h]
  apply ile_of_sub_nonneg
  have e : r-(r-j) = j := poly_eq_of_norm (values [r,j]) (var 0-(var 0-var 1)) (var 1) rfl
  rw [e]
  exact hj

theorem source_masked {p r j : Int} (hj : j < p) (h : r < j) : r < source p r j := by
  rw [source_wrap p h]
  apply lt_of_gap
  have e : p+r-j-r = p-j :=
    poly_eq_of_norm (values [p,r,j]) (var 0+var 1-var 2-var 1) (var 0-var 2) rfl
  rw [e]
  exact gap_pos hj

theorem source_mask_iff {p r j : Int} (hj : Rank p j) : r < source p r j ↔ r < j := by
  constructor
  · intro hm
    rcases rank_split r j with h|h
    · exact False.elim (exclude_le hm (source_causal hj.1 h))
    · exact h
  · exact source_masked hj.2

theorem source_in_range {p r j : Int} (hr : Rank p r) (hj : Rank p j) :
    Rank p (source p r j) := by
  rcases rank_split r j with h|h
  · constructor
    · rw [source_near p h]
      exact isub_nonneg_of_le h
    · apply lt_of_gap
      rw [source_near p h]
      have e : p-(r-j) = (p-r)+j :=
        poly_eq_of_norm (values [p,r,j]) (var 0-(var 1-var 2)) ((var 0-var 1)+var 2) rfl
      rw [e]
      exact ilt_add_pos_nonneg (gap_pos hr.2) hj.1
  · constructor
    · exact ile_trans_af hr.1 (ile_of_sub_nonneg (pos_nonneg (gap_pos (source_masked hj.2 h))))
    · apply lt_of_gap
      rw [source_wrap p h]
      have e : p-(p+r-j) = j-r :=
        poly_eq_of_norm (values [p,r,j]) (var 0-(var 0+var 1-var 2)) (var 2-var 1) rfl
      rw [e]
      exact gap_pos h

theorem source_inverse {p j : Int} (r : Int) (hj : Rank p j) :
    source p r (source p r j) = j := by
  have e (v : Int) : v-(v-j) = j :=
    poly_eq_of_norm (values [v,j]) (var 0-(var 0-var 1)) (var 1) rfl
  rcases rank_split r j with h|h
  · rw [source_near p (source_causal hj.1 h), source_near p h, e]
  · rw [source_wrap p (source_masked hj.2 h), source_wrap p h, e]

theorem source_once {p r i j : Int} (hi : Rank p i) (hj : Rank p j)
    (h : source p r i = source p r j) : i = j := by
  rw [← source_inverse r hi, h, source_inverse r hj]

theorem ring_coverage {p r k : Int} (hr : Rank p r) (hk : Rank p k) :
    ∃ j, Rank p j ∧ source p r j = k ∧ ∀ i, Rank p i → source p r i = k → i = j := by
  have hj := source_in_range hr hk
  have h := source_inverse r hk
  exact ⟨_, hj, h, fun _ hi e => source_once hi hj (e.trans h.symm)⟩

end ExactCert8.Attention
