-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Online softmax and compensated accumulation

The integer arithmetic and polynomial normaliser are adapted from
CayleyOrthogonalityCore in the preceding package. All five modules use
this local arithmetic so that they can be replayed from Init alone.
-/

namespace ExactCert3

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

end ExactCert3

namespace ExactCert3.Online

/-! ## Reference levels for the logit scale

For a common dyadic grid, shifts and comparisons act on the integer
numerators. The finite block representation below uses offsets from a
common lower bound, so the powers that survive clearing are natural.
-/

theorem peak_right {x y : Int} (h : x ≤ y) : max x y = y := by
  rw [Int.max_def, ite_eq_left h]

theorem peak_left {x y : Int} (h : y ≤ x) : max x y = x := by
  rw [Int.max_def]
  by_cases k : x ≤ y
  · rw [ite_eq_left k, ile_antisymm h k]
  · rw [ite_eq_right k]

theorem peak_idem (x : Int) : max x x = x := peak_right (ile_refl_af x)

theorem peak_comm (x y : Int) : max x y = max y x := by
  cases ile_total x y with
  | inl h => rw [peak_right h, peak_left h]
  | inr h => rw [peak_left h, peak_right h]

theorem peak_bound (x y : Int) : x ≤ max x y := by
  cases ile_total x y with
  | inl h => rw [peak_right h]; exact h
  | inr h => rw [peak_left h]; exact ile_refl_af _

theorem peak_le {x y z : Int} (a : x ≤ z) (b : y ≤ z) : max x y ≤ z := by
  cases ile_total x y with
  | inl h => rw [peak_right h]; exact b
  | inr h => rw [peak_left h]; exact a

theorem peak_mono {x y u v : Int} (a : x ≤ u) (b : y ≤ v) : max x y ≤ max u v :=
  peak_le (ile_trans_af a (peak_bound _ _))
    (ile_trans_af b (by rw [peak_comm]; exact peak_bound _ _))

theorem peak_assoc (x y z : Int) : max (max x y) z = max x (max y z) := by
  have r (a b : Int) : b ≤ max a b := by rw [peak_comm]; exact peak_bound _ _
  exact ile_antisymm
    (peak_le (peak_le (peak_bound _ _) (ile_trans_af (peak_bound _ _) (r _ _)))
      (ile_trans_af (r _ _) (r _ _)))
    (peak_le (ile_trans_af (peak_bound _ _) (peak_bound _ _))
      (peak_le (ile_trans_af (r _ _) (peak_bound _ _)) (r _ _)))

theorem peak_shift (x y s : Int) : max (x+s) (y+s) = max x y + s := by
  cases ile_total x y with
  | inl h => rw [peak_right h, peak_right (iadd_le_iadd_af h (ile_refl_af s))]
  | inr h => rw [peak_left h, peak_left (iadd_le_iadd_af h (ile_refl_af s))]

theorem peak_scale (x y : Int) {k : Int} (hk : 0 ≤ k) :
    max (k*x) (k*y) = k * max x y := by
  cases ile_total x y with
  | inl h => rw [peak_right h, peak_right (imul_le_left hk h)]
  | inr h => rw [peak_left h, peak_left (imul_le_left hk h)]

theorem centered_peak (x y : Int) :
    max (x - max x y) (y - max x y) = 0 := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, peak_shift, iadd_neg_right]

theorem centered_shift (x y s : Int) :
    x+s - max (x+s) (y+s) = x - max x y := by
  rw [peak_shift, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add,
      iadd_comm (-max x y), iadd_assoc x, ← iadd_assoc s, iadd_neg_right, izero_add]

theorem peak_lipschitz {x y u v d : Int} (hx : x ≤ u+d) (hy : y ≤ v+d) :
    max x y ≤ max u v + d := by
  rw [← peak_shift]
  exact peak_mono hx hy

theorem floor_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  rw [Nat.min_def, ite_eq_left h]

theorem floor_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases k : a ≤ b
  · rw [ite_eq_left k, Nat.le_antisymm k h]
  · rw [ite_eq_right k]

theorem ceiling_right {a b : Nat} (h : a ≤ b) : max a b = b := by
  rw [Nat.max_def, ite_eq_left h]

theorem ceiling_left {a b : Nat} (h : b ≤ a) : max a b = a := by
  rw [Nat.max_def]
  by_cases k : a ≤ b
  · rw [ite_eq_left k, Nat.le_antisymm h k]
  · rw [ite_eq_right k]

theorem floor_swap (a b : Nat) : min a b = min b a := by
  cases Nat.le_total a b with
  | inl h => rw [floor_left h, floor_right h]
  | inr h => rw [floor_right h, floor_left h]

theorem ceiling_swap (a b : Nat) : max a b = max b a := by
  cases Nat.le_total a b with
  | inl h => rw [ceiling_right h, ceiling_left h]
  | inr h => rw [ceiling_left h, ceiling_right h]

theorem floor_bound (a b : Nat) : min a b ≤ a := by
  cases Nat.le_total a b with
  | inl h => rw [floor_left h]; exact Nat.le_refl _
  | inr h => rw [floor_right h]; exact h

theorem ceiling_bound (a b : Nat) : a ≤ max a b := by
  cases Nat.le_total a b with
  | inl h => rw [ceiling_right h]; exact h
  | inr h => rw [ceiling_left h]; exact Nat.le_refl _

theorem floor_glb {a b c : Nat} (x : c ≤ a) (y : c ≤ b) : c ≤ min a b := by
  cases Nat.le_total a b with
  | inl h => rw [floor_left h]; exact x
  | inr h => rw [floor_right h]; exact y

theorem ceiling_lub {a b c : Nat} (x : a ≤ c) (y : b ≤ c) : max a b ≤ c := by
  cases Nat.le_total a b with
  | inl h => rw [ceiling_right h]; exact y
  | inr h => rw [ceiling_left h]; exact x

theorem floor_assoc (a b c : Nat) : min (min a b) c = min a (min b c) := by
  have r (x y : Nat) : min x y ≤ y := by rw [floor_swap]; exact floor_bound _ _
  exact Nat.le_antisymm
    (floor_glb (Nat.le_trans (floor_bound _ _) (floor_bound _ _))
      (floor_glb (Nat.le_trans (floor_bound _ _) (r _ _)) (r _ _)))
    (floor_glb (floor_glb (floor_bound _ _) (Nat.le_trans (r _ _) (floor_bound _ _)))
      (Nat.le_trans (r _ _) (r _ _)))

theorem ceiling_assoc (a b c : Nat) : max (max a b) c = max a (max b c) := by
  have r (x y : Nat) : y ≤ max x y := by rw [ceiling_swap]; exact ceiling_bound _ _
  exact Nat.le_antisymm
    (ceiling_lub (ceiling_lub (ceiling_bound _ _) (Nat.le_trans (ceiling_bound _ _) (r _ _)))
      (Nat.le_trans (r _ _) (r _ _)))
    (ceiling_lub (Nat.le_trans (ceiling_bound _ _) (ceiling_bound _ _))
      (ceiling_lub (Nat.le_trans (r _ _) (ceiling_bound _ _)) (r _ _)))

theorem floor_shift (a b s : Nat) : min (a+s) (b+s) = min a b + s := by
  cases Nat.le_total a b with
  | inl h => rw [floor_left h, floor_left (Nat.add_le_add h (Nat.le_refl s))]
  | inr h => rw [floor_right h, floor_right (Nat.add_le_add h (Nat.le_refl s))]

theorem ceiling_shift (a b s : Nat) : max (a+s) (b+s) = max a b + s := by
  cases Nat.le_total a b with
  | inl h => rw [ceiling_right h, ceiling_right (Nat.add_le_add h (Nat.le_refl s))]
  | inr h => rw [ceiling_left h, ceiling_left (Nat.add_le_add h (Nat.le_refl s))]

theorem gap_shift (a b s : Nat) : a+s - (b+s) = a-b := by
  induction s with
  | zero => rfl
  | succ s ih => exact (Nat.succ_sub_succ (a+s) (b+s)).trans ih

theorem gaps_add {a b c : Nat} (x : a ≤ b) (y : b ≤ c) : (b-a)+(c-b) = c-a := by
  obtain ⟨i, rfl⟩ := nat_exists_add_of_le x
  obtain ⟨j, rfl⟩ := nat_exists_add_of_le y
  rw [nat_add_sub_left_af, nat_add_sub_left_af, Nat.add_assoc, nat_add_sub_left_af]

/-! ## A common denominator for two blocks -/

def pow (b : Int) : Nat → Int
  | 0 => 1
  | n+1 => pow b n * b

theorem pow_standard {b : Int} (h : 0 ≤ b) (n : Nat) : pow b n = b^n := by
  obtain ⟨k,hk⟩ := (izdiff_le_iff_nonneg 0 b).mp h
  rw [izero_add] at hk
  rw [hk]
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => t*Int.ofNat k) ih

theorem pow_add (b : Int) (n m : Nat) : pow b (n+m) = pow b n * pow b m := by
  induction m with
  | zero => exact (imul_one _).symm
  | succ m ih => rw [Nat.add_succ, pow, ih, pow, imul_assoc]

theorem pow_positive {b : Int} (hb : 0 < b) (n : Nat) : 0 < pow b n := by
  induction n with
  | zero => exact (ilt_iff_exists_succ _ _).2 ⟨0, rfl⟩
  | succ n ih => exact imul_pos_af ih hb

def rescale (b : Int) (l r : Nat) (x : Int) := pow b (r-l) * x

theorem same_reference (b x : Int) (l : Nat) : rescale b l l x = x := by
  rw [rescale, show l - l = 0 from nat_sub_add_left_af l 0, pow, ione_mul]

theorem rescale_chain (b x : Int) {l r t : Nat} (u : l ≤ r) (v : r ≤ t) :
    rescale b l r (rescale b r t x) = rescale b l t x := by
  unfold rescale
  rw [← imul_assoc, ← pow_add, gaps_add u v]

theorem rescale_add (b x y : Int) (l r : Nat) :
    rescale b l r (x+y) = rescale b l r x + rescale b l r y :=
  imul_add _ _ _

theorem rescale_shift (b x : Int) (l r s : Nat) :
    rescale b (l+s) (r+s) x = rescale b l r x := by
  unfold rescale
  rw [gap_shift]

theorem rescale_ratio (b x y : Int) (l r : Nat) :
    rescale b l r x * y = x * rescale b l r y := by
  unfold rescale
  rw [imul_comm _ x, imul_assoc]

/-- A block with denominator b^(m-l) moves to b^(t-k).
The factor b^(t-m) in the new denominator is the online max correction. -/
theorem online_correction (b x : Int) {k l m t : Nat}
    (u : k ≤ l) (v : l ≤ m) (w : m ≤ t) :
    rescale b k l x * (pow b (m-l) * pow b (t-m)) = x * pow b (t-k) := by
  rw [rescale_ratio, rescale, ← pow_add, gaps_add v w, ← pow_add, gaps_add u (Nat.le_trans v w)]

def mix (b : Int) (i j : Nat) (x y : Int) :=
  rescale b (min i j) i x + rescale b (min i j) j y

theorem mix_swap (b x y : Int) (i j : Nat) : mix b i j x y = mix b j i y x := by
  unfold mix
  rw [floor_swap i j, iadd_comm]

theorem mix_equal (b x y : Int) (i : Nat) : mix b i i x y = x + y := by
  rw [mix, floor_left (Nat.le_refl i), same_reference, same_reference]

theorem mix_dominance (b x y : Int) {i j : Nat} (h : i ≤ j) :
    mix b i j x y = x + pow b (j-i) * y := by
  rw [mix, floor_left h, same_reference]
  rfl

theorem mix_at_floor (b x y : Int) {k i j : Nat} (h : k ≤ min i j) :
    rescale b k (min i j) (mix b i j x y) = rescale b k i x + rescale b k j y := by
  rw [mix, rescale_add, rescale_chain b x h (floor_bound i j),
      rescale_chain b y h (by rw [floor_swap]; exact floor_bound _ _)]

theorem mix_assoc (b x y z : Int) (i j k : Nat) :
    mix b (min i j) k (mix b i j x y) z = mix b i (min j k) x (mix b j k y z) := by
  change rescale b (min (min i j) k) (min i j) (mix b i j x y) + rescale b (min (min i j) k) k z =
    rescale b (min i (min j k)) i x + rescale b (min i (min j k)) (min j k) (mix b j k y z)
  rw [mix_at_floor b x y (floor_bound _ _),
      mix_at_floor b y z (by rw [floor_swap]; exact floor_bound _ _),
      floor_assoc, iadd_assoc]

theorem mix_shift (b x y : Int) (i j s : Nat) :
    mix b (i+s) (j+s) x y = mix b i j x y := by
  rw [mix, floor_shift, rescale_shift, rescale_shift]
  rfl

/-- A pair of value coordinates shares the partition numerator and the
same denominator. No sentinel is needed for the empty stream. -/
structure Block where
  lo : Nat
  hi : Nat
  z : Int
  u : Int
  v : Int

def join (b : Int) (x y : Block) : Block :=
  ⟨min x.lo y.lo, max x.hi y.hi, mix b x.lo y.lo x.z y.z,
    mix b x.lo y.lo x.u y.u, mix b x.lo y.lo x.v y.v⟩

def shift (s : Nat) (x : Block) : Block := ⟨x.lo+s, x.hi+s, x.z, x.u, x.v⟩

def atom (i : Nat) (u v : Int) : Block := ⟨i,i,1,u,v⟩

def denom (b : Int) (x : Block) := pow b (x.hi-x.lo)

theorem atom_denom (b u v : Int) (i : Nat) : denom b (atom i u v) = 1 := by
  change pow b (i-i) = 1
  rw [show i-i = 0 from nat_sub_add_left_af i 0]
  rfl

theorem atom_shift (s i : Nat) (u v : Int) : shift s (atom i u v) = atom (i+s) u v := rfl

theorem denom_shift (b : Int) (s : Nat) (x : Block) : denom b (shift s x) = denom b x := by
  change pow b (x.hi+s-(x.lo+s)) = _
  rw [gap_shift]
  rfl

theorem join_range (b : Int) {x : Block} (y : Block) (h : x.lo ≤ x.hi) :
    (join b x y).lo ≤ (join b x y).hi :=
  Nat.le_trans (floor_bound _ _) (Nat.le_trans h (ceiling_bound _ _))

theorem join_swap (b : Int) (x y : Block) : join b x y = join b y x := by
  unfold join
  rw [floor_swap x.lo, ceiling_swap x.hi, mix_swap b x.z, mix_swap b x.u, mix_swap b x.v]

theorem join_assoc (b : Int) (x y z : Block) :
    join b (join b x y) z = join b x (join b y z) := by
  dsimp only [join]
  rw [floor_assoc, ceiling_assoc, mix_assoc, mix_assoc, mix_assoc]

theorem join_shift (b : Int) (s : Nat) (x y : Block) :
    join b (shift s x) (shift s y) = shift s (join b x y) := by
  dsimp only [join, shift]
  rw [floor_shift, ceiling_shift, mix_shift, mix_shift, mix_shift]

theorem join_duplicate (b : Int) (x : Block) :
    join b x x = ⟨x.lo,x.hi,2*x.z,2*x.u,2*x.v⟩ := by
  rw [join, floor_left (Nat.le_refl _), ceiling_right (Nat.le_refl _),
      mix_equal, mix_equal, mix_equal, itwo_mul, itwo_mul, itwo_mul]

theorem join_positive {b : Int} {x y : Block} (hb : 0 < b) (hx : 0 < x.z) (hy : 0 < y.z) :
    0 < (join b x y).z := by
  have t := imul_pos_af (pow_positive hb (y.lo - min x.lo y.lo)) hy
  exact ilt_add_pos_nonneg (imul_pos_af (pow_positive hb _) hx)
    (ile_trans_af (ile_nonneg_ofNat 1) t)

/-- The contribution of the left partition, with the denominator change
and max correction both visible. Swapping the inputs gives the right term. -/
theorem join_weight (b : Int) (x y : Block) (h : x.lo ≤ x.hi) :
    rescale b (join b x y).lo x.lo x.z *
      (denom b x * pow b ((join b x y).hi-x.hi)) = x.z * denom b (join b x y) :=
  online_correction b x.z (floor_bound x.lo y.lo) h (ceiling_bound x.hi y.hi)

theorem join_equal_logits (b u v r t : Int) (i : Nat) :
    join b (atom i u v) (atom i r t) = ⟨i,i,2,u+r,v+t⟩ := by
  simp only [join, atom, floor_left (Nat.le_refl i), ceiling_right (Nat.le_refl i), mix_equal]
  rfl

theorem mix_linear (b x y z w c : Int) (i j : Nat) :
    mix b i j (x+c*z) (y+c*w) = mix b i j x y + c * mix b i j z w := by
  rw [mix, rescale_add, rescale_add, iadd_four_swap, mix, mix, imul_add]
  unfold rescale
  rw [← imul_assoc _ c, ← imul_assoc _ c, imul_comm _ c, imul_comm (pow b (j - min i j)) c, imul_assoc, imul_assoc]

def translate (c d : Int) (x : Block) : Block :=
  ⟨x.lo,x.hi,x.z,x.u+c*x.z,x.v+d*x.z⟩

theorem translate_join (b c d : Int) (x y : Block) :
    join b (translate c d x) (translate c d y) = translate c d (join b x y) := by
  dsimp only [join, translate]
  rw [mix_linear, mix_linear]

theorem constant_value (b c : Int) {x y : Block} (hx : x.u = c*x.z) (hy : y.u = c*y.z) :
    (join b x y).u = c*(join b x y).z := by
  change mix b x.lo y.lo x.u y.u = c * mix b x.lo y.lo x.z y.z
  rw [hx,hy,mix,mix,imul_add]
  unfold rescale
  rw [← imul_assoc, ← imul_assoc _ c, imul_comm _ c, imul_comm (pow b (y.lo - min x.lo y.lo)) c,
      imul_assoc, imul_assoc]

abbrev Stream := Option Block

def merge (b : Int) : Stream → Stream → Stream
  | none,y => y
  | x,none => x
  | some x,some y => some (join b x y)

theorem merge_empty_left (b : Int) (x : Stream) : merge b none x = x := rfl

theorem merge_empty_right (b : Int) (x : Stream) : merge b x none = x := by cases x <;> rfl

theorem merge_comm (b : Int) (x y : Stream) : merge b x y = merge b y x := by
  cases x <;> cases y <;> try rfl
  exact congrArg some (join_swap _ _ _)

theorem merge_assoc (b : Int) (x y z : Stream) :
    merge b (merge b x y) z = merge b x (merge b y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  exact congrArg some (join_assoc _ _ _ _)

theorem split_four (b : Int) (w x y z : Stream) :
    merge b (merge b w x) (merge b y z) = merge b (merge b w y) (merge b x z) := by
  rw [merge_assoc, ← merge_assoc b x, merge_comm b x y, merge_assoc, merge_assoc]

def collect (b : Int) : List Block → Stream
  | [] => none
  | x::xs => merge b (some x) (collect b xs)

theorem collect_single (b : Int) (x : Block) : collect b [x] = some x := rfl

theorem collect_append (b : Int) (xs ys : List Block) :
    collect b (xs ++ ys) = merge b (collect b xs) (collect b ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, collect, collect, ih, merge_assoc]

theorem collect_rotate (b : Int) (xs ys : List Block) :
    collect b (xs ++ ys) = collect b (ys ++ xs) := by
  rw [collect_append, collect_append, merge_comm]

def chunks (b : Int) : List (List Block) → Stream
  | [] => none
  | x::xs => merge b (collect b x) (chunks b xs)

def concatenate : List (List Block) → List Block
  | [] => []
  | x::xs => x ++ concatenate xs

theorem partition_independent (b : Int) (xs : List (List Block)) :
    collect b (concatenate xs) = chunks b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [concatenate, collect_append, ih, chunks]

theorem collect_shift (b : Int) (s : Nat) (xs : List Block) :
    collect b (xs.map (shift s)) = (collect b xs).map (shift s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change merge b (some (shift s x)) (collect b (xs.map (shift s))) =
      (merge b (some x) (collect b xs)).map (shift s)
    rw [ih]
    cases collect b xs with
    | none => rfl
    | some y => exact congrArg some (join_shift _ _ _ _)

def mass (b : Int) : Stream → Int
  | none => 0
  | some x => pow b x.lo * x.z

def moment (b : Int) : Stream → Int
  | none => 0
  | some x => pow b x.lo * x.u

theorem restore (b x : Int) {i j : Nat} (h : i ≤ j) :
    pow b i * rescale b i j x = pow b j * x := by
  obtain ⟨k,rfl⟩ := nat_exists_add_of_le h
  rw [rescale, nat_add_sub_left_af, pow_add, imul_assoc]

theorem restore_mix (b x y : Int) (i j : Nat) :
    pow b (min i j) * mix b i j x y = pow b i*x + pow b j*y := by
  rw [mix, imul_add, restore b x (floor_bound _ _),
      restore b y (by rw [floor_swap]; exact floor_bound _ _)]

theorem mass_merge (b : Int) (x y : Stream) : mass b (merge b x y) = mass b x + mass b y := by
  cases x with
  | none => exact (izero_add _).symm
  | some x =>
    cases y with
    | none => exact (iadd_zero _).symm
    | some y => exact restore_mix b x.z y.z _ _

theorem moment_merge (b : Int) (x y : Stream) :
    moment b (merge b x y) = moment b x + moment b y := by
  cases x with
  | none => exact (izero_add _).symm
  | some x =>
    cases y with
    | none => exact (iadd_zero _).symm
    | some y => exact restore_mix b x.u y.u _ _

theorem mass_shift (b : Int) (s : Nat) (x : Stream) :
    mass b (x.map (shift s)) = pow b s * mass b x := by
  cases x with
  | none => exact (imul_zero _).symm
  | some x =>
    change pow b (x.lo+s) * x.z = pow b s * (pow b x.lo * x.z)
    rw [Nat.add_comm, pow_add, imul_assoc]

theorem moment_shift (b : Int) (s : Nat) (x : Stream) :
    moment b (x.map (shift s)) = pow b s * moment b x := by
  cases x with
  | none => exact (imul_zero _).symm
  | some x =>
    change pow b (x.lo+s) * x.u = pow b s * (pow b x.lo * x.u)
    rw [Nat.add_comm, pow_add, imul_assoc]

theorem attention_weight_shift (b : Int) (i s : Nat) (xs : List Block) :
    pow b (i+s) * mass b (collect b xs) =
      pow b i * mass b (collect b (xs.map (shift s))) := by
  rw [collect_shift, mass_shift, pow_add, imul_assoc]

theorem attention_output_shift (b : Int) (s : Nat) (xs : List Block) :
    moment b (collect b (xs.map (shift s))) * mass b (collect b xs) =
      moment b (collect b xs) * mass b (collect b (xs.map (shift s))) := by
  rw [collect_shift, moment_shift, mass_shift, imul_comm (pow b s), imul_assoc]

/-! ## Cartesian products of independent blocks

Add the two logits and the two values for each pair of tokens. The
partition functions multiply and each first moment obeys the product
rule. Disjoint union and this product form a commutative semiring.
-/

def pairBlock (x y : Block) : Block :=
  ⟨x.lo+y.lo, x.hi+y.hi, x.z*y.z, x.u*y.z+x.z*y.u, x.v*y.z+x.z*y.v⟩

theorem pair_atoms (i j : Nat) (u v r t : Int) :
    pairBlock (atom i u v) (atom j r t) = atom (i+j) (u+r) (v+t) := by
  dsimp only [pairBlock, atom]
  rw [imul_one u, imul_one v, ione_mul r, ione_mul t]
  rfl

theorem pair_shift (x : Block) (s : Nat) :
    pairBlock x (atom s 0 0) = shift s x := by
  dsimp only [pairBlock, atom, shift]
  rw [imul_one, imul_one, imul_zero, iadd_zero, imul_one, iadd_zero]

theorem pair_swap (x y : Block) : pairBlock x y = pairBlock y x := by
  unfold pairBlock
  rw [Nat.add_comm x.lo, Nat.add_comm x.hi, imul_comm x.z y.z,
    imul_comm x.u, imul_comm x.v, imul_comm x.z y.u, imul_comm x.z y.v,
    iadd_comm (y.z*x.u), iadd_comm (y.z*x.v)]

private theorem moment_chain (a b c x y z : Int) :
    (x*b+a*y)*c+(a*b)*z = x*(b*c)+a*(y*c+b*z) := by
  rw [iadd_mul, imul_assoc, imul_assoc a y, imul_assoc a b, iadd_assoc, imul_add]

theorem pair_assoc (x y z : Block) :
    pairBlock (pairBlock x y) z = pairBlock x (pairBlock y z) := by
  dsimp only [pairBlock]
  rw [Nat.add_assoc, Nat.add_assoc, moment_chain, moment_chain, imul_assoc]

theorem mix_scale (b x y c : Int) (i j : Nat) :
    mix b i j (x*c) (y*c) = mix b i j x y*c := by
  unfold mix rescale
  rw [iadd_mul, imul_assoc, imul_assoc]

private theorem moment_distrib (b x y z w u v : Int) (i j : Nat) :
    mix b i j x y * u + mix b i j z w * v =
      mix b i j (x*u+z*v) (y*u+w*v) := by
  rw [← mix_scale, ← mix_scale, mix, mix, mix, rescale_add, rescale_add, iadd_four_swap]

theorem pair_distrib (b : Int) (x y z : Block) :
    pairBlock (join b x y) z = join b (pairBlock x z) (pairBlock y z) := by
  dsimp only [join, pairBlock]
  rw [floor_shift, ceiling_shift, mix_shift, mix_shift, mix_shift, mix_scale,
      moment_distrib, moment_distrib]

def pairs : Stream → Stream → Stream
  | none, _ => none
  | some _, none => none
  | some x, some y => some (pairBlock x y)

theorem pairs_annihilate (x : Stream) : pairs none x = none ∧ pairs x none = none := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem pairs_comm (x y : Stream) : pairs x y = pairs y x := by
  cases x <;> cases y <;> try rfl
  exact congrArg some (pair_swap _ _)

theorem pairs_unit (x : Stream) : pairs x (some (atom 0 0 0)) = x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (pair_shift x 0)

theorem pairs_assoc (x y z : Stream) : pairs (pairs x y) z = pairs x (pairs y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  exact congrArg some (pair_assoc _ _ _)

theorem pairs_distrib (b : Int) (x y z : Stream) :
    pairs (merge b x y) z = merge b (pairs x z) (pairs y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  exact congrArg some (pair_distrib _ _ _ _)

theorem mass_pairs (b : Int) (x y : Stream) :
    mass b (pairs x y) = mass b x * mass b y := by
  cases x with
  | none => exact (izero_mul _).symm
  | some x =>
    cases y with
    | none => exact (imul_zero _).symm
    | some y =>
      change pow b (x.lo+y.lo) * (x.z*y.z) = _
      rw [pow_add, imul_four_swap]; rfl

theorem moment_pairs (b : Int) (x y : Stream) :
    moment b (pairs x y) = moment b x * mass b y + mass b x * moment b y := by
  cases x with
  | none =>
    change 0 = 0 * mass b y + 0 * moment b y
    rw [izero_mul, izero_mul, iadd_zero]
  | some x =>
    cases y with
    | none =>
      change 0 = moment b (some x) * 0 + mass b (some x) * 0
      rw [imul_zero, imul_zero, iadd_zero]
    | some y =>
      change pow b (x.lo+y.lo) * (x.u*y.z+x.z*y.u) = _
      rw [pow_add, imul_add, imul_four_swap, imul_four_swap _ _ x.z]; rfl

/-! ## Recovering the low word

The high word s and the virtual second operand v are arbitrary integers.
All operations used to recover the low word are exact in this model.
-/
open PExpr

def twoLow (a b s v : Int) := (a - (s-v)) + (b-v)
def fastLow (a b s : Int) := b - (s-a)

theorem two_sum (a b s v : Int) : s + twoLow a b s v = a+b :=
  poly_eq_of_norm (values [a,b,s,v]) (var 2 + ((var 0 - (var 2-var 3)) + (var 1-var 3)))
    (var 0+var 1) rfl

theorem fast_two_sum (a b s : Int) : s + fastLow a b s = a+b :=
  poly_eq_of_norm (values [a,b,s]) (var 2 + (var 1 - (var 2-var 0))) (var 0+var 1) rfl

theorem virtual_independent (a b s v w : Int) : twoLow a b s v = twoLow a b s w :=
  iadd_left_cancel ((two_sum a b s v).trans (two_sum a b s w).symm)

theorem low_words_agree (a b s v : Int) : twoLow a b s v = fastLow a b s :=
  iadd_left_cancel ((two_sum a b s v).trans (fast_two_sum a b s).symm)

theorem fast_swap (a b s : Int) : fastLow a b s = fastLow b a s :=
  iadd_left_cancel ((fast_two_sum a b s).trans ((iadd_comm a b).trans (fast_two_sum b a s).symm))

theorem no_roundoff (a b : Int) : fastLow a b (a+b) = 0 :=
  iadd_left_cancel ((fast_two_sum a b (a+b)).trans (iadd_zero _).symm)

theorem fast_error (a b e : Int) : fastLow a b (a+b+e) = -e :=
  poly_eq_of_norm (values [a,b,e]) (var 1 - (var 0+var 1+var 2-var 0)) (-var 2) rfl

theorem fast_scale (a b s k : Int) : fastLow (k*a) (k*b) (k*s) = k*fastLow a b s := by
  unfold fastLow
  rw [imul_sub, imul_sub]

theorem fast_translate (a b s d : Int) : fastLow (a+d) b (s+d) = fastLow a b s :=
  poly_eq_of_norm (values [a,b,s,d]) (var 1 - (var 2+var 3-(var 0+var 3)))
    (var 1 - (var 2-var 0)) rfl

theorem cascade_recovery (a b c s t : Int) :
    t + (fastLow a b s + fastLow s c t) = a+(b+c) := by
  rw [iadd_comm (fastLow a b s), ← iadd_assoc, fast_two_sum,
      iadd_assoc, iadd_comm c, ← iadd_assoc, fast_two_sum, iadd_assoc]

theorem compensated_rebracket (a b c s t u v : Int) :
    t + (fastLow a b s + fastLow s c t) = v + (fastLow b c u + fastLow u a v) := by
  rw [cascade_recovery, cascade_recovery, iadd_comm c, ← iadd_assoc b, iadd_comm b a,
      iadd_assoc]

structure Acc where
  hi : Int
  lo : Int

def kahan (a : Acc) (x s : Int) : Acc := ⟨s, (s-a.hi) - (x-a.lo)⟩
def neumaier (a : Acc) (x s : Int) : Acc :=
  ⟨s, a.lo + if x*x ≤ a.hi*a.hi then (a.hi-s)+x else (x-s)+a.hi⟩
def kTotal (a : Acc) := a.hi - a.lo
def nTotal (a : Acc) := a.hi + a.lo

theorem kahan_step (a : Acc) (x s : Int) : kTotal (kahan a x s) = kTotal a + x :=
  poly_eq_of_norm (values [a.hi,a.lo,x,s])
    (var 3 - ((var 3-var 0) - (var 2-var 1))) (var 0 - var 1 + var 2) rfl

theorem neumaier_step (a : Acc) (x s : Int) : nTotal (neumaier a x s) = nTotal a + x := by
  dsimp only [nTotal, neumaier]
  by_cases h : x*x ≤ a.hi*a.hi
  · rw [ite_eq_left h]
    exact poly_eq_of_norm (values [a.hi,a.lo,x,s])
      (var 3 + (var 1 + (var 0-var 3+var 2))) (var 0 + var 1 + var 2) rfl
  · rw [ite_eq_right h]
    exact poly_eq_of_norm (values [a.hi,a.lo,x,s])
      (var 3 + (var 1 + (var 2-var 3+var 0))) (var 0 + var 1 + var 2) rfl

abbrev Trace := List (Int × Int)

def execute (step : Acc → Int → Int → Acc) (a : Acc) : Trace → Acc
  | [] => a
  | x::xs => execute step (step a x.1 x.2) xs

def inputs : Trace → Int
  | [] => 0
  | x::xs => x.1 + inputs xs

theorem trace_append (step : Acc → Int → Int → Acc) (a : Acc) (xs ys : Trace) :
    execute step a (xs ++ ys) = execute step (execute step a xs) ys := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih (step a x.1 x.2)

theorem trace_telescope (step : Acc → Int → Int → Acc) (total : Acc → Int)
    (law : ∀ a x s, total (step a x s) = total a + x) (a : Acc) (xs : Trace) :
    total (execute step a xs) = total a + inputs xs := by
  induction xs generalizing a with
  | nil => exact (iadd_zero _).symm
  | cons x xs ih =>
    rw [execute, ih, law, iadd_assoc, inputs]

theorem kahan_telescope (a : Acc) (xs : Trace) :
    kTotal (execute kahan a xs) = kTotal a + inputs xs :=
  trace_telescope kahan kTotal kahan_step a xs

theorem neumaier_telescope (a : Acc) (xs : Trace) :
    nTotal (execute neumaier a xs) = nTotal a + inputs xs :=
  trace_telescope neumaier nTotal neumaier_step a xs

theorem zero_drift (a b : Acc) (xs ys : Trace) (h : kTotal a = nTotal b)
    (e : inputs xs = inputs ys) :
    kTotal (execute kahan a xs) = nTotal (execute neumaier b ys) := by
  rw [kahan_telescope, neumaier_telescope, h, e]

theorem block_swap_drift (a : Acc) (xs ys : Trace) :
    nTotal (execute neumaier a (xs ++ ys)) = nTotal (execute neumaier a (ys ++ xs)) := by
  rw [trace_append, trace_append, neumaier_telescope, neumaier_telescope,
      neumaier_telescope, neumaier_telescope, iadd_assoc, iadd_assoc, iadd_comm (inputs xs)]

/-! ## Causal rows and diagonal blocks -/

def causal (i j : Nat) (x : Int) := if j ≤ i then x else 0

theorem causal_past {i j : Nat} (x : Int) (h : j ≤ i) : causal i j x = x := by
  rw [causal, ite_eq_left h]

theorem causal_future {i j : Nat} (x : Int) (h : i < j) : causal i j x = 0 := by
  rw [causal, ite_eq_right (Nat.not_le.mpr h)]

theorem causal_diagonal (i : Nat) (x : Int) : causal i i x = x :=
  causal_past x (Nat.le_refl i)

theorem causal_add (i j : Nat) (x y : Int) :
    causal i j (x+y) = causal i j x + causal i j y := by
  unfold causal
  by_cases h : j ≤ i
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]; rfl

theorem causal_project (i j : Nat) (x : Int) : causal i j (causal i j x) = causal i j x := by
  by_cases h : j ≤ i
  · exact causal_past _ h
  · unfold causal; rw [ite_eq_right h, ite_eq_right h]

theorem causal_intersect (i k j : Nat) (x : Int) :
    causal i j (causal k j x) = causal (min i k) j x := by
  by_cases h : j ≤ i
  · rw [causal_past _ h]
    by_cases g : j ≤ k
    · rw [causal_past _ g, causal_past _ (floor_glb h g)]
    · rw [causal_future _ (Nat.lt_of_not_ge g),
          causal_future _ (Nat.lt_of_not_ge (fun a => g (Nat.le_trans a
            (by rw [floor_swap]; exact floor_bound _ _))))]
  · rw [causal_future _ (Nat.lt_of_not_ge h),
        causal_future _ (Nat.lt_of_not_ge (fun a => h (Nat.le_trans a (floor_bound _ _))))]

theorem causal_product {i k : Nat} (j : Nat) (x y : Int) (h : i < k) :
    causal i j x * causal j k y = 0 := by
  by_cases g : j ≤ i
  · rw [causal_future y (Nat.lt_of_le_of_lt g h), imul_zero]
  · rw [causal_future x (Nat.lt_of_not_ge g), izero_mul]

def diagonal (p q i j : Nat) (x : Int) := if p = q then causal i j x else 0

theorem within_block (p i j : Nat) (x : Int) : diagonal p p i j x = causal i j x := by
  rw [diagonal, ite_eq_left rfl]

theorem cross_block {p q : Nat} (i j : Nat) (x : Int) (h : p ≠ q) :
    diagonal p q i j x = 0 := by rw [diagonal, ite_eq_right h]

theorem diagonal_product {p r : Nat} (q i j k : Nat) (x y : Int) (h : p ≠ r) :
    diagonal p q i j x * diagonal q r j k y = 0 := by
  by_cases e : p = q
  · subst q; rw [cross_block _ _ _ h, imul_zero]
  · rw [cross_block _ _ _ e, izero_mul]

def rows (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => rows f n + f n

theorem rows_partition (f : Nat → Int) (n m : Nat) :
    rows f (n+m) = rows f n + rows (fun j => f (n+j)) m := by
  induction m with
  | zero => exact (iadd_zero _).symm
  | succ m ih => rw [Nat.add_succ, rows, ih, rows, iadd_assoc]

theorem rows_agree {f g : Nat → Int} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    rows f n = rows g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rows, rows, ih (fun i hi => h i (Nat.le.step hi)), h n (Nat.le_refl _)]

theorem causal_prefix (f : Nat → Int) (i : Nat) :
    rows (fun j => causal i j (f j)) (i+1) = rows f (i+1) :=
  rows_agree _ (fun _ h => causal_past _ (Nat.le_of_succ_le_succ h))

theorem causal_tail (f : Nat → Int) (i k : Nat) :
    rows (fun j => causal i j (f j)) (i+1+k) = rows f (i+1) := by
  induction k with
  | zero => exact causal_prefix _ _
  | succ k ih =>
    rw [Nat.add_succ, rows, ih, causal_future _ (Nat.le_add_right (i+1) k), iadd_zero]

theorem rows_linear (f g : Nat → Int) (k : Int) (n : Nat) :
    rows (fun i => f i+k*g i) n = rows f n + k*rows g n := by
  induction n with
  | zero => rw [rows, rows, rows, imul_zero, iadd_zero]
  | succ n ih =>
    rw [rows, ih, rows, rows, imul_add, iadd_four_swap]

end ExactCert3.Online
