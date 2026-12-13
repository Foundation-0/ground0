-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Periodic Arakawa and MAC stencils, rotating flows and Rossby waves

The integer arithmetic and polynomial normaliser are adapted from
KalmanJosephSchurCore in exact-cert-foundations-4-lean. All five modules use
this local arithmetic so that they can be replayed from Init alone.
-/

namespace ExactCert5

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

end ExactCert5

namespace ExactCert5.Fluid
open Finite PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-! ## Periodic quadrature

The two axes have the same period. The list fixes the exact order of
summation. The seam identities are proved for both concrete cycles.
-/

structure Cycle (I : Type) where
  cells : List I
  next : I → I
  prev : I → I
  pn : ∀ i, prev (next i) = i
  np : ∀ i, next (prev i) = i
  shift : ∀ f : I → Int, total cells (fun i => f (next i)) = total cells f

inductive Three where
  | a | b | c

inductive Four where
  | a | b | c | d

def tri : Cycle Three where
  cells := [.a,.b,.c]
  next := fun | .a => .b | .b => .c | .c => .a
  prev := fun | .a => .c | .b => .a | .c => .b
  pn := by intro i; cases i <;> rfl
  np := by intro i; cases i <;> rfl
  shift := by
    intro f
    change f .b + (f .c + (f .a + 0)) = f .a + (f .b + (f .c + 0))
    rw [iadd_zero, iadd_zero, ← iadd_assoc, iadd_comm _ (f .a)]

def quad : Cycle Four where
  cells := [.a,.b,.c,.d]
  next := fun | .a => .b | .b => .c | .c => .d | .d => .a
  prev := fun | .a => .d | .b => .a | .c => .b | .d => .c
  pn := by intro i; cases i <;> rfl
  np := by intro i; cases i <;> rfl
  shift := by
    intro f
    change f .b + (f .c + (f .d + (f .a + 0))) = f .a + (f .b + (f .c + (f .d + 0)))
    rw [iadd_zero, iadd_zero, ← iadd_assoc (f .c), ← iadd_assoc, iadd_comm _ (f .a)]

variable {I : Type}
abbrev Site (I : Type) := I × I
abbrev Field (I : Type) := Site I → Int
variable (g : Cycle I)

def area (f : Field I) := total g.cells fun i => total g.cells fun j => f (i,j)
def pair (f h : Field I) := area g fun t => f t * h t

def row3 (f : Field Three) (i : Three) := f (i,.a) + (f (i,.b) + f (i,.c))
def row4 (f : Field Four) (i : Four) := f (i,.a) + (f (i,.b) + (f (i,.c) + f (i,.d)))

theorem quadrature3 (f : Field Three) :
    area tri f = row3 f .a + (row3 f .b + row3 f .c) := by
  dsimp only [area, tri, total, row3]
  rw [iadd_zero, iadd_zero, iadd_zero, iadd_zero]

theorem quadrature4 (f : Field Four) :
    area quad f = row4 f .a + (row4 f .b + (row4 f .c + row4 f .d)) := by
  dsimp only [area, quad, total, row4]
  rw [iadd_zero, iadd_zero, iadd_zero, iadd_zero, iadd_zero]

theorem area_congr {f h : Field I} (e : ∀ t, f t = h t) : area g f = area g h :=
  total_congr _ fun _ => total_congr _ fun _ => e _

theorem area_add (f h : Field I) :
    area g (fun t => f t + h t) = area g f + area g h := by
  unfold area
  rw [← total_add]
  exact total_congr _ fun _ => total_add _ _ _

theorem area_scale (c : Int) (f : Field I) :
    area g (fun t => c * f t) = c * area g f := by
  unfold area
  rw [← total_scale]
  exact total_congr _ fun _ => total_scale _ _ _

theorem area_zero : area g (fun _ => 0) = 0 :=
  (total_congr g.cells (g := fun _ => 0) (fun _ => total_zero g.cells)).trans (total_zero _)

theorem area_sub (f h : Field I) :
    area g (fun t => f t - h t) = area g f - area g h := by
  have e (a b : Int) : a-b = a + (-1)*b := by rw [ineg_mul, ione_mul, Int.sub_eq_add_neg]
  rw [area_congr g (fun t => e (f t) (h t)), area_add, area_scale, ← e]

theorem area_nonneg {f : Field I} (h : ∀ t, 0 ≤ f t) : 0 ≤ area g f := by
  rw [← area_zero g]
  exact total_mono _ fun _ => total_mono _ fun _ => h _

theorem pair_swap (f h : Field I) : pair g f h = pair g h f := area_congr g fun _ => imul_comm _ _

theorem pair_nonneg (f : Field I) : 0 ≤ pair g f f :=
  area_nonneg g fun _ => isq_nonneg_af _

theorem pair_add (f h k : Field I) :
    pair g f (fun t => h t + k t) = pair g f h + pair g f k :=
  (area_congr g (fun t => imul_add (f t) (h t) (k t))).trans (area_add g _ _)

theorem pair_sub (f h k : Field I) :
    pair g f (fun t => h t - k t) = pair g f h - pair g f k :=
  (area_congr g (fun t => imul_sub (f t) (h t) (k t))).trans (area_sub g _ _)

theorem pair_unit (f : Field I) : pair g (fun _ => 1) f = area g f :=
  area_congr g fun _ => ione_mul _

theorem pair_null (f : Field I) : pair g f (fun _ => 0) = 0 :=
  (area_congr g (fun t => imul_zero (f t))).trans (area_zero g)

theorem pair_move (f h k : Field I) :
    pair g f (fun t => h t * k t) = pair g h (fun t => f t * k t) := by
  apply area_congr
  intro t
  rw [← imul_assoc, imul_comm (f t), imul_assoc]

structure Axis (grid : Cycle I) where
  up : Site I → Site I
  dn : Site I → Site I
  du : ∀ t, dn (up t) = t
  ud : ∀ t, up (dn t) = t
  shift : ∀ f, area grid (fun t => f (up t)) = area grid f

def east : Axis g where
  up t := (g.next t.1, t.2)
  dn t := (g.prev t.1, t.2)
  du := by intro t; dsimp; rw [g.pn]
  ud := by intro t; dsimp; rw [g.np]
  shift f := g.shift fun i => total g.cells fun j => f (i,j)

def north : Axis g where
  up t := (t.1, g.next t.2)
  dn t := (t.1, g.prev t.2)
  du := by intro t; dsimp; rw [g.pn]
  ud := by intro t; dsimp; rw [g.np]
  shift f := total_congr _ fun i => g.shift fun j => f (i,j)

variable {g} (s : Axis g) (f h k : Field I) (t : Site I)

def forward (u : Field I) (i : Site I) := u (s.up i) - u i
def backward (u : Field I) (i : Site I) := u i - u (s.dn i)
def central (u : Field I) (i : Site I) := u (s.up i) - u (s.dn i)

theorem reverse_shift : area g (fun i => f (s.dn i)) = area g f := by
  rw [← s.shift (fun i => f (s.dn i))]
  exact area_congr g fun i => congrArg f (s.du i)

theorem shift_adjoint :
    pair g f (fun i => h (s.up i)) = pair g (fun i => f (s.dn i)) h := by
  unfold pair
  rw [← s.shift (fun i => f (s.dn i) * h i)]
  apply area_congr
  intro i
  rw [s.du]

theorem backward_adjoint :
    pair g f (fun i => h (s.dn i)) = pair g (fun i => f (s.up i)) h := by
  rw [pair_swap, ← shift_adjoint, pair_swap]

theorem forward_total : area g (forward s f) = 0 := by
  unfold forward
  rw [area_sub, s.shift, isub_self]

theorem backward_total : area g (backward s f) = 0 := by
  unfold backward
  rw [area_sub, reverse_shift, isub_self]

theorem central_total : area g (central s f) = 0 := by
  unfold central
  rw [area_sub, s.shift, reverse_shift, isub_self]

theorem face_reindex : backward s f (s.up t) = forward s f t := by
  unfold backward forward
  rw [s.du]

theorem split_derivative : central s f t = forward s f t + backward s f t := by
  unfold central forward backward
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc,
    ← iadd_assoc (-(f t)), iadd_neg_left, izero_add]

theorem central_add :
    central s (fun i => f i + h i) t = central s f t + central s h t := by
  unfold central
  rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rfl

theorem central_scale (c : Int) : central s (fun i => c*f i) t = c*central s f t :=
  (imul_sub _ _ _).symm

theorem central_const (c : Int) : central s (fun _ => c) t = 0 := isub_self _

theorem forward_product :
    forward s (fun i => f i*h i) t = f (s.up t)*forward s h t + forward s f t*h t := by
  unfold forward
  rw [imul_sub, isub_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    iadd_assoc, ← iadd_assoc (-(f (s.up t)*h t)), iadd_neg_left, izero_add]

theorem neg_sub (a b : Int) : -(a-b) = b-a := by
  rw [Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]
  rfl

theorem forward_parts : pair g f (forward s h) = -pair g (backward s f) h := by
  unfold forward backward
  rw [pair_sub, shift_adjoint, pair_swap _ (fun i => _ - _) h, pair_sub, neg_sub,
    pair_swap g h f, pair_swap g h]

theorem central_parts : pair g f (central s h) = -pair g h (central s f) := by
  unfold central
  rw [pair_sub, shift_adjoint, backward_adjoint, pair_sub, neg_sub, pair_swap g h, pair_swap g h]

theorem central_work : pair g f (central s f) = 0 := by
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [itwo_mul, imul_zero]
  exact (congrArg (pair g f (central s f) + ·) (central_parts s f f)).trans (iadd_neg_right _)

variable (g)

def dx := central (east g)
def dy := central (north g)

theorem mixed_partials : dx g (dy g f) t = dy g (dx g f) t := by
  unfold dx dy central
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap, ← ineg_add]
  rfl

theorem curl_grad : dx g (dy g f) t - dy g (dx g f) t = 0 := by
  rw [mixed_partials, isub_self]

/-! ## The three forms of the Arakawa Jacobian

With the factor 12 Δx Δy cleared, add the centred product and the two
oriented fluxes. Moving a flux onto the test function gives a cyclic
permutation of the same three-field product.
-/

def adv (p z : Field I) (i : Site I) := dx g p i * dy g z i - dy g p i * dx g z i
def flux (p z : Field I) (i : Site I) :=
  dx g (fun j => p j * dy g z j) i - dy g (fun j => p j * dx g z j) i
def jac (p z : Field I) (i : Site I) := adv g p z i + (flux g p z i - flux g z p i)

def stencil (e w n s ne nw se sw E W N S NE NW SE SW : Int) :=
  (e-w)*(N-S) - (n-s)*(E-W) +
  ((e*(NE-SE) - w*(NW-SW) - (n*(NE-NW) - s*(SE-SW))) -
   (E*(ne-se) - W*(nw-sw) - (N*(ne-nw) - S*(se-sw))))

theorem nine_point (x y : I) :
    jac g f h (x,y) =
      stencil (f (g.next x,y)) (f (g.prev x,y)) (f (x,g.next y)) (f (x,g.prev y))
        (f (g.next x,g.next y)) (f (g.prev x,g.next y))
        (f (g.next x,g.prev y)) (f (g.prev x,g.prev y))
        (h (g.next x,y)) (h (g.prev x,y)) (h (x,g.next y)) (h (x,g.prev y))
        (h (g.next x,g.next y)) (h (g.prev x,g.next y))
        (h (g.next x,g.prev y)) (h (g.prev x,g.prev y)) := rfl

theorem adv_skew : adv g f h t = -adv g h f t := by
  unfold adv
  rw [neg_sub, imul_comm (dy g h t), imul_comm (dx g h t)]

theorem adv_self : adv g f f t = 0 := by unfold adv; rw [imul_comm, isub_self]

theorem jac_skew : jac g f h t = -jac g h f t := by
  unfold jac
  rw [ineg_add, neg_sub, adv_skew]

theorem jac_self : jac g f f t = 0 := by unfold jac; rw [adv_self, isub_self, iadd_zero]

theorem adv_const (c : Int) : adv g f (fun _ => c) t = 0 := by
  unfold adv dx dy
  rw [central_const, central_const, imul_zero, imul_zero, isub_self]

theorem flux_const_right (c : Int) : flux g f (fun _ => c) t = 0 := by
  dsimp only [flux, dx, dy, central]
  rw [isub_self c, imul_zero, imul_zero, imul_zero, imul_zero, isub_self]

theorem flux_const_left (c : Int) : flux g (fun _ => c) f t = 0 := by
  unfold flux dx dy
  rw [central_scale, central_scale, ← imul_sub]
  change c * (dx g (dy g f) t - dy g (dx g f) t) = 0
  rw [curl_grad, imul_zero]

theorem jac_const (c : Int) : jac g f (fun _ => c) t = 0 := by
  unfold jac
  rw [adv_const, flux_const_right, flux_const_left, isub_self, iadd_zero]

theorem flux_total : area g (flux g f h) = 0 := by
  unfold flux dx dy
  rw [area_sub, central_total, central_total, isub_self]

theorem mixed_pair : pair g (dx g f) (dy g h) = pair g (dy g f) (dx g h) := by
  rw [pair_swap, pair_swap g (dy g f)]
  unfold dx dy
  rw [central_parts, central_parts (north g) (central (east g) h)]
  exact congrArg Neg.neg (area_congr g fun i => congrArg (f i * ·) (mixed_partials g h i))

theorem adv_total : area g (adv g f h) = 0 := by
  unfold adv
  rw [area_sub]
  exact isub_eq_zero_iff.mpr (mixed_pair g f h)

theorem total_vorticity : area g (jac g f h) = 0 := by
  unfold jac
  rw [area_add, area_sub, adv_total, flux_total, flux_total, isub_self, iadd_zero]

theorem flux_transfer : pair g f (flux g h k) = pair g h (adv g k f) := by
  unfold flux adv dx dy
  rw [pair_sub, central_parts, central_parts (north g) f, pair_sub,
    pair_move g h, pair_move g h (central (north g) k)]
  unfold pair
  have e (a b : Int) : -a - -b = b-a := by
    rw [Int.sub_eq_add_neg, ineg_neg, iadd_comm]; rfl
  rw [e]
  congr 1 <;> apply area_congr <;> intro i <;> dsimp only <;> rw [imul_comm (h i), imul_assoc]

theorem adv_pair_skew : pair g f (adv g h k) = -pair g f (adv g k h) := by
  unfold adv
  rw [pair_sub, pair_sub g f (fun i => dx g k i * dy g h i), neg_sub]
  congr 1 <;> apply area_congr <;> intro i <;> dsimp only <;> rw [imul_comm (dx g _ i)]

theorem jac_trilinear :
    pair g f (jac g h k) = pair g f (adv g h k) + (pair g h (adv g k f) + pair g k (adv g f h)) := by
  unfold jac
  rw [pair_add, pair_sub, flux_transfer, flux_transfer, adv_pair_skew g k h,
    Int.sub_eq_add_neg, ineg_neg]

theorem jac_cyclic : pair g f (jac g h k) = pair g h (jac g k f) := by
  rw [jac_trilinear, jac_trilinear g h, iadd_comm, iadd_assoc]

theorem jac_pair_skew : pair g f (jac g h k) = -pair g f (jac g k h) := by
  rw [jac_trilinear, jac_trilinear g f k, ineg_add, ineg_add, ← adv_pair_skew,
    ← adv_pair_skew, ← adv_pair_skew, iadd_comm (pair g k _)]

theorem kinetic_energy : pair g f (jac g f h) = 0 := by
  rw [jac_cyclic, jac_cyclic g f h]
  exact (area_congr g fun i => congrArg (h i * ·) (jac_self g f i)).trans (pair_null g h)

theorem enstrophy : pair g h (jac g f h) = 0 := by
  rw [jac_pair_skew, kinetic_energy]
  rfl

theorem linear_invariant (a b : Int) :
    pair g (fun i => a*f i + b*h i) (jac g f h) = 0 := by
  have e (u v z : Int) : (a*u+b*v)*z = a*(u*z)+b*(v*z) := by
    rw [iadd_mul, imul_assoc, imul_assoc]
  unfold pair
  rw [area_congr g (fun i => e (f i) (h i) (jac g f h i)), area_add, area_scale, area_scale]
  change a*pair g f (jac g f h) + b*pair g h (jac g f h) = 0
  rw [kinetic_energy, enstrophy, imul_zero, imul_zero, iadd_zero]

theorem vorticity3 (p z : Field Three) : area tri (jac tri p z) = 0 := total_vorticity tri p z
theorem energy3 (p z : Field Three) : pair tri p (jac tri p z) = 0 := kinetic_energy tri p z
theorem enstrophy3 (p z : Field Three) : pair tri z (jac tri p z) = 0 := enstrophy tri p z

theorem vorticity4 (p z : Field Four) : area quad (jac quad p z) = 0 := total_vorticity quad p z
theorem energy4 (p z : Field Four) : pair quad p (jac quad p z) = 0 := kinetic_energy quad p z
theorem enstrophy4 (p z : Field Four) : pair quad z (jac quad p z) = 0 := enstrophy quad p z

theorem adv_linear (a : Int) : adv g (fun i => a*f i) h t = a*adv g f h t := by
  unfold adv dx dy
  rw [central_scale, central_scale, imul_assoc, imul_assoc a (central (north g) f t), imul_sub]

theorem flux_linear (a : Int) : flux g (fun i => a*f i) h t = a*flux g f h t := by
  dsimp only [flux, dx, dy, central]
  repeat rw [imul_assoc a]
  repeat rw [← imul_sub a]

theorem flux_linear_right (a : Int) : flux g h (fun i => a*f i) t = a*flux g h f t := by
  have e (x y z : Int) : x*(a*y-a*z) = a*(x*(y-z)) := by
    rw [← imul_sub, ← imul_assoc, imul_comm x, imul_assoc]
  dsimp only [flux, dx, dy, central]
  repeat rw [e]
  repeat rw [← imul_sub a]

theorem jac_linear (a : Int) : jac g (fun i => a*f i) h t = a*jac g f h t := by
  unfold jac
  rw [adv_linear, flux_linear, flux_linear_right, imul_add, imul_sub]

theorem jac_linear_right (a : Int) : jac g h (fun i => a*f i) t = a*jac g h f t := by
  rw [jac_skew, jac_linear, jac_skew g f, imul_neg, ineg_neg]

theorem midpoint_enstrophy (a : Int)
    (e : ∀ i, h i - k i = a*jac g f (fun j => h j + k j) i) :
    pair g h h = pair g k k := by
  have d (i : Site I) : h i*h i-k i*k i = a*((h i+k i)*jac g f (fun j => h j+k j) i) := by
    have p (x y : Int) : x*x-y*y = (x+y)*(x-y) :=
      poly_eq_of_norm (values [x,y])
        (var 0*var 0-var 1*var 1)
        ((var 0+var 1)*(var 0-var 1)) rfl
    rw [p, e, ← imul_assoc, imul_comm _ a, imul_assoc]
  apply isub_eq_zero_iff.mp
  unfold pair
  rw [← area_sub, area_congr g d, area_scale]
  exact (congrArg (a * ·) (enstrophy g f (fun i => h i + k i))).trans (imul_zero a)

/-! ## Staggered faces and the pressure projection

Each site owns the face on its positive side in each direction.
The divergence uses incoming values from the predecessor sites.
-/

structure Faces (I : Type) where
  x : Field I
  y : Field I

variable (u v w : Faces I)

def grad (p : Field I) : Faces I := ⟨forward (east g) p, forward (north g) p⟩
def div (a : Faces I) (i : Site I) := backward (east g) a.x i + backward (north g) a.y i
def sol (a : Faces I) := ∀ i, div g a i = 0
def lap (p : Field I) := div g (grad g p)
def stream (p : Field I) : Faces I :=
  ⟨backward (north g) p, fun i => -(backward (east g) p i)⟩
def inner (a b : Faces I) := pair g a.x b.x + pair g a.y b.y
def normSq (a : Faces I) := inner g a a
def plus (a b : Faces I) : Faces I := ⟨fun i => a.x i + b.x i, fun i => a.y i + b.y i⟩
def scale (c : Int) (a : Faces I) : Faces I := ⟨fun i => c*a.x i, fun i => c*a.y i⟩
def minus (a b : Faces I) := plus a (scale (-1) b)

theorem divergence_total : area g (div g u) = 0 := by
  unfold div
  rw [area_add, backward_total, backward_total, iadd_zero]

theorem lap_mean : area g (lap g f) = 0 := divergence_total g _

theorem lap_five_point :
    lap g f t = (f ((east g).up t) + f ((east g).dn t)) +
      (f ((north g).up t) + f ((north g).dn t)) - 4*f t := by
  dsimp only [lap, div, grad, backward, forward]
  rw [(east g).ud, (north g).ud]
  have e (a b c d p : Int) :
      (a-p-(p-b)) + (c-p-(p-d)) = (a+b)+(c+d)-4*p :=
    poly_eq_of_norm (values [a,b,c,d,p])
        ((var 0-var 4-(var 4-var 1)) + (var 2-var 4-(var 4-var 3)))
        ((var 0+var 1)+(var 2+var 3)-4*var 4) rfl
  exact e _ _ _ _ _

theorem stream_solenoidal : sol g (stream g f) := by
  intro i
  dsimp only [div, stream, backward]
  have e (a b c d : Int) : a-b-(c-d) + (-(a-c) - -(b-d)) = 0 :=
    poly_eq_of_norm (values [a,b,c,d])
        (var 0-var 1-(var 2-var 3) + (-(var 0-var 2) - -(var 1-var 3)))
        (0) rfl
  exact e _ _ _ _

theorem div_add : div g (plus u v) t = div g u t + div g v t := by
  dsimp only [div, plus, backward]
  have e (a b c d : Int) : a+b-(c+d) = (a-c)+(b-d) := by
    rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap]; rfl
  rw [e, e, iadd_four_swap]

theorem div_scale (c : Int) : div g (scale c u) t = c*div g u t := by
  dsimp only [div, scale, backward]
  rw [← imul_sub, ← imul_sub, imul_add]

theorem div_sub : div g (minus u v) t = div g u t - div g v t := by
  unfold minus
  rw [div_add, div_scale, ineg_mul, ione_mul]; rfl

theorem sol_add (a : sol g u) (b : sol g v) : sol g (plus u v) := by
  intro i
  rw [div_add, a, b, iadd_zero]

theorem sol_sub (a : sol g u) (b : sol g v) : sol g (minus u v) := by
  intro i
  rw [div_sub, a, b, isub_self]

theorem sol_scale (c : Int) (a : sol g u) : sol g (scale c u) := by
  intro i
  rw [div_scale, a, imul_zero]

theorem poisson_projection : sol g (minus u (grad g f)) ↔ ∀ i, div g u i = lap g f i := by
  constructor
  · intro a i
    exact isub_eq_zero_iff.mp ((div_sub g i u (grad g f)).symm.trans (a i))
  · intro a i
    exact (div_sub g i u (grad g f)).trans (isub_eq_zero_iff.mpr (a i))

theorem inner_swap : inner g u v = inner g v u := by
  unfold inner
  rw [pair_swap g u.x, pair_swap g u.y]

theorem inner_add : inner g u (plus v w) = inner g u v + inner g u w := by
  dsimp only [inner, plus]
  rw [pair_add, pair_add, iadd_four_swap]

theorem inner_scale (c : Int) : inner g u (scale c v) = c * inner g u v := by
  have e (p q : Field I) : pair g p (fun i => c*q i) = c*pair g p q := by
    unfold pair
    rw [← area_scale]
    apply area_congr
    intro i
    dsimp only
    rw [← imul_assoc, imul_comm (p i), imul_assoc]
  dsimp only [inner, scale]
  rw [e, e, imul_add]

theorem inner_sub : inner g u (minus v w) = inner g u v - inner g u w := by
  unfold minus
  rw [inner_add, inner_scale, ineg_mul, ione_mul]; rfl

theorem norm_nonneg : 0 ≤ normSq g u :=
  ile_add_nonneg (pair_nonneg g _) (pair_nonneg g _)

theorem norm_add :
    normSq g (plus u v) = normSq g u + normSq g v + 2 * inner g u v := by
  unfold normSq
  rw [inner_add, inner_swap g (plus u v) u, inner_swap g (plus u v) v,
    inner_add, inner_add, inner_swap g v u, itwo_mul, iadd_comm (inner g u v) (inner g v v),
    iadd_four_swap]

theorem norm_scale (c : Int) : normSq g (scale c u) = c*c*normSq g u := by
  unfold normSq
  rw [inner_scale, inner_swap, inner_scale, imul_assoc]

theorem norm_sub :
    normSq g (minus u v) = normSq g u + normSq g v - 2 * inner g u v := by
  unfold minus
  rw [norm_add, norm_scale, inner_scale, show (-1 : Int)*(-1) = 1 from rfl, ione_mul,
    ineg_mul, ione_mul, imul_neg]; rfl

theorem parallelogram :
    normSq g (plus u v) + normSq g (minus u v) = 2*(normSq g u + normSq g v) := by
  rw [norm_add, norm_sub, itwo_mul (normSq g u + normSq g v), Int.sub_eq_add_neg,
    iadd_four_swap, iadd_neg_right, iadd_zero]

theorem mac_dual : inner g u (grad g f) = -pair g (div g u) f := by
  unfold div
  dsimp only [inner, grad]
  rw [forward_parts, forward_parts, pair_swap g (fun i => _ + _) f, pair_add, ineg_add,
    pair_swap g f, pair_swap g f]

theorem pressure_work : inner g u (grad g f) + pair g (div g u) f = 0 := by
  rw [mac_dual, iadd_neg_left]

theorem orthogonal (a : sol g u) : inner g u (grad g f) = 0 := by
  rw [mac_dual, pair_swap]
  have e : pair g f (div g u) = 0 :=
    (area_congr g fun i => congrArg (f i * ·) (a i)).trans (pair_null g f)
  rw [e]; rfl

theorem stream_work : inner g (stream g h) (grad g f) = 0 :=
  orthogonal g f _ (stream_solenoidal g h)

theorem green : inner g (grad g f) (grad g h) = -pair g (lap g f) h :=
  mac_dual g h _

theorem lap_symmetric : pair g (lap g f) h = pair g f (lap g h) := by
  rw [← ineg_neg (pair g (lap g f) h), ← green, inner_swap, green, ineg_neg, pair_swap]

theorem dirichlet : pair g f (lap g f) = -normSq g (grad g f) := by
  unfold normSq
  rw [green, ineg_neg, pair_swap]

theorem lap_dissipates : pair g f (lap g f) ≤ 0 := by
  apply ile_of_sub_nonneg
  rw [dirichlet, Int.sub_eq_add_neg, izero_add, ineg_neg]
  exact norm_nonneg g _

theorem harmonic_zero_energy (a : ∀ i, lap g f i = 0) : normSq g (grad g f) = 0 :=
  orthogonal g f _ a

theorem hodge (a : sol g u) :
    normSq g (plus u (grad g f)) = normSq g u + normSq g (grad g f) := by
  rw [norm_add, orthogonal g f u a, imul_zero, iadd_zero]

theorem projection_energy (a : sol g (minus u (grad g f))) :
    normSq g u = normSq g (minus u (grad g f)) + normSq g (grad g f) := by
  have e := orthogonal g f _ a
  rw [inner_swap, inner_sub, inner_swap g (grad g f) u] at e
  rw [norm_sub, isub_eq_zero_iff.mp e]
  unfold normSq
  have p (x y : Int) : x = x+y-2*y+y := poly_eq_of_norm (values [x,y])
        (var 0)
        (var 0+var 1-2*var 1+var 1) rfl
  exact p _ _

theorem projection_contracts (a : sol g (minus u (grad g f))) :
    normSq g (minus u (grad g f)) ≤ normSq g u := by
  have b := iadd_le_iadd_af (ile_refl_af (normSq g (minus u (grad g f)))) (norm_nonneg g (grad g f))
  rw [iadd_zero, ← projection_energy g f u a] at b
  exact b

/-! ## Helmholtz–Stokes minimum dissipation

A stationary field balances viscous stress, forcing and pressure in
the weak equation. Only the pressure term needs the divergence constraint.
-/

def strain (a b : Faces I) :=
  inner g (grad g a.x) (grad g b.x) + inner g (grad g a.y) (grad g b.y)

def diss (a : Faces I) := strain g a a
def action (mu : Int) (load a : Faces I) := mu*diss g a - 2*inner g load a
def steady (mu : Int) (load a : Faces I) (p : Field I) :=
  ∀ b, mu*strain g a b = inner g load b + inner g b (grad g p)

theorem strain_symmetric : strain g u v = strain g v u := by
  unfold strain
  rw [inner_swap g (grad g u.x), inner_swap g (grad g u.y)]

theorem diss_nonneg : 0 ≤ diss g u :=
  ile_add_nonneg (norm_nonneg g (grad g u.x)) (norm_nonneg g (grad g u.y))

theorem dirichlet_add :
    normSq g (grad g (fun i => f i + h i)) =
      normSq g (grad g f) + normSq g (grad g h) + 2*inner g (grad g f) (grad g h) := by
  rw [← norm_add]
  have e (r : Axis g) :
      pair g (forward r (fun i => f i + h i)) (forward r (fun i => f i + h i)) =
        pair g (fun i => forward r f i + forward r h i) (fun i => forward r f i + forward r h i) := by
    apply area_congr
    intro i
    dsimp only [forward]
    rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
    rfl
  exact congrArg₂Add (e (east g)) (e (north g))
  where
    congrArg₂Add {a b c d : Int} (x : a = b) (y : c = d) : a + c = b + d := by rw [x, y]

theorem diss_add : diss g (plus u v) = diss g u + diss g v + 2*strain g u v := by
  change normSq g (grad g (fun i => u.x i + v.x i)) +
    normSq g (grad g (fun i => u.y i + v.y i)) = _
  rw [dirichlet_add, dirichlet_add, iadd_four_swap, iadd_four_swap (normSq _ _),
    ← imul_add]
  rfl

variable (mu : Int)

theorem steady_work (a : steady g mu u v f) (b : sol g w) :
    mu * strain g v w = inner g u w := by
  rw [a, orthogonal g f w b, iadd_zero]

theorem steady_balance (a : steady g mu u v f) (b : sol g v) :
    action g mu u v = -(mu * diss g v) := by
  unfold action diss
  rw [steady_work g f u v v mu a b, itwo_mul, Int.sub_eq_add_neg, ineg_add,
    ← iadd_assoc, iadd_neg_right, izero_add]

theorem stokes_surplus (a : steady g mu u v f) (b : sol g w) :
    action g mu u (plus v w) - action g mu u v = mu*diss g w := by
  unfold action
  rw [diss_add, inner_add, ← steady_work g f u v w mu a b]
  have e (m x y z p : Int) : m*(x+y+2*z)-2*(p+m*z)-(m*x-2*p) = m*y :=
    poly_eq_of_norm (values [m,x,y,z,p])
        (var 0*(var 1+var 2+2*var 3)-2*(var 4+var 0*var 3)-(var 0*var 1-2*var 4))
        (var 0*var 2) rfl
  exact e _ _ _ _ _

theorem stokes_minimum (a : steady g mu u v f) (b : sol g w) (c : 0 ≤ mu) :
    action g mu u v ≤ action g mu u (plus v w) := by
  apply ile_of_sub_nonneg
  rw [stokes_surplus g f u v w mu a b]
  exact imul_nonneg_af c (diss_nonneg g w)

theorem helmholtz_surplus (a : strain g u v = 0) :
    diss g (plus u v) - diss g u = diss g v := by
  rw [diss_add, a, imul_zero, iadd_zero, iadd_comm, Int.sub_eq_add_neg, iadd_assoc,
    iadd_neg_right, iadd_zero]

theorem helmholtz_minimum (a : strain g u v = 0) : diss g u ≤ diss g (plus u v) := by
  apply ile_of_sub_nonneg
  rw [helmholtz_surplus g u v a]
  exact diss_nonneg g v

/-! ## Rotation at an integer Coriolis frequency -/

theorem coriolis_work (f x y : Int) :
    x*(-f*y)+y*(f*x) = 0 :=
  poly_eq_of_norm (values [f,x,y])
    (var 1*(-var 0*var 2)+var 2*(var 0*var 1))
    (0) rfl
theorem coriolis_skew (f x y u v : Int) :
    x*(-f*v)+y*(f*u) = -(u*(-f*y)+v*(f*x)) :=
  poly_eq_of_norm (values [f,x,y,u,v])
    (var 1*(-var 0*var 4)+var 2*(var 0*var 3))
    (-(var 3*(-var 0*var 2)+var 4*(var 0*var 1))) rfl
theorem coriolis_speed (f x y : Int) :
    (-f*y)*(-f*y)+(f*x)*(f*x) = f*f*(x*x+y*y) :=
  poly_eq_of_norm (values [f,x,y])
    ((-var 0*var 2)*(-var 0*var 2)+(var 0*var 1)*(var 0*var 1))
    (var 0*var 0*(var 1*var 1+var 2*var 2)) rfl
theorem coriolis_gram (f x y u v : Int) :
    (-f*y)*(-f*v)+(f*x)*(f*u) = f*f*(x*u+y*v) :=
  poly_eq_of_norm (values [f,x,y,u,v])
    ((-var 0*var 2)*(-var 0*var 4)+(var 0*var 1)*(var 0*var 3))
    (var 0*var 0*(var 1*var 3+var 2*var 4)) rfl
theorem coriolis_torque (f x y : Int) :
    x*(f*x)-y*(-f*y) = f*(x*x+y*y) :=
  poly_eq_of_norm (values [f,x,y])
    (var 1*(var 0*var 1)-var 2*(-var 0*var 2))
    (var 0*(var 1*var 1+var 2*var 2)) rfl
theorem coriolis_square (f x : Int) :
    -f*(f*x) = -(f*f)*x :=
  poly_eq_of_norm (values [f,x])
    (-var 0*(var 0*var 1))
    (-(var 0*var 0)*var 1) rfl
theorem rotation_compose (f g x y : Int) :
    (x-g*y)-f*(y+g*x) = (1-f*g)*x-(f+g)*y :=
  poly_eq_of_norm (values [f,g,x,y])
    ((var 2-var 1*var 3)-var 0*(var 3+var 1*var 2))
    ((1-var 0*var 1)*var 2-(var 0+var 1)*var 3) rfl
theorem explicit_surplus (f x y : Int) :
    (x-f*y)*(x-f*y)+(y+f*x)*(y+f*x)-(x*x+y*y) = f*f*(x*x+y*y) :=
  poly_eq_of_norm (values [f,x,y])
    ((var 1-var 0*var 2)*(var 1-var 0*var 2)+(var 2+var 0*var 1)*(var 2+var 0*var 1)-(var 1*var 1+var 2*var 2))
    (var 0*var 0*(var 1*var 1+var 2*var 2)) rfl
theorem backward_recover (f x y : Int) :
    (x-f*y)+f*(y+f*x) = (1+f*f)*x :=
  poly_eq_of_norm (values [f,x,y])
    ((var 1-var 0*var 2)+var 0*(var 2+var 0*var 1))
    ((1+var 0*var 0)*var 1) rfl
theorem midpoint_balance (x y u v : Int) :
    u*u+v*v-(x*x+y*y) = (u+x)*(u-x)+(v+y)*(v-y) :=
  poly_eq_of_norm (values [x,y,u,v])
    (var 2*var 2+var 3*var 3-(var 0*var 0+var 1*var 1))
    ((var 2+var 0)*(var 2-var 0)+(var 3+var 1)*(var 3-var 1)) rfl

theorem explicit_growth (r x y : Int) :
    x*x+y*y ≤ (x-r*y)*(x-r*y)+(y+r*x)*(y+r*x) := by
  apply ile_of_sub_nonneg
  rw [explicit_surplus]
  exact imul_nonneg_af (isq_nonneg_af _) (ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _))

theorem midpoint_conservation (r x y a b : Int)
    (ha : a-x = -r*(b+y)) (hb : b-y = r*(a+x)) : a*a+b*b = x*x+y*y := by
  apply isub_eq_zero_iff.mp
  rw [midpoint_balance, ha, hb, coriolis_work]

def spin (r a b : Int) := (1-r*r)*a - 2*r*b
def turn (r a b : Int) := (1-r*r)*b + 2*r*a

theorem cayley_norm (r : Int) :
    (1-r*r)*(1-r*r)+2*r*(2*r) = (1+r*r)*(1+r*r) :=
  poly_eq_of_norm (values [r])
    ((1-var 0*var 0)*(1-var 0*var 0)+2*var 0*(2*var 0))
    ((1+var 0*var 0)*(1+var 0*var 0)) rfl

theorem cayley_energy (r x y : Int) :
    spin r x y * spin r x y + turn r x y * turn r x y =
      (1+r*r)*(1+r*r)*(x*x+y*y) := by
  have e (a b : Int) :
      (a*x-b*y)*(a*x-b*y)+(a*y+b*x)*(a*y+b*x) = (a*a+b*b)*(x*x+y*y) :=
    poly_eq_of_norm (values [a,b,x,y])
        ((var 0*var 2-var 1*var 3)*(var 0*var 2-var 1*var 3)+(var 0*var 3+var 1*var 2)*(var 0*var 3+var 1*
          var 2))
        ((var 0*var 0+var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl
  unfold spin turn
  rw [e, cayley_norm]

theorem cayley_reversal (r x y : Int) :
    spin (-r) (spin r x y) (turn r x y) = (1+r*r)*(1+r*r)*x := by
  have e (a b : Int) : a*(a*x-b*y)+b*(a*y+b*x) = (a*a+b*b)*x :=
    poly_eq_of_norm (values [a,b,x,y])
        (var 0*(var 0*var 2-var 1*var 3)+var 1*(var 0*var 3+var 1*var 2))
        ((var 0*var 0+var 1*var 1)*var 2) rfl
  unfold spin turn
  rw [ineg_mul, imul_neg, ineg_neg, imul_neg, ineg_mul, Int.sub_eq_add_neg, ineg_neg, e,
    cayley_norm]

def coriolis (r : Field I) (a : Faces I) : Faces I :=
  ⟨fun i => -r i*a.y i, fun i => r i*a.x i⟩

theorem rotation_work : inner g u (coriolis f u) = 0 := by
  dsimp only [inner, pair, coriolis]
  rw [← area_add]
  exact (area_congr g (fun i => coriolis_work (f i) (u.x i) (u.y i))).trans (area_zero g)

theorem rotating_balance (a : sol g u) :
    inner g u (plus (grad g f) (coriolis h u)) = 0 := by
  rw [inner_add, orthogonal g f u a, rotation_work, iadd_zero]

theorem geostrophic_work (a : ∀ i, forward (east g) f i = h i * u.y i)
    (b : ∀ i, forward (north g) f i = -h i * u.x i) : inner g u (grad g f) = 0 := by
  dsimp only [inner, pair, grad]
  rw [← area_add]
  refine (area_congr g (h := fun _ => 0) ?_).trans (area_zero g)
  intro i
  rw [a, b, iadd_comm, coriolis_work]

theorem cayley_regular (r : Int) : 0 < 1+r*r :=
  ilt_add_pos_nonneg (by decide) (isq_nonneg_af r)

/-! ## Rossby dispersion

Write R for inverse deformation radius, and H = k² + l² + R².
The frequency and phase numerators have denominator H. Group velocity
components have denominator H². A positive beta gives the sign convention.
-/

def transverse (l r : Int) := l*l+r*r
def denom (k l r : Int) := k*k + transverse l r
def omegaNum (β k : Int) := -β*k
def phaseNum (β : Int) := -β
def groupX (β k l r : Int) := β*(k*k - transverse l r)
def groupY (β k l : Int) := 2*β*k*l

variable (β kx l r : Int)

theorem transverse_nonneg : 0 ≤ transverse l r :=
  ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

theorem denom_nonneg : 0 ≤ denom kx l r :=
  ile_add_nonneg (isq_nonneg_af _) (transverse_nonneg l r)

theorem zonal_regular (hk : kx ≠ 0) : 0 < denom kx l r :=
  ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hk) (transverse_nonneg l r)

theorem deformed_regular (hr : r ≠ 0) : 0 < denom kx l r :=
  ilt_add_nonneg_pos (isq_nonneg_af _)
    (ilt_add_nonneg_pos (isq_nonneg_af _) (isq_pos_of_ne_zero_af hr))

theorem meridional_regular (hl : l ≠ 0) : 0 < denom kx l r :=
  ilt_add_nonneg_pos (isq_nonneg_af _)
    (ilt_add_pos_nonneg (isq_pos_of_ne_zero_af hl) (isq_nonneg_af _))

theorem rossby_dispersion : omegaNum β kx + β*kx = 0 := by
  unfold omegaNum
  rw [ineg_mul, iadd_neg_left]

theorem rossby_odd : omegaNum β (-kx) = -omegaNum β kx := imul_neg _ _

theorem phase_relation : kx * phaseNum β = omegaNum β kx := imul_comm _ _

theorem zonal_even : groupX β (-kx) l r = groupX β kx l r := by
  unfold groupX
  rw [ineg_mul, imul_neg, ineg_neg]

theorem meridional_odd : groupY β kx (-l) = -groupY β kx l := imul_neg _ _

theorem beta_reversal : groupX (-β) kx l r = -groupX β kx l r := ineg_mul _ _

theorem negative_gap {a b : Int} (h : a < b) : 0 < b-a := by
  rcases (ilt_iff_exists_succ a b).mp h with ⟨n,e⟩
  apply (ilt_iff_exists_succ _ _).mpr
  exact ⟨n, by rw [e, Int.sub_eq_add_neg, iadd_comm a, iadd_assoc, iadd_neg_right, iadd_zero, izero_add]⟩

theorem negative_of_pos {a : Int} (h : 0 < a) : -a < 0 := by
  rcases (ilt_iff_exists_succ _ _).mp h with ⟨n,e⟩
  rw [izero_add] at e
  exact (ilt_iff_exists_succ _ _).mpr ⟨n, by rw [e, iadd_neg_left]⟩

theorem westward (hb : 0 < β) : phaseNum β < 0 := negative_of_pos hb

theorem phase_opposes_wave (hb : 0 < β) (hk : kx ≠ 0) : omegaNum β kx * kx < 0 := by
  unfold omegaNum
  rw [imul_assoc, ineg_mul]
  exact negative_of_pos (imul_pos_af hb (isq_pos_of_ne_zero_af hk))

theorem zonal_quotient :
    -β*denom kx l r - omegaNum β kx*(2*kx) = groupX β kx l r := by
  have e (b x t : Int) : -b*(x*x+t)-(-b*x)*(2*x) = b*(x*x-t) :=
    poly_eq_of_norm (values [b,x,t])
        (-var 0*(var 1*var 1+var 2)-(-var 0*var 1)*(2*var 1))
        (var 0*(var 1*var 1-var 2)) rfl
  exact e _ _ _

theorem meridional_quotient : -(omegaNum β kx*(2*l)) = groupY β kx l := by
  have e (b x y : Int) : -(-b*x*(2*y)) = 2*b*x*y := poly_eq_of_norm (values [b,x,y])
        (-(-var 0*var 1*(2*var 2)))
        (2*var 0*var 1*var 2) rfl
  exact e _ _ _

theorem short_eastward (hb : 0 < β) (hk : transverse l r < kx*kx) :
    0 < groupX β kx l r := imul_pos_af hb (negative_gap hk)

theorem long_westward (hb : 0 < β) (hk : kx*kx < transverse l r) :
    groupX β kx l r < 0 := by
  unfold groupX
  rw [← neg_sub, imul_neg]
  exact negative_of_pos (imul_pos_af hb (negative_gap hk))

theorem critical_zonal (hb : β ≠ 0) :
    groupX β kx l r = 0 ↔ kx*kx = transverse l r := by
  constructor
  · intro e
    exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af hb (e.trans (imul_zero β).symm))
  · intro e
    unfold groupX
    rw [e, isub_self, imul_zero]

theorem meridional_north (hb : 0 < β) (h : 0 < kx*l) : 0 < groupY β kx l := by
  unfold groupY
  rw [imul_assoc]
  exact imul_pos_af (imul_pos_af (by decide) hb) h

theorem phase_group_gap :
    groupX β kx l r - phaseNum β * denom kx l r = 2*β*(kx*kx) := by
  have e (b x t : Int) : b*(x-t)-(-b)*(x+t) = 2*b*x := poly_eq_of_norm (values [b,x,t])
        (var 0*(var 1-var 2)-(-var 0)*(var 1+var 2))
        (2*var 0*var 1) rfl
  exact e _ _ _

theorem phase_group_sum :
    groupX β kx l r + phaseNum β * denom kx l r = -(2*β*transverse l r) := by
  have e (b x t : Int) : b*(x-t)+(-b)*(x+t) = -(2*b*t) := poly_eq_of_norm (values [b,x,t])
        (var 0*(var 1-var 2)+(-var 0)*(var 1+var 2))
        (-(2*var 0*var 2)) rfl
  exact e _ _ _

theorem phase_lower (hb : 0 ≤ β) : phaseNum β * denom kx l r ≤ groupX β kx l r := by
  apply ile_of_sub_nonneg
  rw [phase_group_gap]
  exact imul_nonneg_af (imul_nonneg_af (by decide) hb) (isq_nonneg_af _)

theorem phase_upper (hb : 0 ≤ β) : groupX β kx l r ≤ β * denom kx l r := by
  apply ile_of_sub_nonneg
  have e := phase_group_sum β kx l r
  unfold phaseNum at e
  rw [ineg_mul, ← Int.sub_eq_add_neg] at e
  rw [← neg_sub, e, ineg_neg]
  exact imul_nonneg_af (imul_nonneg_af (by decide) hb) (transverse_nonneg l r)

theorem group_norm :
    (β*denom kx l r)*(β*denom kx l r) -
      (groupX β kx l r*groupX β kx l r + groupY β kx l*groupY β kx l) =
        (2*β*kx*r)*(2*β*kx*r) := by
  have e (b x y z : Int) :
      (b*(x*x+(y*y+z*z)))*(b*(x*x+(y*y+z*z))) -
        (b*(x*x-(y*y+z*z))*(b*(x*x-(y*y+z*z))) + 2*b*x*y*(2*b*x*y)) = 2*b*x*z*(2*b*x*z) :=
    poly_eq_of_norm (values [b,x,y,z])
        ((var 0*(var 1*var 1+(var 2*var 2+var 3*var 3)))*(var 0*(var 1*var 1+(var 2*var 2+var 3*var 3))) -
          (var 0*(var 1*var 1-(var 2*var 2+var 3*var 3))*(var 0*(var 1*var 1-(var 2*var 2+var 3*var 3))) +
          2*var 0*var 1*var 2*(2*var 0*var 1*var 2)))
        (2*var 0*var 1*var 3*(2*var 0*var 1*var 3)) rfl
  exact e _ _ _ _

theorem group_bound :
    groupX β kx l r*groupX β kx l r + groupY β kx l*groupY β kx l ≤
      (β*denom kx l r)*(β*denom kx l r) := by
  apply ile_of_sub_nonneg
  rw [group_norm]
  exact isq_nonneg_af _

theorem barotropic_speed :
    (β*denom kx l 0)*(β*denom kx l 0) =
      groupX β kx l 0*groupX β kx l 0 + groupY β kx l*groupY β kx l := by
  apply isub_eq_zero_iff.mp
  rw [group_norm, imul_zero, imul_zero]

theorem equatorial_ray : groupY β kx 0 = 0 := imul_zero _

end ExactCert5.Fluid
