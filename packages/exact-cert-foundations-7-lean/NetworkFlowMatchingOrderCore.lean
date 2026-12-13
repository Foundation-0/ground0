-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
# Flows, matchings, finite orders and coalition games

Shared integer and polynomial certificates adapted from LorentzSchwarzschildRelativityCore
in exact-cert-foundations-6-lean.
-/

namespace ExactCert7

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

end ExactCert7

namespace ExactCert7.Network

open PExpr Finite
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## Divergence and a cut certificate

Columns are arcs, rows are vertices. Incidence is positive on departure.
Taking a cut sums the rows on its source side. The two lists of crossing
arcs may include parallel edges. All flows have one common scale.
-/

variable {V E : Type}

def divAt (es : List E) (d : V → E → Int) (f : E → Int) (v : V) :=
  dot es (d v) f

def boundary (vs : List V) (d : V → E → Int) (e : E) := total vs (fun v => d v e)

theorem parallel_superposition (es : List E) (d : V → E → Int) (f g : E → Int) (v : V) :
    divAt es d (fun e => f e + g e) v = divAt es d f v + divAt es d g v := by
  unfold divAt dot
  rw [← total_add]
  exact total_congr es fun _ => imul_add _ _ _

theorem rescale_divergence (es : List E) (d : V → E → Int) (f : E → Int) (v : V) (a : Int) :
    divAt es d (fun e => a*f e) v = a*divAt es d f v := by
  unfold divAt dot
  rw [← total_scale]
  exact total_congr es fun _ => by rw [← imul_assoc, imul_comm (d v _), imul_assoc]

theorem cut_divergence (vs : List V) (es : List E) (d : V → E → Int) (f : E → Int) :
    total vs (divAt es d f) = dot es (boundary vs d) f := by
  induction vs with
  | nil =>
    exact (total_zero es).symm.trans
      (total_congr es fun _ => (izero_mul _).symm)
  | cons v vs ih =>
    change divAt es d f v + total vs (divAt es d f) = total es (fun e =>
      (d v e + boundary vs d e)*f e)
    rw [ih]
    unfold divAt dot
    rw [← total_add]
    exact total_congr es fun _ => (iadd_mul _ _ _).symm

theorem closed_network (vs : List V) (es : List E) (d : V → E → Int) (f : E → Int)
    (h : ∀ e, boundary vs d e = 0) : total vs (divAt es d f) = 0 := by
  rw [cut_divergence]
  exact (total_congr es fun e => (congrArg (· * f e) (h e)).trans (izero_mul _)).trans
    (total_zero es)

def Conserved (vs : List V) (g : V → Int) := ∀ v, v ∈ vs → g v = 0

theorem interior_sum (vs : List V) (g : V → Int) (h : Conserved vs g) : total vs g = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change g v + total vs g = 0
    rw [h v (.head _), izero_add]
    exact ih fun w hw => h w (.tail _ hw)

theorem kirchhoff_cut (s : V) (vs : List V) (es : List E) (d : V → E → Int) (f : E → Int)
    (h : Conserved vs (divAt es d f)) :
    divAt es d f s = dot es (boundary (s :: vs) d) f := by
  rw [← cut_divergence]
  exact ((congrArg (divAt es d f s + ·) (interior_sum vs _ h)).trans (iadd_zero _)).symm

theorem terminals_balance (s t : V) (vs : List V) (g : V → Int)
    (h : Conserved vs g) (closed : total (s :: t :: vs) g = 0) : g s = -g t := by
  change g s + (g t + total vs g) = 0 at closed
  rw [interior_sum vs g h, iadd_zero] at closed
  exact iadd_right_cancel (closed.trans (iadd_neg_left _).symm)

def net (out back : List E) (f : E → Int) := total out f - total back f

theorem signed_cut_value (s : V) (vs : List V) (es out back : List E)
    (d : V → E → Int) (f : E → Int) (h : Conserved vs (divAt es d f))
    (split : ∀ g, dot es (boundary (s :: vs) d) g = net out back g) :
    divAt es d f s = net out back f :=
  (kirchhoff_cut s vs es d f h).trans (split f)

theorem reverse_cut (out back : List E) (f : E → Int) :
    net back out f = -net out back f := by
  unfold net
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_comm]

theorem reverse_residual (out back : List E) (c f : E → Int) :
    total out c - net out back f =
      total out (fun e => c e - f e) + total back f := by
  have sub : total out (fun e => c e - f e) = total out c - total out f := by
    induction out with
    | nil => rfl
    | cons e es ih =>
      change c e - f e + total es (fun i => c i - f i) = c e + total es c - (f e + total es f)
      rw [ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rw [sub]
  unfold net
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ineg_neg, iadd_assoc]

theorem weak_duality (out back : List E) (c f : E → Int)
    (cap : ∀ e, f e ≤ c e) (nn : ∀ e, 0 ≤ f e) :
    net out back f ≤ total out c := by
  apply ile_of_sub_nonneg
  rw [reverse_residual]
  apply ile_add_nonneg
  · rw [← total_zero out]
    exact total_mono out fun i => isub_nonneg_of_le (cap i)
  · rw [← total_zero back]
    exact total_mono back nn

theorem cut_tight (es : List E) (f g : E → Int)
    (h : ∀ e, e ∈ es → f e = g e) : total es f = total es g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change f e + total es f = g e + total es g
    rw [h e (.head _), ih (fun i hi => h i (.tail _ hi))]

theorem strong_duality (out back : List E) (c f : E → Int)
    (full : ∀ e, e ∈ out → f e = c e) (empty : ∀ e, e ∈ back → f e = 0) :
    net out back f = total out c := by
  unfold net
  rw [cut_tight out _ _ full, cut_tight back f (fun _ => 0) empty, total_zero]
  exact iadd_zero _

theorem maximum_flow (out back : List E) (c f g : E → Int)
    (full : ∀ e, e ∈ out → f e = c e) (empty : ∀ e, e ∈ back → f e = 0)
    (cap : ∀ e, g e ≤ c e) (nn : ∀ e, 0 ≤ g e) :
    net out back g ≤ net out back f := by
  rw [strong_duality out back c f full empty]
  exact weak_duality out back c g cap nn

theorem minimum_cut (out back other rev : List E) (c f : E → Int)
    (full : ∀ e, e ∈ out → f e = c e) (empty : ∀ e, e ∈ back → f e = 0)
    (cap : ∀ e, f e ≤ c e) (nn : ∀ e, 0 ≤ f e)
    (balance : net out back f = net other rev f) :
    total out c ≤ total other c := by
  rw [← strong_duality out back c f full empty, balance]
  exact weak_duality other rev c f cap nn

private theorem sum_zero {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b = 0) :
    a = 0 ∧ b = 0 := by
  have e : a = 0 := ile_antisymm (by
    have k := iadd_le_iadd_af (ile_refl_af a) hb
    rw [iadd_zero, h] at k
    exact k) ha
  rw [e, izero_add] at h
  exact ⟨e,h⟩

theorem zero_residual (es : List E) (g : E → Int)
    (nn : ∀ e, 0 ≤ g e) (h : total es g = 0) : ∀ e, e ∈ es → g e = 0 := by
  induction es with
  | nil => intro e he; cases he
  | cons e es ih =>
    have u := sum_zero (nn e) ((total_zero es) ▸ total_mono es nn : 0 ≤ total es g) h
    intro i hi
    cases hi with
    | head => exact u.1
    | tail _ ht => exact ih u.2 i ht

theorem complementary_slackness (out back : List E) (c f : E → Int)
    (cap : ∀ e, f e ≤ c e) (nn : ∀ e, 0 ≤ f e) (h : net out back f = total out c) :
    (∀ e, e ∈ out → f e = c e) ∧ (∀ e, e ∈ back → f e = 0) := by
  have r := reverse_residual out back c f
  rw [h, isub_self] at r
  have hp : ∀ i, 0 ≤ c i - f i := fun i => isub_nonneg_of_le (cap i)
  have u := sum_zero (by rw [← total_zero out]; exact total_mono out hp)
    (by rw [← total_zero back]; exact total_mono back nn) r.symm
  exact ⟨fun i hi => (isub_eq_zero_iff.mp (zero_residual out _ hp u.1 i hi)).symm,
    zero_residual back f nn u.2⟩

/-! The partition into positive, negative and zero boundary columns
is checked one edge at a time. In particular, loops and arcs internal
to the source side contribute zero. -/

inductive Crossings (b : E → Int) : List E → List E → List E → Prop
  | done : Crossings b [] [] []
  | inside {es out back e} : b e = 0 → Crossings b es out back →
      Crossings b (e::es) out back
  | leave {es out back e} : b e = 1 → Crossings b es out back →
      Crossings b (e::es) (e::out) back
  | enter {es out back e} : b e = -1 → Crossings b es out back →
      Crossings b (e::es) out (e::back)

theorem split_columns {b : E → Int} {es out back : List E} (h : Crossings b es out back)
    (f : E → Int) : dot es b f = net out back f := by
  induction h with
  | done => rfl
  | @inside es out back e a _ ih =>
    change b e * f e + dot es b f = _
    rw [a, izero_mul, izero_add, ih]
  | @leave es out back e a _ ih =>
    change b e * f e + dot es b f = f e + total out f - total back f
    rw [a, ione_mul, ih]
    exact (iadd_assoc _ _ _).symm
  | @enter es out back e a _ ih =>
    change b e * f e + dot es b f = total out f - (f e + total back f)
    rw [a, ineg_mul, ione_mul, ih]
    unfold net
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, ← iadd_assoc, iadd_comm (-(f e)),
      iadd_assoc]

theorem flow_cut_bound (s : V) (vs : List V) (es out back : List E)
    (d : V → E → Int) (f c : E → Int) (h : Conserved vs (divAt es d f))
    (part : Crossings (boundary (s :: vs) d) es out back)
    (cap : ∀ e, f e ≤ c e) (nn : ∀ e, 0 ≤ f e) :
    divAt es d f s ≤ total out c := by
  rw [kirchhoff_cut s vs es d f h, split_columns part]
  exact weak_duality out back c f cap nn

theorem flow_cut_equality (s : V) (vs : List V) (es out back : List E)
    (d : V → E → Int) (f c : E → Int) (h : Conserved vs (divAt es d f))
    (part : Crossings (boundary (s :: vs) d) es out back)
    (cap : ∀ e, f e ≤ c e) (nn : ∀ e, 0 ≤ f e) :
    divAt es d f s = total out c ↔
      (∀ e, e ∈ out → f e = c e) ∧ (∀ e, e ∈ back → f e = 0) := by
  rw [kirchhoff_cut s vs es d f h, split_columns part]
  exact ⟨complementary_slackness out back c f cap nn,
    fun k => strong_duality out back c f k.1 k.2⟩

/-- A tight feasible pair simultaneously maximizes source divergence
and minimizes capacity among all partitions of the same columns. -/
theorem flow_cut_optima (s : V) (vs : List V) (es out back : List E)
    (d : V → E → Int) (f c : E → Int) (h : Conserved vs (divAt es d f))
    (part : Crossings (boundary (s :: vs) d) es out back)
    (cap : ∀ e, f e ≤ c e) (nn : ∀ e, 0 ≤ f e)
    (full : ∀ e, e ∈ out → f e = c e) (empty : ∀ e, e ∈ back → f e = 0) :
    (∀ g, Conserved vs (divAt es d g) → (∀ e, g e ≤ c e) → (∀ e, 0 ≤ g e) →
      divAt es d g s ≤ divAt es d f s) ∧
    (∀ ws ys zs, Conserved ws (divAt es d f) →
      Crossings (boundary (s :: ws) d) es ys zs → total out c ≤ total ys c) := by
  have t := (flow_cut_equality s vs es out back d f c h part cap nn).mpr ⟨full,empty⟩
  constructor
  · intro g hg a b
    rw [t]
    exact flow_cut_bound s vs es out back d g c hg part a b
  · intro ws ys zs hw hs
    rw [← t]
    exact flow_cut_bound s ws es ys zs d f c hw hs cap nn

/-! ## Diamond with a cross edge

The path masses are upper, lower and zigzag. The outer four arcs have
capacity c. Cancelling a unit on the cross edge frees both short paths.
-/

def routes (x y z : Int) := x+y+z
def OpenPaths (c x y z : Int) := x+z < c ∨ y+z < c
def Feasible (c x y z : Int) := x+z ≤ c ∧ y+z ≤ c ∧ 0 ≤ z ∧ 0 ≤ x ∧ 0 ≤ y

theorem diamond_terminals (x z y : Int) :
    (x+z)+y = x+(y+z) :=
  poly_eq_of_norm (values [x, z, y])
    ((var 0 + var 1) + var 2)
    (var 0 + (var 2 + var 1)) rfl

theorem diamond_gap (c x y z : Int) :
    2*c - routes x y z = (c-(x+z)) + (c-(y+z)) + z :=
  poly_eq_of_norm (values [c, x, y, z])
    (2*var 0 - (var 1 + var 2 + var 3))
    ((var 0 - (var 1 + var 3)) + (var 0 - (var 2 + var 3)) + var 3) rfl

theorem diamond_bound {c x y z : Int} (h : Feasible c x y z) : routes x y z ≤ 2*c := by
  apply ile_of_sub_nonneg
  rw [diamond_gap]
  exact ile_add_nonneg (ile_add_nonneg (isub_nonneg_of_le h.1)
    (isub_nonneg_of_le h.2.1)) h.2.2.1

theorem zigzag_feasible {c : Int} (hc : 0 ≤ c) : Feasible c 0 0 c := by
  unfold Feasible
  rw [izero_add]
  exact ⟨ile_refl_af _, ile_refl_af _, hc, ile_refl_af _, ile_refl_af _⟩

theorem zigzag_blocked (c : Int) : ¬ OpenPaths c 0 0 c := by
  unfold OpenPaths
  rw [izero_add]
  intro h
  exact Or.elim h (fun p => exclude_le p (ile_refl_af _)) (fun p => exclude_le p (ile_refl_af _))

theorem direct_feasible {c : Int} (hc : 0 ≤ c) : Feasible c c c 0 := by
  unfold Feasible
  rw [iadd_zero]
  exact ⟨ile_refl_af _, ile_refl_af _, ile_refl_af _, hc, hc⟩

theorem augment_value (x d y z : Int) :
    routes (x+d) (y+d) (z-d) = routes x y z + d :=
  poly_eq_of_norm (values [x, d, y, z])
    (((var 0 + var 1) + (var 2 + var 1) + (var 3 - var 1)))
    ((var 0 + var 2 + var 3) + var 1) rfl

theorem augment_load (x d z : Int) :
    (x+d)+(z-d) = x+z :=
  poly_eq_of_norm (values [x, d, z])
    ((var 0 + var 1) + (var 2 - var 1))
    (var 0 + var 2) rfl

theorem reroute_full (x z y : Int) :
    routes (x+z) (y+z) 0 = routes x y z + z :=
  poly_eq_of_norm (values [x, z, y])
    (((var 0 + var 1) + (var 2 + var 1) + 0))
    ((var 0 + var 2 + var 1) + var 1) rfl

theorem forward_half (c : Int) :
    2*routes 0 0 c = routes c c 0 :=
  poly_eq_of_norm (values [c])
    (2*(0 + 0 + var 0))
    ((var 0 + var 0 + 0)) rfl

theorem forward_suboptimal {c : Int} (hc : 0 < c) :
    routes 0 0 c < routes c c 0 := by
  rw [← forward_half, itwo_mul]
  apply lt_of_gap
  unfold routes
  rw [izero_add, izero_add, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]
  exact hc

theorem diamond_optimal {c x y z : Int} (h : Feasible c x y z) :
    routes x y z ≤ routes c c 0 := by
  rw [← forward_half]
  unfold routes
  rw [izero_add, izero_add]
  exact diamond_bound h

/-! ## Odd cycles and matching deficiency

For the five-cycle, the five coordinates label edges in a matching
and vertices in a cover. Multiplying the right hand side by q allows
fractional solutions without rounding. -/

def mass (a b c d e : Int) := a+b+c+d+e
def Packing (q a b c d e : Int) :=
  a+b ≤ q ∧ b+c ≤ q ∧ c+d ≤ q ∧ d+e ≤ q ∧ e+a ≤ q
def Cover (q a b c d e : Int) :=
  q ≤ a+b ∧ q ≤ b+c ∧ q ≤ c+d ∧ q ≤ d+e ∧ q ≤ e+a

theorem cycle_degree (a b c d e : Int) :
    mass (a+b) (b+c) (c+d) (d+e) (e+a) = 2*mass a b c d e :=
  poly_eq_of_norm (values [a, b, c, d, e])
    (((var 0 + var 1) + (var 1 + var 2) + (var 2 + var 3) + (var 3 + var 4) + (var 4 + var 0)))
    (2*(var 0 + var 1 + var 2 + var 3 + var 4)) rfl

theorem cycle_uniform (q : Int) :
    mass q q q q q = 5*q :=
  poly_eq_of_norm (values [q])
    ((var 0 + var 0 + var 0 + var 0 + var 0))
    (5*var 0) rfl

theorem cycle_odd_inverse (a b c d e : Int) :
    (a+b)-(b+c)+(c+d)-(d+e)+(e+a) = 2*a :=
  poly_eq_of_norm (values [a, b, c, d, e])
    ((var 0 + var 1) - (var 1 + var 2) + (var 2 + var 3) - (var 3 + var 4) + (var 4 + var 0))
    (2*var 0) rfl

theorem cycle_contrast (a b c d e : Int) :
    (a+b)-(b+c)+(c+d)-(d+e) = a-e :=
  poly_eq_of_norm (values [a, b, c, d, e])
    ((var 0 + var 1) - (var 1 + var 2) + (var 2 + var 3) - (var 3 + var 4))
    (var 0 - var 4) rfl

theorem cycle_slack (q a b c d e : Int) :
    mass (q-a-b) (q-b-c) (q-c-d) (q-d-e) (q-e-a) = 5*q - 2*mass a b c d e :=
  poly_eq_of_norm (values [q, a, b, c, d, e])
    (((var 0 - var 1 - var 2) + (var 0 - var 2 - var 3) + (var 0 - var 3 - var 4) + (var 0 - var 4 -
      var 5) + (var 0 - var 5 - var 1)))
    (5*var 0 - 2*(var 1 + var 2 + var 3 + var 4 + var 5)) rfl

theorem cycle_complement (q a b c d e : Int) :
    mass (q-a) (q-b) (q-c) (q-d) (q-e) = 5*q - mass a b c d e :=
  poly_eq_of_norm (values [q, a, b, c, d, e])
    (((var 0 - var 1) + (var 0 - var 2) + (var 0 - var 3) + (var 0 - var 4) + (var 0 - var 5)))
    (5*var 0 - (var 1 + var 2 + var 3 + var 4 + var 5)) rfl

theorem odd_rigidity {q a b c d e : Int} (h : a+b = q) (i : b+c = q)
    (j : c+d = q) (k : d+e = q) (l : e+a = q) : 2*a = q := by
  rw [← cycle_odd_inverse a b c d e, h, i, j, k, l, isub_self, izero_add, isub_self, izero_add]

theorem packing_bound {q a b c d e : Int} (h : Packing q a b c d e) :
    2*mass a b c d e ≤ 5*q := by
  rw [← cycle_degree, ← cycle_uniform]
  exact iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af
    h.1 h.2.1) h.2.2.1) h.2.2.2.1) h.2.2.2.2

theorem cover_bound {q a b c d e : Int} (h : Cover q a b c d e) :
    5*q ≤ 2*mass a b c d e := by
  rw [← cycle_degree, ← cycle_uniform]
  exact iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af (iadd_le_iadd_af
    h.1 h.2.1) h.2.2.1) h.2.2.2.1) h.2.2.2.2

private theorem half_cancel {x y : Int} (h : 2*x ≤ 2*y) : x ≤ y := by
  rcases ile_total x y with p|p
  · exact p
  · have e := imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
      (ile_antisymm h (imul_le_left (by decide) p))
    rw [e]
    exact ile_refl_af _

theorem cycle_duality {q a b c d e u v w x y : Int}
    (h : Packing q a b c d e) (k : Cover q u v w x y) :
    mass a b c d e ≤ mass u v w x y :=
  half_cancel (ile_trans_af (packing_bound h) (cover_bound k))

private theorem step {x y : Int} (h : x ≤ y) : x = y ∨ x+1 ≤ y := by
  rcases (izdiff_le_iff_nonneg _ _).mp h with ⟨n,e⟩
  cases n with
  | zero => exact .inl (e.trans (iadd_zero x)).symm
  | succ n =>
    apply Or.inr
    apply (izdiff_le_iff_nonneg _ _).mpr
    exact ⟨n, by rw [e, iadd_assoc, Nat.add_comm n]; rfl⟩

theorem round_matching {m : Int} (h : 2*m ≤ 5) : m ≤ 2 := by
  rcases ile_total m 2 with a|a
  · exact a
  rcases step a with e|e
  · rw [e]; exact ile_refl_af _
  exact False.elim (exclude_le (by decide : (5 : Int) < 2*(2+1))
    (ile_trans_af (imul_le_left (by decide) e) h))

theorem round_cover {m : Int} (h : 5 ≤ 2*m) : 3 ≤ m := by
  rcases ile_total 3 m with a|a
  · exact a
  rcases step a with e|e
  · rw [e]; exact ile_refl_af _
  have t := iadd_le_iadd_af h (ile_refl_af 2)
  have k := imul_le_left (by decide : (0 : Int) ≤ 2) e
  rw [imul_add, imul_one] at k
  exact False.elim (exclude_le (by decide : (2 : Int)*3 < 5+2) (ile_trans_af t k))

theorem matching_number {a b c d e : Int} (h : Packing 1 a b c d e) :
    mass a b c d e ≤ 2 := round_matching (packing_bound h)

theorem cover_number {a b c d e : Int} (h : Cover 1 a b c d e) :
    3 ≤ mass a b c d e := round_cover (cover_bound h)

theorem matching_witness : Packing 1 1 0 1 0 0 ∧ mass 1 0 1 0 0 = 2 := by
  unfold Packing; decide

theorem cover_witness : Cover 1 1 0 1 0 1 ∧ mass 1 0 1 0 1 = 3 := by
  unfold Cover; decide

theorem half_integral : Packing 2 1 1 1 1 1 ∧ Cover 2 1 1 1 1 1 ∧ mass 1 1 1 1 1 = 5 := by
  unfold Packing Cover; decide

theorem koenig_gap {a b c d e u v w x y : Int}
    (p : Packing 1 a b c d e) (h : Cover 1 u v w x y) :
    2*mass a b c d e < 5 ∧ 5 < 2*mass u v w x y := by
  constructor
  · apply lt_of_gap
    have k := imul_le_left (by decide : (0 : Int) ≤ 2) (matching_number p)
    have t := ilt_add_pos_nonneg (by decide : (0 : Int) < 5-2*2) (isub_nonneg_of_le k)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, ← iadd_assoc (-(2*2)),
      iadd_neg_left, izero_add] at t
    exact t
  · apply lt_of_gap
    have k := imul_le_left (by decide : (0 : Int) ≤ 2) (cover_number h)
    have t := ilt_add_nonneg_pos (isub_nonneg_of_le k) (by decide : (0 : Int) < 2*3-5)
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, ← iadd_assoc (-(2*3)),
      iadd_neg_left, izero_add] at t
    exact t

theorem no_koenig_equality {a b c d e u v w x y : Int}
    (p : Packing 1 a b c d e) (h : Cover 1 u v w x y) :
    mass a b c d e ≠ mass u v w x y := by
  intro he
  have k := matching_number p
  rw [he] at k
  exact exclude_le (by decide : (2 : Int) < 3) (ile_trans_af (cover_number h) k)

/-! A matched left endpoint is counted inside S or outside it.
The difference between the cut capacity and the matching size records
missed neighbours and unused outside vertices independently. -/

def deficiency (s t : Int) := s-t
def hallCut (n s t : Int) := n-deficiency s t

theorem hall_cut_capacity (n s t : Int) :
    hallCut n s t = (n-s)+t :=
  poly_eq_of_norm (values [n, s, t])
    ((var 0 - (var 1 - var 2)))
    ((var 0 - var 1) + var 2) rfl

theorem hall_gap (n s t u v : Int) :
    hallCut n s t - (u+v) = (t-u)+(n-s-v) :=
  poly_eq_of_norm (values [n, s, t, u, v])
    ((var 0 - (var 1 - var 2)) - (var 3 + var 4))
    ((var 2 - var 3) + (var 0 - var 1 - var 4)) rfl

theorem missed_left (n u v s t : Int) :
    n-(u+v) = deficiency s t + (t-u) + (n-s-v) :=
  poly_eq_of_norm (values [n, u, v, s, t])
    (var 0 - (var 1 + var 2))
    ((var 3 - var 4) + (var 4 - var 1) + (var 0 - var 3 - var 2)) rfl

theorem hall_nested (s x t y : Int) :
    deficiency (s+x) (t+y) = deficiency s t + deficiency x y :=
  poly_eq_of_norm (values [s, x, t, y])
    (((var 0 + var 1) - (var 2 + var 3)))
    ((var 0 - var 2) + (var 1 - var 3)) rfl

theorem hall_uncross (s x t y z w : Int) :
    deficiency (s+x) (t+y) + deficiency (s+z) (t+w) = deficiency s t + deficiency (s+x+z) (t+y+w) :=
  poly_eq_of_norm (values [s, x, t, y, z, w])
    (((var 0 + var 1) - (var 2 + var 3)) + ((var 0 + var 4) - (var 2 + var 5)))
    ((var 0 - var 2) + ((var 0 + var 1 + var 4) - (var 2 + var 3 + var 5))) rfl

theorem deficiency_dual (n t s : Int) :
    deficiency (n-t) (n-s) = deficiency s t :=
  poly_eq_of_norm (values [n, t, s])
    (((var 0 - var 1) - (var 0 - var 2)))
    ((var 2 - var 1)) rfl

theorem hall_bound {n s t u v : Int} (a : u ≤ t) (b : v ≤ n-s) :
    u+v ≤ n-(s-t) := by
  change u+v ≤ hallCut n s t
  rw [hall_cut_capacity, iadd_comm (n-s)]
  exact iadd_le_iadd_af a b

theorem hall_sharp {n s t u v : Int} (a : u ≤ t) (b : v ≤ n-s) :
    u+v = hallCut n s t ↔ u = t ∧ v = n-s := by
  constructor
  · intro h
    have k := hall_gap n s t u v
    rw [h, isub_self] at k
    have p := sum_zero (isub_nonneg_of_le a) (isub_nonneg_of_le b) k.symm
    exact ⟨(isub_eq_zero_iff.mp p.1).symm, (isub_eq_zero_iff.mp p.2).symm⟩
  · rintro ⟨h,k⟩
    rw [h,k,hall_cut_capacity,iadd_comm]

theorem perfect_requires_hall {n s t u v : Int}
    (a : u ≤ t) (b : v ≤ n-s) (p : u+v = n) : s ≤ t := by
  have k := isub_nonneg_of_le (hall_bound a b)
  rw [p, show n-(s-t)-n = t-s from
    poly_eq_of_norm (values [n, s, t])
      (var 0 - (var 1 - var 2) - var 0)
      (var 2 - var 1) rfl
    ] at k
  exact ile_of_sub_nonneg k

theorem deficiency_obstruction {n s t u v : Int}
    (a : u ≤ t) (b : v ≤ n-s) (p : t < s) : u+v ≠ n :=
  fun h => exclude_le p (perfect_requires_hall a b h)

theorem hall_tight_witness (n s t : Int) : t+(n-s) = hallCut n s t := by
  rw [hall_cut_capacity, iadd_comm]

/-! ## Height and width

A certificate assigns each element to a chain (or a level).
A strictly increasing rank separates elements on each chain.
Double counting works with any finite enumeration and any incidence
matrix, including weighted refinements. -/

def Chain (r : V → V → Prop) (s : V → Prop) :=
  ∀ x y, s x → s y → r x y ∨ r y x
def Anti (r : V → V → Prop) (s : V → Prop) :=
  ∀ x y, s x → s y → r x y → x = y

theorem chain_antichain {r : V → V → Prop} {s t : V → Prop}
    (c : Chain r s) (a : Anti r t) {x y : V} (hx : s x ∧ t x) (hy : s y ∧ t y) :
    x = y := by
  rcases c x y hx.1 hy.1 with h|h
  · exact a x y hx.2 hy.2 h
  · exact (a y x hy.2 hx.2 h).symm

theorem mirsky_level {r : V → V → Prop} (rank : V → Nat)
    (strict : ∀ x y, r x y → x = y ∨ rank x < rank y) (n : Nat) :
    Anti r (fun x => rank x = n) := by
  intro x y hx hy h
  rcases strict x y h with e|e
  · exact e
  · exact False.elim (Nat.ne_of_lt e (hx.trans hy.symm))

theorem dilworth_separation {r : V → V → Prop} (label : V → E)
    (chains : ∀ i, Chain r (fun x => label x = i))
    {s : V → Prop} (a : Anti r s) {x y : V} (hx : s x) (hy : s y)
    (e : label x = label y) : x = y :=
  chain_antichain (chains (label y)) a ⟨e,hx⟩ ⟨rfl,hy⟩

theorem grid_embedding {r : V → V → Prop} (label : V → E) (rank : V → Nat)
    (chains : ∀ i, Chain r (fun x => label x = i))
    (strict : ∀ x y, r x y → x = y ∨ rank x < rank y)
    {x y : V} (e : label x = label y) (t : rank x = rank y) : x = y :=
  dilworth_separation label chains (mirsky_level rank strict (rank y)) t rfl e

def card (xs : List V) := total xs (fun _ => 1)

theorem layer_count (xs : List V) : card xs = Int.ofNat xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + card xs = Int.ofNat (xs.length+1)
    rw [ih, iadd_comm]
    rfl

theorem layer_constant (xs : List V) (a : Int) : total xs (fun _ => a) = a*card xs := by
  unfold card
  rw [← total_scale]
  exact total_congr xs fun _ => (imul_one _).symm

theorem incidence_exchange (xs : List V) (ys : List E) (d : V → E → Int) :
    total xs (fun x => total ys (d x)) = total ys (fun y => total xs (fun x => d x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x xs ih =>
    change total ys (d x) + total xs (fun v => total ys (d v)) =
      total ys (fun y => d x y + total xs (fun v => d v y))
    rw [ih, total_add]

theorem incidence_bound (xs : List V) (ys : List E) (d : V → E → Int)
    (a b : Int) (rows : ∀ x, a ≤ total ys (d x))
    (cols : ∀ y, total xs (fun x => d x y) ≤ b) :
    a*card xs ≤ b*card ys := by
  rw [← layer_constant, ← layer_constant]
  have l := total_mono xs rows
  rw [incidence_exchange] at l
  exact ile_trans_af l (total_mono ys cols)

theorem partition_size (xs : List V) (ys : List E) (d : V → E → Int)
    (rows : ∀ x, total ys (d x) = 1) :
    card xs = total ys (fun y => total xs (fun x => d x y)) :=
  (total_congr xs fun x => (rows x).symm).trans (incidence_exchange xs ys d)

theorem dilworth_bound (xs : List V) (chains : List E) (d : V → E → Int)
    (h : Int) (cover : ∀ x, 1 ≤ total chains (d x))
    (height : ∀ y, total xs (fun x => d x y) ≤ h) :
    card xs ≤ card chains*h := by
  have k := incidence_bound xs chains d 1 h cover height
  rw [ione_mul, imul_comm h] at k
  exact k

theorem mirsky_slack (xs : List V) (levels : List E) (d : V → E → Int)
    (w : Int) (rank : ∀ x, total levels (d x) = 1) :
    w*card levels - card xs = total levels (fun y => w - total xs (fun x => d x y)) := by
  rw [partition_size xs levels d rank, ← layer_constant]
  clear rank
  induction levels with
  | nil => rfl
  | cons y ys ih =>
    change w + total ys (fun _ => w) - (total xs (fun x => d x y) +
      total ys (fun j => total xs (fun x => d x j))) =
      w - total xs (fun x => d x y) + total ys (fun j => w - total xs (fun x => d x j))
    rw [← ih, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
    rfl

theorem mirsky_bound (xs : List V) (levels : List E) (d : V → E → Int)
    (w : Int) (rank : ∀ x, total levels (d x) = 1)
    (width : ∀ y, total xs (fun x => d x y) ≤ w) :
    card xs ≤ w*card levels := by
  apply ile_of_sub_nonneg
  rw [mirsky_slack xs levels d w rank, ← total_zero levels]
  exact total_mono levels fun y => isub_nonneg_of_le (width y)

theorem rectangle_rigidity (xs : List V) (levels : List E) (d : V → E → Int)
    (w : Int) (rank : ∀ x, total levels (d x) = 1)
    (width : ∀ y, total xs (fun x => d x y) ≤ w)
    (sharp : card xs = w*card levels) :
    ∀ y, y ∈ levels → total xs (fun x => d x y) = w := by
  have k := mirsky_slack xs levels d w rank
  rw [sharp, isub_self] at k
  intro y hy
  exact (isub_eq_zero_iff.mp (zero_residual levels _ (fun i => isub_nonneg_of_le
    (width i)) k.symm y hy)).symm

def productOrder (x y : Nat × Nat) := x.1 ≤ y.1 ∧ x.2 ≤ y.2

theorem grid_chains (i : Nat) : Chain productOrder (fun p => p.1 = i) := by
  intro x y hx hy
  have e := hx.trans hy.symm
  rcases Nat.le_total x.2 y.2 with k|k
  · exact .inl ⟨Nat.le_of_eq e,k⟩
  · exact .inr ⟨Nat.le_of_eq e.symm,k⟩

theorem grid_rank {x y : Nat × Nat} (h : productOrder x y) :
    x = y ∨ x.1+x.2 < y.1+y.2 := by
  rcases Nat.lt_or_ge x.1 y.1 with a|a
  · exact .inr (Nat.add_lt_add_of_lt_of_le a h.2)
  rcases Nat.lt_or_ge x.2 y.2 with b|b
  · exact .inr (Nat.add_lt_add_of_le_of_lt h.1 b)
  exact .inl (Prod.ext (Nat.le_antisymm h.1 a) (Nat.le_antisymm h.2 b))

theorem grid_diagonal (k : Nat) : Anti productOrder (fun x => x.1+x.2 = k) :=
  mirsky_level (fun x : Nat × Nat => x.1+x.2) (fun _ _ => grid_rank) k

def gridHeight (m n : Int) := m+n-1

theorem product_slack (m n : Int) :
    m*gridHeight m n - m*n = m*(m-1) :=
  poly_eq_of_norm (values [m, n])
    (var 0*(var 0 + var 1 - 1) - var 0*var 1)
    (var 0*(var 0 - 1)) rfl

theorem square_diagonals (m : Int) :
    sq m = m + m*(m-1) :=
  poly_eq_of_norm (values [m])
    ((var 0*var 0))
    (var 0 + var 0*(var 0 - 1)) rfl

theorem grid_extend (m r n s : Int) :
    gridHeight (m+r) (n+s) - gridHeight m n = r+s :=
  poly_eq_of_norm (values [m, r, n, s])
    (((var 0 + var 1) + (var 2 + var 3) - 1) - (var 0 + var 2 - 1))
    (var 1 + var 3) rfl

theorem grid_associative (m n k : Int) :
    gridHeight (gridHeight m n) k = gridHeight m (gridHeight n k) :=
  poly_eq_of_norm (values [m, n, k])
    ((((var 0 + var 1 - 1)) + var 2 - 1))
    ((var 0 + ((var 1 + var 2 - 1)) - 1)) rfl

theorem product_strict {m : Int} (h : 1 < m) (n : Int) :
    m*n < m*gridHeight m n := by
  apply lt_of_gap
  rw [product_slack]
  have p := ilt_add_pos_nonneg (gap_pos h) (by decide : (0 : Int) ≤ 1)
  rw [Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero] at p
  exact imul_pos_af p (gap_pos h)

/-! ## Birkhoff ideals and the two five-element obstructions

Work pointwise, so no equality of predicates is required. -/

/-- Order data needed for the universal lattice inequalities. -/
structure Bounds (X : Type) where
  le : X → X → Prop
  inf : X → X → X
  sup : X → X → X
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  glb : ∀ {x y z}, le x (inf y z) ↔ le x y ∧ le x z
  lub : ∀ {x y z}, le (sup x y) z ↔ le x z ∧ le y z

theorem birkhoff_meet_bound (L : Bounds V) (a b c : V) :
    L.le (L.sup (L.inf a b) (L.inf a c)) (L.inf a (L.sup b c)) := by
  have ab := L.glb.mp (L.refl (L.inf a b))
  have ac := L.glb.mp (L.refl (L.inf a c))
  have bc := L.lub.mp (L.refl (L.sup b c))
  exact L.lub.mpr ⟨L.glb.mpr ⟨ab.1,L.trans ab.2 bc.1⟩,
    L.glb.mpr ⟨ac.1,L.trans ac.2 bc.2⟩⟩

theorem birkhoff_join_bound (L : Bounds V) (a b c : V) :
    L.le (L.sup a (L.inf b c)) (L.inf (L.sup a b) (L.sup a c)) := by
  have ab := L.lub.mp (L.refl (L.sup a b))
  have ac := L.lub.mp (L.refl (L.sup a c))
  have bc := L.glb.mp (L.refl (L.inf b c))
  exact L.glb.mpr ⟨L.lub.mpr ⟨ab.1,L.trans bc.1 ab.2⟩,
    L.lub.mpr ⟨ac.1,L.trans bc.2 ac.2⟩⟩

theorem modular_lower (L : Bounds V) (a b c : V) (h : L.le a c) :
    L.le (L.sup a (L.inf b c)) (L.inf (L.sup a b) c) := by
  have ab := L.lub.mp (L.refl (L.sup a b))
  have bc := L.glb.mp (L.refl (L.inf b c))
  exact L.glb.mpr ⟨L.lub.mpr ⟨ab.1,L.trans bc.1 ab.2⟩, L.lub.mpr ⟨h,bc.2⟩⟩

def Ideal (r : V → V → Prop) (s : V → Prop) :=
  ∀ x y, r x y → s y → s x

theorem principal_ideal {r : V → V → Prop} (trans : ∀ x y z, r x y → r y z → r x z)
    (z : V) : Ideal r (fun x => r x z) := fun x y => trans x y z

theorem ideal_meet {r : V → V → Prop} {s t : V → Prop}
    (a : Ideal r s) (b : Ideal r t) : Ideal r (fun x => s x ∧ t x) :=
  fun x y e p => ⟨a x y e p.1, b x y e p.2⟩

theorem ideal_join {r : V → V → Prop} {s t : V → Prop}
    (a : Ideal r s) (b : Ideal r t) : Ideal r (fun x => s x ∨ t x) :=
  fun x y e p => Or.elim p (fun h => .inl (a x y e h)) (fun h => .inr (b x y e h))

theorem birkhoff_decomposition {r : V → V → Prop} (refl : ∀ x, r x x)
    {s : V → Prop} (a : Ideal r s) (x : V) : s x ↔ ∃ y, s y ∧ r x y :=
  ⟨fun h => ⟨x,h,refl x⟩, fun ⟨y,h,e⟩ => a x y e h⟩

theorem principal_join_prime {r : V → V → Prop} (refl : ∀ x, r x x)
    {s t : V → Prop} (a : Ideal r s) (b : Ideal r t) (z : V)
    (h : ∀ x, r x z → s x ∨ t x) :
    (∀ x, r x z → s x) ∨ (∀ x, r x z → t x) := by
  rcases h z (refl z) with p|p
  · exact .inl fun x e => a x z e p
  · exact .inr fun x e => b x z e p

theorem meet_distributes (a b c : Prop) : a ∧ (b ∨ c) ↔ (a ∧ b) ∨ (a ∧ c) := by
  constructor
  · rintro ⟨x,y|z⟩
    · exact .inl ⟨x,y⟩
    · exact .inr ⟨x,z⟩
  · rintro (⟨x,y⟩|⟨x,z⟩)
    · exact ⟨x,.inl y⟩
    · exact ⟨x,.inr z⟩

theorem join_distributes (a b c : Prop) : a ∨ (b ∧ c) ↔ (a ∨ b) ∧ (a ∨ c) := by
  constructor
  · rintro (x|⟨y,z⟩)
    · exact ⟨.inl x,.inl x⟩
    · exact ⟨.inr y,.inr z⟩
  · rintro ⟨x|y,u|z⟩
    · exact .inl x
    · exact .inl x
    · exact .inl u
    · exact .inr ⟨y,z⟩

theorem ideal_modular {a b c : Prop} (h : a → c) :
    a ∨ (b ∧ c) ↔ (a ∨ b) ∧ c := by
  constructor
  · rintro (x|⟨y,z⟩)
    · exact ⟨.inl x,h x⟩
    · exact ⟨.inr y,z⟩
  · rintro ⟨x|y,z⟩
    · exact .inl x
    · exact .inr ⟨y,z⟩

inductive Five where
  | bot | a | b | c | top

open Five

/-- In the pentagon a lies below b. In the diamond the two are incomparable. -/
def row (x y z u v : Five) : Five → Five
  | bot => x
  | a => y
  | b => z
  | c => u
  | top => v

def meet (pent : Bool) : Five → Five → Five
  | bot => fun _ => bot
  | a => row bot a (match pent with | true => a | false => bot) bot a
  | b => row bot (match pent with | true => a | false => bot) b bot b
  | c => row bot bot bot c c
  | top => fun x => x

def join (pent : Bool) : Five → Five → Five
  | bot => fun x => x
  | a => row a a (match pent with | true => b | false => top) top top
  | b => row b (match pent with | true => b | false => top) b top top
  | c => row c top top c top
  | top => fun _ => top

theorem meet_symmetry (p : Bool) (x y : Five) : meet p x y = meet p y x := by
  cases p <;> cases x <;> cases y <;> rfl

theorem join_symmetry (p : Bool) (x y : Five) : join p x y = join p y x := by
  cases p <;> cases x <;> cases y <;> rfl

theorem meet_associative (p : Bool) (x y z : Five) :
    meet p (meet p x y) z = meet p x (meet p y z) := by
  cases p <;> cases x <;> cases y <;> cases z <;> rfl

theorem join_associative (p : Bool) (x y z : Five) :
    join p (join p x y) z = join p x (join p y z) := by
  cases p <;> cases x <;> cases y <;> cases z <;> rfl

theorem absorption (p : Bool) (x y : Five) :
    meet p x (join p x y) = x ∧ join p x (meet p x y) = x := by
  cases p <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem diamond_modular (x y z : Five) (h : meet false x z = x) :
    join false x (meet false y z) = meet false (join false x y) z := by
  cases x <;> cases z <;> cases h <;> cases y <;> rfl

theorem diamond_distributive_failure :
    meet false a (join false b c) ≠ join false (meet false a b) (meet false a c) :=
  fun h => Five.noConfusion h

theorem pentagon_modular_failure :
    meet true a b = a ∧ join true a (meet true c b) ≠ meet true (join true a c) b :=
  ⟨rfl, fun h => Five.noConfusion h⟩

theorem pentagon_distributive_failure :
    meet true b (join true a c) ≠ join true (meet true b a) (meet true b c) :=
  fun h => Five.noConfusion h

end ExactCert7.Network

namespace ExactCert7.Sperner
open PExpr Finite Network

/-! ## Pascal's triangle in two nonnegative coordinates

B i j counts subsets with i elements and j omissions. The adjacent
ratio proof uses only the Pascal recurrence. In particular, no division
algorithm or library result on factorials is required.
-/

def next (f : Nat → Int) : Nat → Int
  | 0 => 1
  | j+1 => next f j + f (j+1)

def B : Nat → Nat → Int
  | 0 => fun _ => 1
  | i+1 => next (B i)

theorem pascal (i j : Nat) : B (i+1) (j+1) = B (i+1) j + B i (j+1) := rfl

theorem full (i : Nat) : B i 0 = 1 := by cases i <;> rfl

theorem complement (i j : Nat) : B i j = B j i := by
  induction i generalizing j with
  | zero => exact (full j).symm
  | succ i hi =>
    induction j with
    | zero => rfl
    | succ j hj => rw [pascal, pascal j, hi, hj, iadd_comm]

theorem layer_positive (i j : Nat) : 0 < B i j := by
  induction i generalizing j with
  | zero => exact (by decide : (0 : Int) < 1)
  | succ i hi =>
    induction j with
    | zero => exact (by decide : (0 : Int) < 1)
    | succ j hj => exact ilt_add_pos_nonneg hj (pos_nonneg (hi _))

theorem singletons (j : Nat) : B 1 j = Int.ofNat (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change B 1 j + 1 = Int.ofNat (j+2)
    rw [ih]
    rfl

private theorem balance_step (i j x : Int) :
    j*x+(i+1)*x = (j+1)*x+i*x := by
  exact
    poly_eq_of_norm (values [j, x, i])
      (var 0*var 1 + (var 2 + 1)*var 1)
      ((var 0 + 1)*var 1 + var 2*var 1) rfl

theorem adjacent (i j : Nat) :
    Int.ofNat (i+1) * B (i+1) j = Int.ofNat (j+1) * B i (j+1) := by
  induction i generalizing j with
  | zero =>
    rw [singletons]
    exact (ione_mul _).trans (imul_one _).symm
  | succ i hi =>
    induction j with
    | zero =>
      rw [full, complement (i+1) 1, singletons]
      exact (imul_one _).trans (ione_mul _).symm
    | succ j hj =>
      rw [pascal (i+1) j, pascal i (j+1), imul_add, imul_add, hj, ← hi (j+1)]
      exact balance_step (Int.ofNat (i+1)) (Int.ofNat (j+1)) _

theorem distinguished (i j : Nat) :
    Int.ofNat (i+1) * B (i+1) (j+1) = (Int.ofNat (i+1)+Int.ofNat (j+1))*B i (j+1) := by
  rw [pascal, imul_add, adjacent, iadd_mul, iadd_comm]

theorem triangles (j : Nat) :
    2*B 2 j = Int.ofNat (j+1) * Int.ofNat (j+2) := by
  have h := adjacent 1 j
  rw [singletons] at h
  exact h

private theorem unscale {a x y : Int} (ha : 0 < a) (h : a*x ≤ a*y) : x ≤ y := by
  rcases ile_total x y with p|p
  · exact p
  have e := imul_cancel_ne_zero_af (pos_ne ha)
    (ile_antisymm h (imul_le_left (pos_nonneg ha) p))
  rw [e]
  exact ile_refl_af _

private theorem succ_pos (n : Nat) : 0 < Int.ofNat (n+1) :=
  (ilt_iff_exists_succ _ _).mpr ⟨n,(izero_add _).symm⟩

theorem toward_middle {i j : Nat} (h : i ≤ j) : B i (j+1) ≤ B (i+1) j := by
  apply unscale (succ_pos i)
  rw [adjacent]
  apply imul_le_right (pos_nonneg (layer_positive _ _))
  rcases nat_exists_add_of_le h with ⟨k, hk⟩
  apply (izdiff_le_iff_nonneg _ _).mpr
  exact ⟨k, by rw [← hk, Nat.add_right_comm]; rfl⟩

theorem inward (i j d : Nat) (h : i+d ≤ j) : B i (j+d) ≤ B (i+d) j := by
  induction d generalizing i with
  | zero => exact ile_refl_af _
  | succ d ih =>
    rw [Nat.add_succ, ← Nat.succ_add] at h
    have k := Nat.le_trans (Nat.le_succ i) (Nat.le_trans (Nat.le_add_right _ d) h)
    have g := toward_middle (Nat.le_trans k (Nat.le_add_right j d))
    rw [Nat.add_succ i d, ← Nat.succ_add i d]
    exact ile_trans_af g (ih (i+1) h)

theorem middle_even (i d : Nat) : B i (i+d+d) ≤ B (i+d) (i+d) :=
  inward i (i+d) d (Nat.le_refl _)

theorem middle_odd (i d : Nat) : B i (i+d+1+d) ≤ B (i+d) (i+d+1) :=
  inward i (i+d+1) d (Nat.le_succ _)

theorem middle_tie (i : Nat) : B (i+1) i = B i (i+1) := complement _ _

theorem central_split (i : Nat) : B (i+1) (i+1) = 2*B i (i+1) := by
  rw [pascal, middle_tie, itwo_mul]

theorem central_recurrence (i : Nat) :
    Int.ofNat (i+1)*B (i+1) (i+1) = 2*(Int.ofNat (i+1)+Int.ofNat i)*B i i := by
  rw [central_split, ← imul_assoc, imul_comm _ 2, imul_assoc,
    imul_assoc 2, complement i (i+1)]
  cases i with
  | zero => rfl
  | succ i => rw [distinguished]

/-! Double count pairs of a selected subset and a maximal chain
through it. A row of multiplicity r represents the rational weight
r / number_of_chains. The column budget can also be larger than one. -/

variable {V E : Type}

theorem lym (xs : List V) (chains : List E) (d : V → E → Int)
    (r : V → Int) (rows : ∀ x, total chains (d x) = r x)
    (anti : ∀ y, total xs (fun x => d x y) ≤ 1) :
    total xs r ≤ card chains := by
  rw [← total_congr xs rows, incidence_exchange]
  exact total_mono chains anti

theorem lym_slack (xs : List V) (chains : List E) (d : V → E → Int) :
    card chains - total xs (fun x => total chains (d x)) =
      total chains (fun y => 1 - total xs (fun x => d x y)) := by
  rw [incidence_exchange]
  induction chains with
  | nil => rfl
  | cons y ys ih =>
    change 1 + card ys - (total xs (fun x => d x y) + total ys (fun j => total xs (fun x => d x j))) =
      1 - total xs (fun x => d x y) + total ys (fun j => 1 - total xs (fun x => d x j))
    rw [← ih, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
    rfl

theorem sperner (xs : List V) (r : V → Int) (c m : Int) (hc : 0 < c)
    (hm : 0 ≤ m) (weights : ∀ x, c ≤ m*r x) (budget : total xs r ≤ c) : card xs ≤ m := by
  apply unscale hc
  rw [← layer_constant, imul_comm c m]
  have p := total_mono xs weights
  rw [total_scale] at p
  exact ile_trans_af p (imul_le_left hm budget)

theorem middle_bound (xs : List V) (r : V → Int) (i j : V → Nat) (k : Nat)
    (c : Int) (hc : 0 < c) (hr : ∀ x, 0 ≤ r x)
    (counts : ∀ x, B (i x) (j x) * r x = c)
    (peak : ∀ x, B (i x) (j x) ≤ B k k) (budget : total xs r ≤ c) : card xs ≤ B k k := by
  apply sperner xs r c _ hc (pos_nonneg (layer_positive _ _)) _ budget
  intro x
  rw [← counts x]
  exact imul_le_right (hr x) (peak x)

private theorem left_peak {i j k l : Nat} (size : i+j = k+l) (side : i ≤ k)
    (order : k ≤ l) : B i j ≤ B k l := by
  obtain ⟨d,e⟩ := nat_exists_add_of_le side
  rw [← e, Nat.add_assoc, Nat.add_comm d l] at size
  have u := congrArg Int.ofNat size
  have v : j = l+d := Int.ofNat.inj (iadd_left_cancel (k := Int.ofNat i)
    (x := Int.ofNat j) (y := Int.ofNat (l+d)) u)
  rw [v, ← e]
  exact inward i l d (e.symm ▸ order)

theorem binomial_dominance {i j k l : Nat} (size : i+j = k+l)
    (order : k ≤ l) (center : l ≤ k+1) : B i j ≤ B k l := by
  rcases Nat.lt_or_ge k i with hi|hi
  · rcases Nat.lt_or_ge k j with hj|hj
    · have bad := Nat.add_lt_add_of_lt_of_le hi (Nat.le_trans center hj)
      exact False.elim (Nat.ne_of_lt bad size.symm)
    · rw [complement]
      exact left_peak ((Nat.add_comm j i).trans size) hj order
  · exact left_peak size hi order

/-- A selected set and its complement have sizes i and j. Each
maximal chain containing that set contributes one incidence. -/
theorem sperner_from_incidence (xs : List V) (chains : List E)
    (d : V → E → Int) (i j : V → Nat) (k l : Nat)
    (size : ∀ x, i x + j x = k+l) (order : k ≤ l) (center : l ≤ k+1)
    (live : 0 < card chains) (nn : ∀ x, 0 ≤ total chains (d x))
    (hits : ∀ x, B (i x) (j x) * total chains (d x) = card chains)
    (anti : ∀ y, total xs (fun x => d x y) ≤ 1) : card xs ≤ B k l := by
  apply sperner xs (fun x => total chains (d x)) _ _ live (pos_nonneg (layer_positive _ _))
  · intro x
    rw [← hits x]
    exact imul_le_right (nn x) (binomial_dominance (size x) order center)
  · exact lym xs chains d _ (fun _ => rfl) anti

end ExactCert7.Sperner

namespace ExactCert7.Games

open PExpr Finite Network

/-! ## Balanced families and Shapley values

Rows of the incidence matrix are coalitions. Balance means every player
appears with total weight d. The following implication works for any
number of coalitions and players, with integer weights after clearing
their common denominator.
-/

variable {P C : Type}

theorem budget_exchange (cs : List C) (ps : List P) (m : C → P → Int)
    (w : C → Int) (x : P → Int) :
    dot cs w (fun c => dot ps (m c) x) =
      dot ps x (fun p => dot cs w (fun c => m c p)) := by
  unfold dot
  calc
    _ = total cs (fun c => total ps (fun p => w c * (m c p * x p))) :=
      total_congr cs fun _ => (total_scale _ _ _).symm
    _ = _ := by
      rw [incidence_exchange]
      apply total_congr
      intro p
      rw [← total_scale]
      exact total_congr cs fun c => by rw [← imul_assoc, imul_comm _ (x p)]

theorem bondareva_shapley (cs : List C) (ps : List P) (m : C → P → Int)
    (w v : C → Int) (x : P → Int) (d grand : Int)
    (nn : ∀ c, 0 ≤ w c) (bal : ∀ p, dot cs w (fun c => m c p) = d)
    (core : ∀ c, v c ≤ dot ps (m c) x) (eff : total ps x = grand) :
    dot cs w v ≤ d*grand := by
  have h : dot cs w v ≤ dot cs w (fun c => dot ps (m c) x) :=
    total_mono cs fun c => imul_le_left (nn c) (core c)
  rw [budget_exchange] at h
  rw [← eff, ← total_scale]
  exact ile_trans_af h (total_mono ps fun p => by dsimp only; rw [bal, imul_comm]; exact ile_refl_af _)

theorem unbalanced_obstruction (cs : List C) (ps : List P) (m : C → P → Int)
    (w v : C → Int) (d grand : Int)
    (nn : ∀ c, 0 ≤ w c) (bal : ∀ p, dot cs w (fun c => m c p) = d)
    (gap : d*grand < dot cs w v) :
    ¬ ∃ x, (∀ c, v c ≤ dot ps (m c) x) ∧ total ps x = grand := by
  rintro ⟨x,h,e⟩
  exact exclude_le gap (bondareva_shapley cs ps m w v x d grand nn bal h e)

/-! Write a three-player game in dividend coordinates. The singletons
are x, y, z, the pair dividends are u, v, w and the triple dividend is g.
The Shapley numerator counts all six permutations. -/

def grand (x y z u v w g : Int) := x+y+z+u+v+w+g
def share (x u v g : Int) := 6*x+3*u+3*v+2*g
def margin (x u v g : Int) := x+u+v+g

theorem permutation_sum (x u v g : Int) :
    share x u v g = x+x+(x+u)+(x+v)+margin x u v g+margin x v u g :=
  poly_eq_of_norm (values [x, u, v, g])
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3))
    (var 0 + var 0 + (var 0 + var 1) + (var 0 + var 2) + (var 0 + var 1 + var 2 + var 3) + (var 0 +
      var 2 + var 1 + var 3)) rfl

theorem efficiency (x u v g y w z : Int) :
    share x u v g + share y u w g + share z v w g = 6*grand x y z u v w g :=
  poly_eq_of_norm (values [x, u, v, g, y, w, z])
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3) + (6*var 4 + 3*var 1 + 3*var 5 + 2*var 3) + (6*var 6 +
      3*var 2 + 3*var 5 + 2*var 3))
    (6*(var 0 + var 4 + var 6 + var 1 + var 2 + var 5 + var 3)) rfl

theorem last_marginal (x y z u v w g : Int) :
    grand x y z u v w g - (y+z+w) = margin x u v g :=
  poly_eq_of_norm (values [x, y, z, u, v, w, g])
    ((var 0 + var 1 + var 2 + var 3 + var 4 + var 5 + var 6) - (var 1 + var 2 + var 5))
    ((var 0 + var 3 + var 4 + var 6)) rfl

theorem shapley_contrast (x u v g y w : Int) :
    share x u v g - share y u w g = 3*(2*(x-y)+v-w) :=
  poly_eq_of_norm (values [x, u, v, g, y, w])
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3) - (6*var 4 + 3*var 1 + 3*var 5 + 2*var 3))
    (3*(2*(var 0 - var 4) + var 2 - var 5)) rfl

theorem shapley_interaction (x u v g : Int) :
    share x u v g - share x u 0 0 = 3*v+2*g :=
  poly_eq_of_norm (values [x, u, v, g])
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3) - (6*var 0 + 3*var 1 + 3*0 + 2*0))
    (3*var 2 + 2*var 3) rfl

theorem shapley_linear (x k y u a v b g c : Int) :
    share (x+k*y) (u+k*a) (v+k*b) (g+k*c) = share x u v g + k*share y a b c :=
  poly_eq_of_norm (values [x, k, y, u, a, v, b, g, c])
    ((6*(var 0 + var 1*var 2) + 3*(var 3 + var 1*var 4) + 3*(var 5 + var 1*var 6) + 2*(var 7 + var
      1*var 8)))
    ((6*var 0 + 3*var 3 + 3*var 5 + 2*var 7) + var 1*(6*var 2 + 3*var 4 + 3*var 6 + 2*var 8)) rfl

theorem dummy_value (x : Int) :
    share x 0 0 0 = 6*x :=
  poly_eq_of_norm (values [x])
    ((6*var 0 + 3*0 + 3*0 + 2*0))
    (6*var 0) rfl

theorem dual_dividends (x u v g : Int) :
    share (margin x u v g) (-u-g) (-v-g) g = share x u v g :=
  poly_eq_of_norm (values [x, u, v, g])
    ((6*((var 0 + var 1 + var 2 + var 3)) + 3*(-var 1 - var 3) + 3*(-var 2 - var 3) + 2*var 3))
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3)) rfl

theorem excess_single (x u v g : Int) :
    share x u v g - 6*x = 3*(u+v)+2*g :=
  poly_eq_of_norm (values [x, u, v, g])
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3) - 6*var 0)
    (3*(var 1 + var 2) + 2*var 3) rfl

theorem excess_pair (x u v g y w : Int) :
    share x u v g + share y u w g - 6*(x+y+u) = 3*(v+w)+4*g :=
  poly_eq_of_norm (values [x, u, v, g, y, w])
    ((6*var 0 + 3*var 1 + 3*var 2 + 2*var 3) + (6*var 4 + 3*var 1 + 3*var 5 + 2*var 3) - 6*(var 0 +
      var 4 + var 1))
    (3*(var 2 + var 5) + 4*var 3) rfl

theorem convex_single (u v g : Int) :
    3*(u+v)+2*g = 2*u+2*v+(u+g)+(v+g) :=
  poly_eq_of_norm (values [u, v, g])
    (3*(var 0 + var 1) + 2*var 2)
    (2*var 0 + 2*var 1 + (var 0 + var 2) + (var 1 + var 2)) rfl

theorem convex_pair (v w g : Int) :
    3*(v+w)+4*g = v+w+2*(v+g)+2*(w+g) :=
  poly_eq_of_norm (values [v, w, g])
    (3*(var 0 + var 1) + 4*var 2)
    (var 0 + var 1 + 2*(var 0 + var 2) + 2*(var 1 + var 2)) rfl

theorem balanced_excess (x y z u v w g : Int) :
    2*grand x y z u v w g - ((x+y+u)+(x+z+v)+(y+z+w)) = u+v+w+2*g :=
  poly_eq_of_norm (values [x, y, z, u, v, w, g])
    (2*(var 0 + var 1 + var 2 + var 3 + var 4 + var 5 + var 6) - ((var 0 + var 1 + var 3) + (var 0 +
      var 2 + var 4) + (var 1 + var 2 + var 5)))
    (var 3 + var 4 + var 5 + 2*var 6) rfl

theorem shapley_individual {u v g : Int} (x : Int)
    (a : 0 ≤ u) (b : 0 ≤ v) (c : 0 ≤ u+g) (d : 0 ≤ v+g) :
    6*x ≤ share x u v g := by
  apply ile_of_sub_nonneg
  rw [excess_single, convex_single]
  exact ile_add_nonneg (ile_add_nonneg (ile_add_nonneg
    (imul_nonneg_af (by decide) a) (imul_nonneg_af (by decide) b)) c) d

theorem shapley_pair {v w g : Int} (x y u : Int)
    (a : 0 ≤ v) (b : 0 ≤ w) (c : 0 ≤ v+g) (d : 0 ≤ w+g) :
    6*(x+y+u) ≤ share x u v g + share y u w g := by
  apply ile_of_sub_nonneg
  rw [excess_pair, convex_pair]
  exact ile_add_nonneg (ile_add_nonneg (ile_add_nonneg a b)
    (imul_nonneg_af (by decide) c)) (imul_nonneg_af (by decide) d)

def Demands (a b c x y z : Int) := a ≤ x+y ∧ b ≤ x+z ∧ c ≤ y+z

theorem pair_sum (x y z : Int) :
    (x+y)+(x+z)+(y+z) = 2*(x+y+z) :=
  poly_eq_of_norm (values [x, y, z])
    ((var 0 + var 1) + (var 0 + var 2) + (var 1 + var 2))
    (2*(var 0 + var 1 + var 2)) rfl

theorem pair_gaps (x y a z b c : Int) :
    (x+y-a)+(x+z-b)+(y+z-c) = 2*(x+y+z)-(a+b+c) :=
  poly_eq_of_norm (values [x, y, a, z, b, c])
    ((var 0 + var 1 - var 2) + (var 0 + var 3 - var 4) + (var 1 + var 3 - var 5))
    (2*(var 0 + var 1 + var 3) - (var 2 + var 4 + var 5)) rfl

theorem balanced_pairs {a b c x y z : Int} (h : Demands a b c x y z) :
    a+b+c ≤ 2*(x+y+z) := by
  rw [← pair_sum]
  exact iadd_le_iadd_af (iadd_le_iadd_af h.1 h.2.1) h.2.2

theorem pair_upper {x y z g c : Int} (h : c ≤ y+z) (e : x+y+z = g) :
    x ≤ g-c := by
  apply ile_of_sub_nonneg
  rw [← e, show x+y+z-c-x = y+z-c from
    poly_eq_of_norm (values [x, y, z, c])
      (var 0 + var 1 + var 2 - var 3 - var 0)
      (var 1 + var 2 - var 3) rfl
    ]
  exact isub_nonneg_of_le h

/-- Pair-only feasibility is sufficient as well, over the same integer scale. -/
def apex (g a b : Int) := a+b-g

theorem pair_budget (g a b : Int) :
    apex g a b + (g-b) + (g-a) = g :=
  poly_eq_of_norm (values [g, a, b])
    ((var 1 + var 2 - var 0) + (var 0 - var 2) + (var 0 - var 1))
    (var 0) rfl

theorem pair_contact (g a b : Int) :
    apex g a b + (g-b) = a :=
  poly_eq_of_norm (values [g, a, b])
    ((var 1 + var 2 - var 0) + (var 0 - var 2))
    (var 1) rfl

theorem remaining_slack (g b a c : Int) :
    (g-b)+(g-a)-c = 2*g-(a+b+c) :=
  poly_eq_of_norm (values [g, b, a, c])
    ((var 0 - var 1) + (var 0 - var 2) - var 3)
    (2*var 0 - (var 2 + var 1 + var 3)) rfl

theorem pairs_sufficient {a b c g : Int} (h : a+b+c ≤ 2*g) :
    ∃ x y z, Demands a b c x y z ∧ x+y+z = g := by
  refine ⟨apex g a b,g-b,g-a,?_,pair_budget _ _ _⟩
  unfold Demands
  rw [pair_contact, show apex g a b + (g-a) = b from
    poly_eq_of_norm (values [g, a, b])
      ((var 1 + var 2 - var 0) + (var 0 - var 1))
      (var 2) rfl
    ]
  refine ⟨ile_refl_af _,ile_refl_af _,ile_of_sub_nonneg ?_⟩
  rw [remaining_slack]
  exact isub_nonneg_of_le h

/-- Majority has unit pair dividends and triple dividend minus two. -/
theorem majority_share (q : Int) :
    3*share 0 q q (-2*q) = 6*q :=
  poly_eq_of_norm (values [q])
    (3*(6*0 + 3*var 0 + 3*var 0 + 2*(-2*var 0)))
    (6*var 0) rfl

theorem majority_shortfall (q : Int) :
    6*q - 2*share 0 q q (-2*q) = 2*q :=
  poly_eq_of_norm (values [q])
    (6*var 0 - 2*(6*0 + 3*var 0 + 3*var 0 + 2*(-2*var 0)))
    (2*var 0) rfl

theorem majority_balanced_gap (q : Int) :
    q+q+q - 2*grand 0 0 0 q q q (-2*q) = q :=
  poly_eq_of_norm (values [q])
    (var 0 + var 0 + var 0 - 2*(0 + 0 + 0 + var 0 + var 0 + var 0 + (-2*var 0)))
    (var 0) rfl

theorem relaxation_gap (q d : Int) :
    2*q - ((q-d)+(q-d)+(q-d)) = 3*d-q :=
  poly_eq_of_norm (values [q, d])
    (2*var 0 - ((var 0 - var 1) + (var 0 - var 1) + (var 0 - var 1)))
    (3*var 1 - var 0) rfl

theorem least_core_iff (q d : Int) :
    (∃ x y z, Demands (q-d) (q-d) (q-d) x y z ∧ x+y+z = q) ↔ q ≤ 3*d := by
  constructor
  · rintro ⟨x,y,z,h,e⟩
    have p := isub_nonneg_of_le (balanced_pairs h)
    rw [e, relaxation_gap] at p
    exact ile_of_sub_nonneg p
  · intro h
    apply pairs_sufficient
    apply ile_of_sub_nonneg
    rw [relaxation_gap]
    exact isub_nonneg_of_le h

theorem majority_empty {q : Int} (h : 0 < q) :
    ¬ ∃ x y z, Demands q q q x y z ∧ x+y+z = q := by
  rintro ⟨x,y,z,p,e⟩
  have k := (least_core_iff q 0).mp ⟨x,y,z,by
    have s : q-0 = q := iadd_zero q
    rw [s]; exact p,e⟩
  exact exclude_le h k

theorem uniform_attainment (d : Int) :
    Demands (3*d-d) (3*d-d) (3*d-d) d d d ∧ d+d+d = 3*d := by
  have e : d+d+d = 3*d :=
    poly_eq_of_norm (values [d])
      (var 0 + var 0 + var 0)
      (3*var 0) rfl
  have k : 3*d-d = d+d :=
    poly_eq_of_norm (values [d])
      (3*var 0 - var 0)
      (var 0 + var 0) rfl
  rw [k]
  exact ⟨⟨ile_refl_af _,ile_refl_af _,ile_refl_af _⟩,e⟩

end ExactCert7.Games

namespace ExactCert7.Transport

open Finite PExpr Network
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## Minimum cost with capacity rents

A vertex potential p values the supplies b. The dual pays a rent t on
each unit of capacity. The reduced cost on an arc is the carrier charge
plus rent less the potential drop. The two nonnegative parts of the gap
charge used arcs at their reduced cost and unused capacity at its rent.
-/

variable {V E : Type}

def dropAt (vs : List V) (d : V → E → Int) (p : V → Int) (e : E) :=
  dot vs p (fun v => d v e)

def reduced (vs : List V) (d : V → E → Int) (p : V → Int) (c t : E → Int) (e : E) :=
  c e + t e - dropAt vs d p e

def bill (vs : List V) (es : List E) (b p : V → Int) (u t : E → Int) :=
  dot vs p b - dot es t u

theorem virtual_work (vs : List V) (es : List E) (d : V → E → Int)
    (p : V → Int) (f : E → Int) :
    dot es (dropAt vs d p) f = dot vs p (divAt es d f) := by
  unfold dot dropAt divAt
  unfold dot
  rw [total_congr es (g := fun e => total vs (fun v => p v*d v e*f e)) (fun e => by
    rw [imul_comm, ← total_scale]
    exact total_congr vs fun v => imul_comm _ _), incidence_exchange]
  apply total_congr
  intro v
  rw [← total_scale]
  exact total_congr es fun e => imul_assoc _ _ _

theorem supply_work (vs : List V) (es : List E) (d : V → E → Int)
    (b p : V → Int) (f : E → Int) (h : ∀ v, divAt es d f v = b v) :
    dot es (dropAt vs d p) f = dot vs p b := by
  rw [virtual_work]
  exact total_congr vs (fun v => congrArg (p v * ·) (h v))

theorem circulation_work (vs : List V) (es : List E) (d : V → E → Int)
    (p : V → Int) (f : E → Int) (h : ∀ v, divAt es d f v = 0) :
    dot es (dropAt vs d p) f = 0 := by
  rw [supply_work vs es d (fun _ => 0) p f h]
  exact (total_congr vs fun v => imul_zero (p v)).trans (total_zero vs)

theorem shift_potential (vs : List V) (d : V → E → Int) (p : V → Int)
    (a : Int) (e : E) :
    dropAt vs d (fun v => p v + a) e = dropAt vs d p e + a * boundary vs d e := by
  unfold dropAt dot boundary
  rw [← total_scale, ← total_add]
  exact total_congr vs fun v => iadd_mul _ _ _

theorem invariant_cost (vs : List V) (d : V → E → Int) (p : V → Int)
    (c t : E → Int) (a : Int) (e : E) (h : boundary vs d e = 0) :
    reduced vs d (fun v => p v + a) c t e = reduced vs d p c t e := by
  unfold reduced
  rw [shift_potential, h, imul_zero, iadd_zero]

theorem shift_bill (vs : List V) (es : List E) (b p : V → Int)
    (u t : E → Int) (a : Int) :
    bill vs es b (fun v => p v + a) u t = bill vs es b p u t + a*total vs b := by
  have e : dot vs (fun v => p v+a) b = dot vs p b + a*total vs b := by
    unfold dot
    rw [← total_scale, ← total_add]
    exact total_congr vs fun v => iadd_mul _ _ _
  unfold bill
  rw [e, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, iadd_comm (a*total vs b),
      ← iadd_assoc]

theorem rent_split (c t p u f : Int) :
    c*f-(p*f-t*u) = (c+t-p)*f+t*(u-f) :=
  poly_eq_of_norm (values [c, t, p, u, f])
    (var 0*var 4-(var 2*var 4-var 1*var 3))
    ((var 0+var 1-var 2)*var 4+var 1*(var 3-var 4)) rfl

theorem single_arc_bound {c t p u f : Int} (hf : 0 ≤ f) (hu : f ≤ u)
    (ht : 0 ≤ t) (hp : p ≤ c+t) : p*f-t*u ≤ c*f := by
  apply ile_of_sub_nonneg
  rw [rent_split]
  exact ile_add_nonneg (imul_nonneg_af (isub_nonneg_of_le hp) hf)
    (imul_nonneg_af ht (isub_nonneg_of_le hu))

theorem toll_on_busy {c t p f : Int} (h : (c+t-p)*f = 0) (hf : 0 < f) :
    c+t = p := by
  apply isub_eq_zero_iff.mp
  rw [imul_comm] at h
  exact imul_cancel_ne_zero_af (pos_ne hf) (h.trans (imul_zero _).symm)

theorem rent_on_idle {t u f : Int} (h : t*(u-f) = 0) (hu : f < u) : t = 0 := by
  rw [imul_comm] at h
  exact imul_cancel_ne_zero_af (pos_ne (gap_pos hu)) (h.trans (imul_zero _).symm)

theorem interior_price {c t p u f : Int} (h : (c+t-p)*f = 0) (r : t*(u-f) = 0)
    (hf : 0 < f) (hu : f < u) : c = p := by
  have e := toll_on_busy h hf
  rw [rent_on_idle r hu, iadd_zero] at e
  exact e

theorem negative_forces_full {c t p u f : Int} (h : p ≤ c+t) (r : t*(u-f) = 0)
    (hc : c < p) : u = f := by
  have n : t ≠ 0 := by
    intro z
    rw [z, iadd_zero] at h
    exact exclude_le hc h
  exact isub_eq_zero_iff.mp (imul_cancel_ne_zero_af n (r.trans (imul_zero _).symm))

theorem flow_gap (vs : List V) (es : List E) (d : V → E → Int)
    (b p : V → Int) (u c t f : E → Int) (h : ∀ v, divAt es d f v = b v) :
    dot es c f - bill vs es b p u t =
    dot es (reduced vs d p c t) f + dot es t (fun e => u e-f e) := by
  unfold bill
  rw [← supply_work vs es d b p f h]
  generalize drop : dropAt vs d p = a
  unfold reduced
  rw [drop]
  clear drop h
  induction es with
  | nil => rfl
  | cons i es ih =>
    unfold dot at *
    rw [total, total, total, total, total]
    let x := total es (fun e => c e*f e)
    let y := total es (fun e => a e*f e)
    let z := total es (fun e => t e*u e)
    have split (s k r : Int) : s+x-(k+y-(r+z)) = (s-(k-r)) + (x-(y-z)) :=
      poly_eq_of_norm (values [s, k, r, x, y, z])
        (var 0+var 3-(var 1+var 4-(var 2+var 5)))
        ((var 0-(var 1-var 2)) + (var 3-(var 4-var 5))) rfl
    rw [split, rent_split]
    unfold x y z
    rw [ih, iadd_four_swap]

theorem min_cost_bound (vs : List V) (es : List E) (d : V → E → Int)
    (b p : V → Int) (u c t f : E → Int) (h : ∀ v, divAt es d f v = b v)
    (hf : ∀ e, 0 ≤ f e) (hu : ∀ e, f e ≤ u e) (ht : ∀ e, 0 ≤ t e)
    (hp : ∀ e, 0 ≤ reduced vs d p c t e) : bill vs es b p u t ≤ dot es c f := by
  apply ile_of_sub_nonneg
  rw [flow_gap vs es d b p u c t f h]
  apply ile_add_nonneg
  · rw [← total_zero es]
    exact total_mono es fun e => imul_nonneg_af (hp e) (hf e)
  · rw [← total_zero es]
    exact total_mono es fun e => imul_nonneg_af (ht e) (isub_nonneg_of_le (hu e))

theorem min_cost_tight (vs : List V) (es : List E) (d : V → E → Int)
    (b p : V → Int) (u c t f : E → Int) (h : ∀ v, divAt es d f v = b v)
    (hx : ∀ e, e ∈ es → reduced vs d p c t e * f e = 0)
    (hr : ∀ e, e ∈ es → t e * (u e-f e) = 0) :
    dot es c f = bill vs es b p u t := by
  apply isub_eq_zero_iff.mp
  rw [flow_gap vs es d b p u c t f h]
  have z : dot es (reduced vs d p c t) f = 0 :=
    (cut_tight es _ (fun _ => 0) hx).trans (total_zero es)
  rw [z, izero_add]
  exact (cut_tight es _ (fun _ => 0) hr).trans (total_zero es)

theorem optimal_transport (vs : List V) (es : List E) (d : V → E → Int)
    (b p : V → Int) (u c t f g : E → Int) (h : ∀ v, divAt es d f v = b v)
    (hx : ∀ e, e ∈ es → reduced vs d p c t e * f e = 0)
    (hr : ∀ e, e ∈ es → t e * (u e-f e) = 0) (k : ∀ v, divAt es d g v = b v)
    (hg : ∀ e, 0 ≤ g e) (hu : ∀ e, g e ≤ u e) (ht : ∀ e, 0 ≤ t e)
    (hp : ∀ e, 0 ≤ reduced vs d p c t e) : dot es c f ≤ dot es c g := by
  rw [min_cost_tight vs es d b p u c t f h hx hr]
  exact min_cost_bound vs es d b p u c t g k hg hu ht hp

theorem reprice_transport (vs : List V) (es : List E) (d : V → E → Int)
    (b p : V → Int) (c f : E → Int) (h : ∀ v, divAt es d f v = b v) :
    dot es (fun e => c e + dropAt vs d p e) f = dot es c f + dot vs p b := by
  rw [← supply_work vs es d b p f h]
  unfold dot
  rw [← total_add]
  exact total_congr es fun e => iadd_mul _ _ _

theorem circulation_bound (vs : List V) (es : List E) (d : V → E → Int)
    (p : V → Int) (c f : E → Int) (h : ∀ v, divAt es d f v = 0)
    (hf : ∀ e, 0 ≤ f e) (hc : ∀ e, dropAt vs d p e ≤ c e) : 0 ≤ dot es c f := by
  rw [← circulation_work vs es d p f h]
  exact total_mono es fun e => imul_le_right (hf e) (hc e)

/-! ## Path potentials

Paths list intermediate vertices. Even an empty interior has one arc.
A potential gives a lower bound on each arc and hence on every path,
including closed walks with repeated vertices.
-/

def path (c : V → V → Int) (z : V) : V → List V → Int
  | x, [] => c x z
  | x, y :: ys => c x y + path c z y ys

def residual (c : V → V → Int) (p : V → Int) (x y : V) := c x y - (p x-p y)

theorem path_splice (c : V → V → Int) (x y z : V) (xs ys : List V) :
    path c z x (xs ++ y :: ys) = path c y x xs + path c z y ys := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    exact (congrArg (c x a + ·) (ih a)).trans (iadd_assoc _ _ _).symm

theorem telescope (p : V → Int) (x z : V) (xs : List V) :
    path (fun i j => p i-p j) z x xs = p x-p z := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [path, ih, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, ← iadd_assoc (-p y),
        iadd_neg_left, izero_add]
    rfl

theorem add_weight (c d : V → V → Int) (x z : V) (xs : List V) :
    path (fun i j => c i j + d i j) z x xs = path c z x xs + path d z x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => rw [path, ih, iadd_four_swap]; rfl

theorem path_residual (c : V → V → Int) (p : V → Int) (x z : V) (xs : List V) :
    path (residual c p) z x xs = path c z x xs - (p x-p z) := by
  have h (a b u v : Int) : a-(u-v)+(b-(v-p z)) = a+b-(u-p z) := by
    let w := p z
    exact
      poly_eq_of_norm (values [a, b, u, v, w])
        (var 0-(var 2-var 3)+(var 1-(var 3-var 4)))
        (var 0+var 1-(var 2-var 4)) rfl
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [path, ih]
    exact h ..

theorem closed_walk (c : V → V → Int) (p : V → Int) (x : V) (xs : List V) :
    path (residual c p) x x xs = path c x x xs := by
  rw [path_residual, isub_self]
  exact iadd_zero _

theorem path_mono {c d : V → V → Int} (h : ∀ x y, c x y ≤ d x y) (x z : V) (xs : List V) :
    path c z x xs ≤ path d z x xs := by
  induction xs generalizing x with
  | nil => exact h x z
  | cons y ys ih => exact iadd_le_iadd_af (h x y) (ih y)

theorem path_bound {c : V → V → Int} {p : V → Int} (h : ∀ x y, p x-p y ≤ c x y)
    (x z : V) (xs : List V) : p x-p z ≤ path c z x xs := by
  rw [← telescope p x z xs]
  exact path_mono h x z xs

theorem no_negative_cycle {c : V → V → Int} {p : V → Int} (h : ∀ x y, p x-p y ≤ c x y)
    (x : V) (xs : List V) : 0 ≤ path c x x xs :=
  (isub_self (p x)) ▸ path_bound h x x xs

theorem shortest_witness {c : V → V → Int} {p : V → Int} (h : ∀ x y, p x-p y ≤ c x y)
    (x z : V) (xs ys : List V) (e : path (residual c p) z x xs = 0) :
    path c z x xs ≤ path c z x ys := by
  rw [path_residual] at e
  rw [isub_eq_zero_iff.mp e]
  exact path_bound h _ _ _

theorem detour_penalty (c : V → V → Int) (p : V → Int) (x y z : V) :
    residual c p x y + residual c p y z - residual c p x z =
    c x y + c y z - c x z := by
  have h := path_residual c p x z [y]
  change residual c p x y + residual c p y z = c x y + c y z - (p x-p z) at h
  rw [h]
  have cancel (a b t : Int) : a-t-(b-t) = a-b :=
    poly_eq_of_norm (values [a, b, t])
      (var 0-var 2-(var 1-var 2))
      (var 0-var 1) rfl
  exact cancel ..

/-! ## Assignment and exchanges

Preserving every column sum specifies a permutation of the column
multiset, allowing repeated labels. Prices give a lower bound. Even
strict two-way swap tests need not detect a profitable three-cycle.
-/

def Assign (xs : List V) (ys : List E) (f : V → E) :=
  ∀ q : E → Int, total xs (fun x => q (f x)) = total ys q

def charge (xs : List V) (c : V → E → Int) (f : V → E) :=
  total xs (fun x => c x (f x))

def slack (c : V → E → Int) (p : V → Int) (q : E → Int) (x : V) (y : E) :=
  c x y - (p x + q y)

theorem matching_size {xs : List V} {ys : List E} {f : V → E} (a : Assign xs ys f) :
    card xs = card ys := a (fun _ => 1)

theorem matching_chain {U : Type} {xs : List V} {ys : List E} {zs : List U}
    {f : V → E} {g : E → U} (a : Assign xs ys f) (b : Assign ys zs g) :
    Assign xs zs (fun x => g (f x)) :=
  fun q => (a (fun y => q (g y))).trans (b q)

theorem matching_extend {xs : List V} {ys : List E} {f : V → E} (a : Assign xs ys f)
    (x : V) : Assign (x :: xs) (f x :: ys) f :=
  fun q => congrArg (q (f x) + ·) (a q)

theorem assignment_separable {xs : List V} {ys : List E} {f : V → E}
    (a : Assign xs ys f) (p : V → Int) (q : E → Int) :
    charge xs (fun x y => p x + q y) f = total xs p + total ys q :=
  (total_add xs p (fun x => q (f x))).trans (congrArg (total xs p + ·) (a q))

theorem assignment_bound {xs : List V} {ys : List E} {f : V → E}
    (a : Assign xs ys f) {c : V → E → Int} {p : V → Int} {q : E → Int}
    (h : ∀ x y, p x + q y ≤ c x y) :
    total xs p + total ys q ≤ charge xs c f := by
  rw [← assignment_separable a]
  exact total_mono xs fun x => h x (f x)

theorem assignment_gap {xs : List V} {ys : List E} {f : V → E}
    (a : Assign xs ys f) (c : V → E → Int) (p : V → Int) (q : E → Int) :
    charge xs c f = total xs p + total ys q + charge xs (slack c p q) f := by
  rw [← assignment_separable a]
  unfold charge
  rw [← total_add]
  apply total_congr
  intro x
  unfold slack
  rw [Int.sub_eq_add_neg, iadd_comm (c x _), ← iadd_assoc, iadd_neg_right, izero_add]

theorem assignment_tight {xs : List V} {ys : List E} {f : V → E}
    (a : Assign xs ys f) {c : V → E → Int} {p : V → Int} {q : E → Int}
    (h : ∀ x, x ∈ xs → c x (f x) = p x + q (f x)) :
    charge xs c f = total xs p + total ys q :=
  (cut_tight xs _ _ h).trans (assignment_separable a p q)

theorem assignment_contact {xs : List V} {ys : List E} {f : V → E}
    (a : Assign xs ys f) {c : V → E → Int} {p : V → Int} {q : E → Int}
    (h : ∀ x y, p x + q y ≤ c x y) (e : charge xs c f = total xs p + total ys q) :
    ∀ x, x ∈ xs → c x (f x) = p x + q (f x) := by
  have t := assignment_gap a c p q
  rw [e] at t
  have z : charge xs (slack c p q) f = 0 := iadd_left_cancel (t.symm.trans (iadd_zero _).symm)
  exact fun x hx => isub_eq_zero_iff.mp (zero_residual xs
    (fun i => slack c p q i (f i)) (fun i => isub_nonneg_of_le (h i _)) z x hx)

theorem matching_optimum {xs : List V} {ys : List E} {f g : V → E}
    (a : Assign xs ys f) (b : Assign xs ys g)
    {c : V → E → Int} {p : V → Int} {q : E → Int} (h : ∀ x y, p x + q y ≤ c x y)
    (e : ∀ x, x ∈ xs → c x (f x) = p x + q (f x)) : charge xs c f ≤ charge xs c g := by
  rw [assignment_tight a e]
  exact assignment_bound b h

theorem matching_unique {xs : List V} {ys : List E} {f g : V → E}
    (a : Assign xs ys f) (b : Assign xs ys g)
    {c : V → E → Int} {p : V → Int} {q : E → Int} (h : ∀ x y, p x + q y ≤ c x y)
    (e : ∀ x, x ∈ xs → c x (f x) = p x + q (f x))
    (single : ∀ x y, c x y = p x + q y → y = f x) (t : charge xs c g = charge xs c f) :
    ∀ x, x ∈ xs → g x = f x :=
  fun x hx => single x _ (assignment_contact b h (t.trans (assignment_tight a e)) x hx)

def exchange (c : V → E → Int) (i j : V) (x y : E) :=
  c i y + c j x - (c i x + c j y)

theorem exchange_slack (c : V → E → Int) (p : V → Int) (q : E → Int)
    (i j : V) (x y : E) : exchange (slack c p q) i j x y = exchange c i j x y := by
  let a := c i x
  let b := c i y
  let d := c j x
  let e := c j y
  let r := p i
  let s := p j
  let u := q x
  let v := q y
  exact
    poly_eq_of_norm (values [a, b, d, e, r, s, u, v])
      (var 1-(var 4+var 7)+(var 2-(var 5+var 6))-(var 0-(var 4+var 6)+(var 3-(var 5+var 7))))
      (var 1+var 2-(var 0+var 3)) rfl

theorem exchange_contact {c : V → E → Int} {p : V → Int} {q : E → Int}
    {i j : V} {x y : E} (h : c i x = p i + q x) (k : c j y = p j + q y) :
    exchange c i j x y = slack c p q i y + slack c p q j x := by
  rw [← exchange_slack c p q]
  unfold exchange slack
  rw [h, k, isub_self, isub_self]
  exact iadd_zero _

theorem exchange_bound {c : V → E → Int} {p : V → Int} {q : E → Int}
    {i j : V} {x y : E} (h : c i x = p i + q x) (k : c j y = p j + q y)
    (feas : ∀ u v, p u + q v ≤ c u v) : 0 ≤ exchange c i j x y := by
  rw [exchange_contact h k]
  exact ile_add_nonneg (isub_nonneg_of_le (feas i y)) (isub_nonneg_of_le (feas j x))

theorem quadratic_exchange (i j x y : Int) :
    exchange (fun a b => sq (a-b)) i j x y = 2*(j-i)*(y-x) :=
  poly_eq_of_norm (values [i, j, x, y])
    ((var 0-var 3)*(var 0-var 3)+(var 1-var 2)*(var 1-var 2)-((var 0-var 2)*(var 0-var 2)+(var
      1-var 3)*(var 1-var 3)))
    (2*(var 1-var 0)*(var 3-var 2)) rfl

theorem uncross_line {i j x y : Int} (a : i < j) (b : x < y) :
    sq (i-x) + sq (j-y) < sq (i-y) + sq (j-x) := by
  apply lt_of_gap
  change 0 < exchange (fun a b => sq (a-b)) i j x y
  rw [quadratic_exchange]
  exact imul_pos_af (imul_pos_af (by decide) (gap_pos a)) (gap_pos b)

inductive Stop where
  | a | b | c

open Stop

def rotate : Stop → Stop
  | a => b
  | b => c
  | c => a

def ringCost : Stop → Stop → Int
  | a, b | b, c | c, a => 0
  | a, a | b, b | c, c => 1
  | a, c | b, a | c, b => 3

theorem rotation_assigns : Assign [a,b,c] [a,b,c] rotate := by
  intro q
  change q b + (q c + (q a + 0)) = q a + (q b + (q c + 0))
  rw [iadd_zero, iadd_zero, ← iadd_assoc, iadd_comm (q b + q c)]

theorem swaps_strict (i j : Stop) (h : i ≠ j) : 0 < exchange ringCost i j i j := by
  cases i <;> cases j <;> first | exact False.elim (h rfl) | exact (by decide : (0 : Int) < 1)

theorem rotation_improves :
    charge [a,b,c] ringCost rotate < charge [a,b,c] ringCost id :=
  (by decide : (0 : Int) < 3)

theorem swap_trap_no_prices :
    ¬ ∃ p q : Stop → Int, (∀ i j, p i + q j ≤ ringCost i j) ∧
      (∀ i, ringCost i i = p i + q i) := by
  rintro ⟨p,q,h,e⟩
  exact exclude_le rotation_improves (matching_optimum (f := id) (fun _ => rfl)
    rotation_assigns h (fun i _ => e i))

end ExactCert7.Transport
