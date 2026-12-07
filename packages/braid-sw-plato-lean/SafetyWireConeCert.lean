/-
SPDX-License-Identifier: Apache-2.0
Dual-Gram Safety-Wire Cone-Bypass and Outlier-Dispersion Certificates:
Pure-Init Lean 4.36.0 Formalization of:
  (a) Exact Sparse-Mask Safety-Wire Cone-Bypass Obstruction (general |S| < d,
      unbounded refusal drift, exact cosine sign-flip collapse, and concrete
      m = 8 mutually orthogonal bypass cone witness);
  (b) PC-WSC Dual-Gram Spectral Cone Certificate (linear & Frobenius/Gram
      quadratic cone bounds via Lagrange Cauchy-Schwarz, simultaneous benign &
      safety separation, Benign-Only Blind-Spot Obstruction, exact-Q certificate
      checker soundness, and concrete m = 8 exact-Q witness);
  (c) Exact Sloane Hall Class-III Had.16.3 Orthogonality & 1-Sparse Outlier
      Dispersion.

Zero Mathlib, zero sorry/admit/axiom/unsafe/opaque, zero set_option,
literal [] axioms on every public theorem, leanchecker --fresh RC=0.
-/

namespace SafetyWireConeCert

/-! ## Section 0: Axiom-Free Constructive Nat & Int Arithmetic -/

def D (p n : Nat) : Int := Int.subNatNat p n

theorem if_true_eq {α : Type} (t f : α) : (if true = true then t else f) = t := rfl

theorem if_false_eq {α : Type} (t f : α) : (if false = true then t else f) = f := rfl

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_sub_cancel_af (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

theorem nat_le_of_add_eq {a b k : Nat} (h : a + k = b) : a ≤ b := by
  rw [← h]
  exact Nat.le_add_right a k

theorem nat_le_add_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_sub_of_le_af {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero =>
      rw [Nat.zero_add]
      rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero a h)
      | succ b =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

theorem nat_le_of_add_le_add_left_af {k a b : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.le_of_succ_le_succ h)

theorem nat_lt_or_ge_af (a b : Nat) : a < b ∨ b ≤ a := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact Or.inr (Nat.le_refl 0)
      | succ b => exact Or.inl (Nat.zero_lt_succ b)
  | succ a ih =>
      cases b with
      | zero => exact Or.inr (Nat.zero_le (a + 1))
      | succ b =>
          cases ih b with
          | inl h => exact Or.inl (Nat.succ_lt_succ h)
          | inr h => exact Or.inr (Nat.succ_le_succ h)

theorem nat_eq_of_add_left {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_ble_true_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_le_succ (ih h)

theorem nat_beq_true_eq {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem nat_beq_self (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true_eq hb))

theorem d_pos (p : Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem d_succ_succ (p n : Nat) : D (p + 1) (n + 1) = D p n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub]
  cases h : n - p with
  | zero =>
      rw [Nat.succ_sub_succ_eq_sub]
  | succ k => rfl

theorem d_add_add (p n k : Nat) : D (p + k) (n + k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ p k, Nat.add_succ n k, d_succ_succ, ih]

theorem d_pos_shift (k n : Nat) : D (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := d_add_add k 0 n
  rw [Nat.zero_add] at h
  rw [h, d_pos]

theorem d_neg_ofNat (n : Nat) : D 0 (n + 1) = Int.negSucc n := rfl

theorem d_neg_shift (p k : Nat) : D p (p + (k + 1)) = Int.negSucc k := by
  have h := d_add_add 0 (k + 1) p
  rw [Nat.zero_add, Nat.add_comm (k + 1) p] at h
  rw [h]
  rfl

theorem d_self_zero (p : Nat) : D p p = 0 := by
  have h := d_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

theorem d_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ D p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ D p n = Int.negSucc k) := by
  cases nat_lt_or_ge_af p n with
  | inl hlt =>
      have hsub : p + (n - p) = n := nat_add_sub_of_le_af (Nat.le_of_lt hlt)
      cases hnp : n - p with
      | zero =>
          rw [hnp, Nat.add_zero] at hsub
          rw [hsub] at hlt
          exact False.elim (Nat.lt_irrefl n hlt)
      | succ k =>
          rw [hnp] at hsub
          refine Or.inr ⟨k, hsub.symm, ?_⟩
          rw [← hsub]
          exact d_neg_shift p k
  | inr hle =>
      have hsub : n + (p - n) = p := nat_add_sub_of_le_af hle
      have hdk : D p n = Int.ofNat (p - n) := by
        have h := d_pos_shift (p - n) n
        rw [hsub] at h
        exact h
      exact Or.inl ⟨p - n, hsub.symm, hdk⟩

theorem d_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : D a b = D c d := by
  have h1 : D (a + d) (b + d) = D a b := d_add_add a b d
  have h2 : D (c + b) (d + b) = D c d := d_add_add c d b
  rw [← h1, h, Nat.add_comm b d, h2]

theorem d_add_ofNat (a b : Nat) : Int.ofNat a + Int.ofNat b = D (a + b) 0 := by
  rw [d_pos]
  rfl

theorem pos_add_neg_d (a b : Nat) : Int.ofNat a + Int.negSucc b = D a (b + 1) := rfl

theorem neg_add_pos_d (a b : Nat) : Int.negSucc a + Int.ofNat b = D b (a + 1) := rfl

theorem neg_add_neg_d (a b : Nat) : Int.negSucc a + Int.negSucc b = D 0 ((a + 1) + (b + 1)) := by
  have h1 : (a + 1) + (b + 1) = (a + b + 1) + 1 := by
    rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1), ← Nat.add_assoc a (b + 1) 1,
        ← Nat.add_assoc a b 1]
  rw [h1, d_neg_ofNat]
  rfl

theorem d_add (a b c d : Nat) : D a b + D c d = D (a + c) (b + d) := by
  cases d_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, d_add_ofNat]
          apply d_eq_of_cross
          rw [hk, hl, Nat.add_zero, nat_add_four_swap b k d l, Nat.add_comm (k + l) (b + d)]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, pos_add_neg_d]
          apply d_eq_of_cross
          rw [hk, hl]
          rw [← Nat.add_assoc k b (c + (l + 1)), Nat.add_comm k b,
              ← Nat.add_assoc (b + k) c (l + 1)]
  | inr h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, neg_add_pos_d]
          apply d_eq_of_cross
          rw [hk, hl]
          rw [Nat.add_comm l (a + (k + 1) + d), Nat.add_assoc (a + (k + 1)) d l,
              Nat.add_assoc a (k + 1) (d + l), Nat.add_comm (k + 1) (d + l),
              ← Nat.add_assoc a (d + l) (k + 1)]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, neg_add_neg_d]
          apply d_eq_of_cross
          rw [hk, hl, Nat.zero_add, nat_add_four_swap a (k + 1) c (l + 1)]

theorem d_neg (a b : Nat) : -(D a b) = D b a := by
  cases d_decomp a b with
  | inl h =>
      rcases h with ⟨k, hk, hdk⟩
      rw [hdk]
      cases k with
      | zero =>
          rw [Nat.add_zero] at hk
          rw [hk, d_self_zero]
          rfl
      | succ k =>
          rw [hk, d_neg_shift b k]
          rfl
  | inr h =>
      rcases h with ⟨k, hk, hdk⟩
      rw [hdk, hk, d_pos_shift (k + 1) a]
      rfl

theorem d_sub (a b c d : Nat) : D a b - D c d = D (a + d) (b + c) := by
  change D a b + -(D c d) = D (a + d) (b + c)
  rw [d_neg, d_add]

theorem pos_mul_pos_d (a b : Nat) : Int.ofNat a * Int.ofNat b = D (a * b) 0 := by
  rw [d_pos]
  rfl

theorem pos_mul_neg_d (a b : Nat) : Int.ofNat a * Int.negSucc b = D 0 (a * (b + 1)) := by
  cases a with
  | zero =>
      rw [Nat.zero_mul, d_pos]
      change Int.negOfNat (0 * (b + 1)) = Int.ofNat 0
      rw [Nat.zero_mul]
      rfl
  | succ a =>
      have hmul : (a + 1) * (b + 1) = (a * (b + 1) + b) + 1 := by
        rw [nat_add_mul_af a 1 (b + 1), Nat.one_mul, ← Nat.add_assoc]
      rw [hmul, d_neg_ofNat]
      change Int.negOfNat ((a + 1) * (b + 1)) = Int.negSucc (a * (b + 1) + b)
      rw [hmul]
      rfl

theorem neg_mul_pos_d (a b : Nat) : Int.negSucc a * Int.ofNat b = D 0 ((a + 1) * b) := by
  cases b with
  | zero =>
      rw [Nat.mul_zero, d_pos]
      rfl
  | succ b =>
      have hmul : (a + 1) * (b + 1) = ((a + 1) * b + a) + 1 := by
        rw [Nat.mul_succ, ← Nat.add_assoc]
      rw [hmul, d_neg_ofNat]
      change Int.negOfNat ((a + 1) * (b + 1)) = Int.negSucc ((a + 1) * b + a)
      rw [hmul]
      rfl

theorem neg_mul_neg_d (a b : Nat) : Int.negSucc a * Int.negSucc b = D ((a + 1) * (b + 1)) 0 := by
  rw [d_pos]
  rfl

theorem d_mul (a b c d : Nat) : D a b * D c d = D (a * c + b * d) (a * d + b * c) := by
  cases d_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, pos_mul_pos_d]
          apply d_eq_of_cross
          rw [hk, hl, Nat.add_zero]
          rw [nat_add_mul_af b k (d + l), Nat.mul_add b d l, Nat.mul_add k d l,
              nat_add_mul_af b k d]
          have hL : k * l + (b * d + k * d + (b * d + b * l)) =
                    (b * d + b * d) + (b * l + (k * d + k * l)) := by
            rw [Nat.add_comm (k * l),
                Nat.add_assoc (b * d + k * d) (b * d + b * l) (k * l),
                Nat.add_assoc (b * d) (k * d) ((b * d + b * l) + k * l),
                Nat.add_assoc (b * d) (b * l) (k * l),
                nat_add_mid_swap (k * d) (b * d) (b * l + k * l),
                ← Nat.add_assoc (b * d) (b * d) (k * d + (b * l + k * l)),
                nat_add_mid_swap (k * d) (b * l) (k * l)]
          have hR : (b * d + b * l + (k * d + k * l)) + b * d =
                    (b * d + b * d) + (b * l + (k * d + k * l)) := by
            rw [Nat.add_comm (b * d + b * l + (k * d + k * l)) (b * d),
                ← Nat.add_assoc (b * d) (b * d + b * l) (k * d + k * l),
                ← Nat.add_assoc (b * d) (b * d) (b * l),
                Nat.add_assoc (b * d + b * d) (b * l) (k * d + k * l)]
          rw [hL, hR]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, pos_mul_neg_d]
          apply d_eq_of_cross
          rw [hk, hl, Nat.zero_add]
          rw [nat_add_mul_af b k (c + (l + 1)), Nat.mul_add b c (l + 1),
              Nat.mul_add k c (l + 1), nat_add_mul_af b k c]
          have hL : (b * c + b * (l + 1) + (k * c + k * (l + 1))) + b * c =
                    (b * c + k * c) + (b * c + b * (l + 1)) + k * (l + 1) := by
            rw [Nat.add_comm (b * c + b * (l + 1) + (k * c + k * (l + 1))) (b * c),
                ← Nat.add_assoc (b * c) (b * c + b * (l + 1)) (k * c + k * (l + 1)),
                ← Nat.add_assoc (b * c + (b * c + b * (l + 1))) (k * c) (k * (l + 1)),
                Nat.add_comm (b * c + (b * c + b * (l + 1))) (k * c),
                ← Nat.add_assoc (k * c) (b * c) (b * c + b * (l + 1)),
                Nat.add_comm (k * c) (b * c)]
          rw [hL]
  | inr h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, neg_mul_pos_d]
          apply d_eq_of_cross
          rw [hk, hl, Nat.zero_add]
          rw [Nat.mul_add a d l, nat_add_mul_af a (k + 1) (d + l),
              Nat.mul_add a d l, Nat.mul_add (k + 1) d l, nat_add_mul_af a (k + 1) d]
          have hL : a * d + (a * d + a * l + ((k + 1) * d + (k + 1) * l)) =
                    (a * d + a * l) + (a * d + (k + 1) * d) + (k + 1) * l := by
            rw [Nat.add_comm (a * d) (a * d + a * l + ((k + 1) * d + (k + 1) * l)),
                Nat.add_assoc (a * d + a * l) ((k + 1) * d + (k + 1) * l) (a * d),
                Nat.add_comm ((k + 1) * d + (k + 1) * l) (a * d),
                ← Nat.add_assoc (a * d) ((k + 1) * d) ((k + 1) * l),
                ← Nat.add_assoc (a * d + a * l) (a * d + (k + 1) * d) ((k + 1) * l)]
          rw [hL]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, neg_mul_neg_d]
          apply d_eq_of_cross
          rw [hk, hl, Nat.add_zero]
          rw [Nat.mul_add a c (l + 1), nat_add_mul_af a (k + 1) (c + (l + 1)),
              Nat.mul_add a c (l + 1), Nat.mul_add (k + 1) c (l + 1), nat_add_mul_af a (k + 1) c]
          have hL : (k + 1) * (l + 1) + (a * c + a * (l + 1) + (a * c + (k + 1) * c)) =
                    (a * c + a * c) + ((k + 1) * c + (a * (l + 1) + (k + 1) * (l + 1))) := by
            rw [Nat.add_comm ((k + 1) * (l + 1)),
                Nat.add_assoc (a * c + a * (l + 1)) (a * c + (k + 1) * c) ((k + 1) * (l + 1)),
                Nat.add_assoc (a * c) (a * (l + 1)) ((a * c + (k + 1) * c) + (k + 1) * (l + 1)),
                Nat.add_assoc (a * c) ((k + 1) * c) ((k + 1) * (l + 1)),
                nat_add_mid_swap (a * (l + 1)) (a * c) ((k + 1) * c + (k + 1) * (l + 1)),
                ← Nat.add_assoc (a * c) (a * c) (a * (l + 1) + ((k + 1) * c + (k + 1) * (l + 1))),
                nat_add_mid_swap (a * (l + 1)) ((k + 1) * c) ((k + 1) * (l + 1))]
          have hR : a * c + (a * c + a * (l + 1) + ((k + 1) * c + (k + 1) * (l + 1))) =
                    (a * c + a * c) + ((k + 1) * c + (a * (l + 1) + (k + 1) * (l + 1))) := by
            rw [← Nat.add_assoc (a * c) (a * c + a * (l + 1)) ((k + 1) * c + (k + 1) * (l + 1)),
                ← Nat.add_assoc (a * c) (a * c) (a * (l + 1)),
                Nat.add_assoc (a * c + a * c) (a * (l + 1)) ((k + 1) * c + (k + 1) * (l + 1)),
                nat_add_mid_swap (a * (l + 1)) ((k + 1) * c) ((k + 1) * (l + 1))]
          rw [hL, hR]
          exact (Nat.add_zero _).symm

theorem int_eq_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (d_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem zadd_comm (x y : Int) : x + y = y + x := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rw [d_add, d_add, Nat.add_comm a c, Nat.add_comm b d]

theorem zadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rcases int_eq_D z with ⟨e, f, rfl⟩
  rw [d_add, d_add, d_add, d_add, Nat.add_assoc a c e, Nat.add_assoc b d f]

theorem zzero_add (x : Int) : 0 + x = x := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  have hz : (0 : Int) = D 0 0 := rfl
  rw [hz, d_add, Nat.zero_add, Nat.zero_add]

theorem zadd_zero (x : Int) : x + 0 = x := by
  rw [zadd_comm, zzero_add]

theorem zadd_neg_self (x : Int) : x + (-x) = 0 := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rw [d_neg, d_add, Nat.add_comm b a, d_self_zero]

theorem zsub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

theorem zsub_self (x : Int) : x - x = 0 := zadd_neg_self x

theorem zsub_zero (x : Int) : x - 0 = x := by
  rw [zsub_eq_add_neg]
  exact zadd_zero x

theorem zneg_neg (x : Int) : -(-x) = x := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rw [d_neg, d_neg]

theorem zneg_add (x y : Int) : -(x + y) = (-x) + (-y) := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rw [d_add, d_neg, d_neg, d_neg, d_add]

theorem zadd_sub_cancel (x y : Int) : (x + y) - y = x := by
  rw [zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero]

theorem zsub_add_cancel (x y : Int) : (x - y) + y = x := by
  rw [zsub_eq_add_neg, zadd_assoc, zadd_comm (-y) y, zadd_neg_self, zadd_zero]

theorem zadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [zadd_assoc a b (c + d), ← zadd_assoc b c d, zadd_comm b c,
      zadd_assoc c b d, ← zadd_assoc a c (b + d)]

theorem zmul_comm (x y : Int) : x * y = y * x := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rw [d_mul, d_mul, Nat.mul_comm a c, Nat.mul_comm b d,
      Nat.mul_comm a d, Nat.mul_comm b c, Nat.add_comm (d * a) (c * b)]

theorem zmul_zero (x : Int) : x * 0 = 0 := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  have hz : (0 : Int) = D 0 0 := rfl
  rw [hz, d_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem zzero_mul (x : Int) : 0 * x = 0 := by
  rw [zmul_comm, zmul_zero]

theorem zmul_one (x : Int) : x * 1 = x := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = D 1 0 := rfl
  rw [h1, d_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero, Nat.zero_add]

theorem zone_mul (x : Int) : 1 * x = x := by
  rw [zmul_comm, zmul_one]

theorem zmul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rw [d_neg, d_mul, d_mul, d_neg, Nat.add_comm (a * d) (b * c), Nat.add_comm (a * c) (b * d)]

theorem zneg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [zmul_comm, zmul_neg, zmul_comm]

theorem zneg_mul_neg (x y : Int) : (-x) * (-y) = x * y := by
  rw [zneg_mul, zmul_neg, zneg_neg]

theorem zmul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rcases int_eq_D z with ⟨e, f, rfl⟩
  rw [d_add, d_mul, d_mul, d_mul, d_add,
      Nat.mul_add a c e, Nat.mul_add b d f, Nat.mul_add a d f, Nat.mul_add b c e,
      nat_add_four_swap (a * c) (a * e) (b * d) (b * f),
      nat_add_four_swap (a * d) (a * f) (b * c) (b * e)]

theorem zadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [zmul_comm, zmul_add, zmul_comm z x, zmul_comm z y]

theorem zmul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [zsub_eq_add_neg, zmul_add, zmul_neg, ← zsub_eq_add_neg]

theorem zsub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [zsub_eq_add_neg, zadd_mul, zneg_mul, ← zsub_eq_add_neg]

theorem zmul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_eq_D x with ⟨a, b, rfl⟩
  rcases int_eq_D y with ⟨c, d, rfl⟩
  rcases int_eq_D z with ⟨e, f, rfl⟩
  rw [d_mul, d_mul, d_mul, d_mul]
  rw [nat_add_mul_af (a * c) (b * d) e, nat_add_mul_af (a * d) (b * c) f,
      nat_add_mul_af (a * c) (b * d) f, nat_add_mul_af (a * d) (b * c) e,
      Nat.mul_add a (c * e) (d * f), Nat.mul_add b (c * f) (d * e),
      Nat.mul_add a (c * f) (d * e), Nat.mul_add b (c * e) (d * f),
      nat_mul_assoc_af a c e, nat_mul_assoc_af b d e, nat_mul_assoc_af a d f, nat_mul_assoc_af b c f,
      nat_mul_assoc_af a c f, nat_mul_assoc_af b d f, nat_mul_assoc_af a d e, nat_mul_assoc_af b c e]
  rw [nat_add_four_swap (a * (c * e)) (b * (d * e)) (a * (d * f)) (b * (c * f)),
      Nat.add_comm (b * (d * e)) (b * (c * f)),
      nat_add_four_swap (a * (c * f)) (b * (d * f)) (a * (d * e)) (b * (c * e)),
      Nat.add_comm (b * (d * f)) (b * (c * e))]

theorem zsq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [zsub_mul, zmul_sub, zmul_sub, zmul_comm y x]
  have h2 : (2 : Int) * (x * y) = x * y + x * y := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, zadd_mul, zone_mul]
  rw [h2, zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg,
      zneg_add, zneg_neg, zadd_assoc, ← zadd_assoc (-(x * y)) (-(x * y)) (y * y),
      ← zadd_assoc (x * x) (-(x * y) + -(x * y)) (y * y), zneg_add]

theorem znonneg_elim : ∀ {z : Int}, Int.NonNeg z → ∃ k : Nat, z = Int.ofNat k
  | _, Int.NonNeg.mk k => ⟨k, rfl⟩

theorem znonneg_intro {z : Int} {k : Nat} (h : z = Int.ofNat k) : Int.NonNeg z := by
  rw [h]
  exact Int.NonNeg.mk k

theorem zle_elim {x y : Int} (h : x ≤ y) : ∃ k : Nat, y - x = Int.ofNat k :=
  znonneg_elim h

theorem zle_intro {x y : Int} {k : Nat} (h : y - x = Int.ofNat k) : x ≤ y :=
  znonneg_intro h

theorem zlt_elim {x y : Int} (h : x < y) : ∃ k : Nat, y - (x + 1) = Int.ofNat k :=
  znonneg_elim h

theorem znonneg_ofNat (n : Nat) : (0 : Int) ≤ Int.ofNat n :=
  zle_intro (zsub_zero (Int.ofNat n))

theorem zle_of_nonneg_diff {x y : Int} (h : (0 : Int) ≤ y - x) : x ≤ y := by
  rcases zle_elim h with ⟨k, hk⟩
  rw [zsub_zero] at hk
  exact zle_intro hk

theorem znonneg_diff_of_le {x y : Int} (h : x ≤ y) : (0 : Int) ≤ y - x := by
  rcases zle_elim h with ⟨k, hk⟩
  exact zle_intro (by rw [zsub_zero, hk])

theorem znonneg_add {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) : (0 : Int) ≤ x + y := by
  rcases zle_elim hx with ⟨a, ha⟩
  rcases zle_elim hy with ⟨b, hb⟩
  rw [zsub_zero] at ha hb
  have hsum : x + y = Int.ofNat (a + b) := by
    rw [ha, hb]
    rfl
  rw [hsum]
  exact znonneg_ofNat (a + b)

theorem znonneg_mul {x y : Int} (hx : (0 : Int) ≤ x) (hy : (0 : Int) ≤ y) : (0 : Int) ≤ x * y := by
  rcases zle_elim hx with ⟨a, ha⟩
  rcases zle_elim hy with ⟨b, hb⟩
  rw [zsub_zero] at ha hb
  have hprod : x * y = Int.ofNat (a * b) := by
    rw [ha, hb]
    rfl
  rw [hprod]
  exact znonneg_ofNat (a * b)

theorem zle_refl (x : Int) : x ≤ x := by
  apply zle_of_nonneg_diff
  rw [zsub_self]
  exact znonneg_ofNat 0

theorem zle_trans {x y z : Int} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  apply zle_of_nonneg_diff
  have hd : z - x = (y - x) + (z - y) := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg,
        zadd_comm y (-x), zadd_assoc (-x) y (z + -y),
        zadd_comm z (-y), ← zadd_assoc y (-y) z, zadd_neg_self, zzero_add, zadd_comm (-x) z]
  rw [hd]
  exact znonneg_add (znonneg_diff_of_le h1) (znonneg_diff_of_le h2)

theorem zle_add_both {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  apply zle_of_nonneg_diff
  have hd : (b + d) - (a + c) = (b - a) + (d - c) := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add,
        zadd_four_swap b d (-a) (-c)]
  rw [hd]
  exact znonneg_add (znonneg_diff_of_le h1) (znonneg_diff_of_le h2)

theorem zle_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  zle_add_both h (zle_refl c)

theorem zle_add_left {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  zle_add_both (zle_refl c) h

theorem zle_mul_nonneg_left {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  apply zle_of_nonneg_diff
  rw [← zmul_sub]
  exact znonneg_mul hc (znonneg_diff_of_le h)

theorem zle_mul_nonneg_right {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [zmul_comm a c, zmul_comm b c]
  exact zle_mul_nonneg_left hc h

theorem zle_mul_both_nonneg {a b c d : Int}
    (ha : (0 : Int) ≤ a) (hd : (0 : Int) ≤ d) (h1 : a ≤ b) (h2 : c ≤ d) :
    a * c ≤ b * d :=
  zle_trans (zle_mul_nonneg_left ha h2) (zle_mul_nonneg_right hd h1)

theorem zsq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  cases x with
  | ofNat n =>
      exact znonneg_ofNat (n * n)
  | negSucc n =>
      rw [neg_mul_neg_d, d_pos]
      exact znonneg_ofNat ((n + 1) * (n + 1))

theorem znonneg_of_two_mul_nonneg {x : Int} (h : (0 : Int) ≤ 2 * x) : (0 : Int) ≤ x := by
  cases x with
  | ofNat n => exact znonneg_ofNat n
  | negSucc n =>
      have hmul : (2 : Int) * Int.negSucc n = Int.negSucc (2 * n + 1) := by
        have hp := pos_mul_neg_d 2 n
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by
          rw [Nat.mul_succ, Nat.add_assoc (2 * n) 1 1]
        rw [h2, d_neg_ofNat] at hp
        exact hp
      rcases zle_elim h with ⟨k, hk⟩
      rw [zsub_zero, hmul] at hk
      cases hk

theorem zle_of_two_mul_le {a b : Int} (h : 2 * a ≤ 2 * b) : a ≤ b := by
  apply zle_of_nonneg_diff
  apply znonneg_of_two_mul_nonneg
  rw [zmul_sub]
  exact znonneg_diff_of_le h

theorem zofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ k =>
      have hd : Int.ofNat (k + 1) - (0 + 1) = Int.ofNat k := by
        have h1 : Int.ofNat (k + 1) = D (k + 1) 0 := (d_pos (k + 1)).symm
        have h2 : (0 + 1 : Int) = D 1 0 := rfl
        rw [h1, h2, d_sub, Nat.add_zero, Nat.zero_add]
        have hs := d_pos_shift k 1
        rw [Nat.add_comm 1 k] at hs
        exact hs
      exact zle_intro hd

theorem zle_of_lt_af {a b : Int} (h : a < b) : a ≤ b := by
  rcases zlt_elim h with ⟨k, hk⟩
  have hdiff : b - a = Int.ofNat (k + 1) := by
    have h2 : b - a = (b - (a + 1)) + 1 := by
      rw [zsub_eq_add_neg, zsub_eq_add_neg, zneg_add,
          zadd_assoc b (-a + -1) 1, zadd_assoc (-a) (-1) 1,
          zadd_comm (-1) 1, zadd_neg_self, zadd_zero]
    rw [h2, hk]
    rfl
  exact zle_intro hdiff

theorem znonneg_of_pos {a : Int} (h : (0 : Int) < a) : (0 : Int) ≤ a :=
  zle_of_lt_af h

theorem zlt_of_le_sub_one {a b : Int} (h : a + 1 ≤ b) : a < b := h

theorem zpos_mul_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) : (0 : Int) < a * b := by
  rcases zlt_elim ha with ⟨k, hk⟩
  rcases zlt_elim hb with ⟨l, hl⟩
  have hae : a = Int.ofNat (k + 1) := by
    rw [← zsub_add_cancel a 1]
    have h0 : (0 + 1 : Int) = 1 := rfl
    rw [h0] at hk
    rw [hk]
    rfl
  have hbe : b = Int.ofNat (l + 1) := by
    rw [← zsub_add_cancel b 1]
    have h0 : (0 + 1 : Int) = 1 := rfl
    rw [h0] at hl
    rw [hl]
    rfl
  rw [hae, hbe]
  have hprod : Int.ofNat (k + 1) * Int.ofNat (l + 1) = Int.ofNat ((k + 1) * (l + 1)) := rfl
  rw [hprod]
  apply zofNat_pos
  rw [Nat.mul_succ]
  exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) (Nat.le_add_left (k + 1) ((k + 1) * l))

/-! ## Section 1: Finite Sums, Dot Products, and Exact Cauchy-Schwarz -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_zero_eq (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ_eq (k : Nat) (f : Nat → Int) : sumRange (k + 1) f = sumRange k f + f k := rfl

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumRange_succ_eq, ih, zadd_zero]

theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i : Nat, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumRange_succ_eq, sumRange_succ_eq]
      have hrec : sumRange n f = sumRange n g :=
        ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      rw [hrec, h n (Nat.lt_succ_self n)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero =>
      rw [sumRange_zero_eq, sumRange_zero_eq, sumRange_zero_eq, zadd_zero]
  | succ n ih =>
      rw [sumRange_succ_eq, sumRange_succ_eq, sumRange_succ_eq, ih, zadd_four_swap]

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero =>
      rw [sumRange_zero_eq, sumRange_zero_eq, sumRange_zero_eq, zsub_zero]
  | succ n ih =>
      rw [sumRange_succ_eq, sumRange_succ_eq, sumRange_succ_eq, ih]
      change (sumRange n f - sumRange n g) + (f n - g n) =
             (sumRange n f + f n) - (sumRange n g + g n)
      rw [zsub_eq_add_neg, zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zadd_four_swap]

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero =>
      rw [sumRange_zero_eq, sumRange_zero_eq, zmul_zero]
  | succ n ih =>
      rw [sumRange_succ_eq, sumRange_succ_eq, ih, ← zmul_add]

theorem sumRange_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero =>
      rw [sumRange_zero_eq, sumRange_zero_eq, zzero_mul]
  | succ n ih =>
      rw [sumRange_succ_eq, sumRange_succ_eq, ih, ← zadd_mul]

theorem sumRange_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i : Nat, i < n → (0 : Int) ≤ f i) : (0 : Int) ≤ sumRange n f := by
  induction n with
  | zero => exact zle_refl 0
  | succ n ih =>
      rw [sumRange_succ_eq]
      exact znonneg_add
        (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
        (h n (Nat.lt_succ_self n))

theorem sumRange_le_sumRange (n : Nat) (f g : Nat → Int)
    (h : ∀ i : Nat, i < n → f i ≤ g i) : sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact zle_refl 0
  | succ n ih =>
      rw [sumRange_succ_eq, sumRange_succ_eq]
      exact zle_add_both
        (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
        (h n (Nat.lt_succ_self n))

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero =>
      rw [sumRange_zero_eq]
      have hz : Int.ofNat 0 = (0 : Int) := rfl
      rw [hz, zzero_mul]
  | succ n ih =>
      rw [sumRange_succ_eq, ih]
      have hs : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hs, zadd_mul, zone_mul]

theorem sumRange_le_const (n : Nat) (f : Nat → Int) (L : Int)
    (h : ∀ i : Nat, i < n → f i ≤ L) :
    sumRange n f ≤ Int.ofNat n * L := by
  rw [← sumRange_const n L]
  exact sumRange_le_sumRange n f (fun _ => L) h

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
      rw [sumRange_zero_eq]
      have hz : (fun j => sumRange 0 (fun i => f i j)) = (fun _ => (0 : Int)) := rfl
      rw [hz, sumRange_zero]
  | succ m ih =>
      rw [sumRange_succ_eq, ih]
      have hs : (fun j => sumRange (m + 1) (fun i => f i j)) =
                (fun j => sumRange m (fun i => f i j) + f m j) := rfl
      rw [hs, sumRange_add]

theorem sumRange_indicator (d j : Nat) (hj : j < d) (val : Int) :
    sumRange d (fun i => if Nat.beq i j then val else 0) = val := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero j hj)
  | succ d ih =>
      rw [sumRange_succ_eq]
      cases nat_lt_or_ge_af j d with
      | inl hlt =>
          have hne : d ≠ j := by
            intro heq
            rw [heq] at hlt
            exact Nat.lt_irrefl j hlt
          rw [ih hlt]
          change val + (if Nat.beq d j then val else 0) = val
          rw [nat_beq_false_of_ne hne, if_false_eq, zadd_zero]
      | inr hge =>
          have hle : j ≤ d := Nat.le_of_succ_le_succ hj
          have heq : j = d := Nat.le_antisymm hle hge
          have hzero : sumRange d (fun i => if Nat.beq i j then val else 0) = 0 := by
            rw [sumRange_congr d (fun i => if Nat.beq i j then val else 0) (fun _ => 0)]
            · exact sumRange_zero d
            · intro i hi
              have hne : i ≠ j := by
                intro hieq
                rw [hieq, heq] at hi
                exact Nat.lt_irrefl d hi
              rw [nat_beq_false_of_ne hne, if_false_eq]
          rw [hzero, zzero_add]
          change (if Nat.beq d j then val else 0) = val
          rw [← heq, nat_beq_self, if_true_eq]

def dot (d : Nat) (x y : Nat → Int) : Int :=
  sumRange d (fun i => x i * y i)

def normSq (d : Nat) (x : Nat → Int) : Int :=
  dot d x x

def basisVec (j : Nat) : Nat → Int :=
  fun i => if Nat.beq i j then 1 else 0

def scaleVec (a : Int) (x : Nat → Int) : Nat → Int :=
  fun i => a * x i

def addVec (x y : Nat → Int) : Nat → Int :=
  fun i => x i + y i

def coneVec (m : Nat) (c : Nat → Int) (U : Nat → Nat → Int) : Nat → Int :=
  fun i => sumRange m (fun k => c k * U k i)

def matVec (d_in : Nat) (A : Nat → Nat → Int) (x : Nat → Int) : Nat → Int :=
  fun r => dot d_in (A r) x

theorem normSq_nonneg (d : Nat) (x : Nat → Int) : (0 : Int) ≤ normSq d x := by
  unfold normSq dot
  exact sumRange_nonneg d (fun i => x i * x i) (fun i _ => zsq_nonneg (x i))

theorem dot_add_right (d : Nat) (x y z : Nat → Int) :
    dot d x (addVec y z) = dot d x y + dot d x z := by
  unfold dot addVec
  rw [← sumRange_add]
  exact sumRange_congr d _ _ (fun i _ => zmul_add (x i) (y i) (z i))

theorem dot_scale_right (d : Nat) (x y : Nat → Int) (a : Int) :
    dot d x (scaleVec a y) = a * dot d x y := by
  unfold dot scaleVec
  rw [← sumRange_mul_left]
  exact sumRange_congr d _ _ (fun i _ => by
    rw [zmul_comm a (y i), ← zmul_assoc, zmul_comm (x i) (y i), zmul_assoc, zmul_comm (x i) a,
        ← zmul_assoc, zmul_comm (y i) a, zmul_assoc])

theorem dot_basis_right (d j : Nat) (hj : j < d) (x : Nat → Int) :
    dot d x (basisVec j) = x j := by
  unfold dot basisVec
  have hcongr :
      sumRange d (fun i => x i * (if Nat.beq i j then 1 else 0)) =
      sumRange d (fun i => if Nat.beq i j then x j else 0) := by
    apply sumRange_congr
    intro i _
    cases hb : Nat.beq i j with
    | true =>
        rw [nat_beq_true_eq hb, if_true_eq, if_true_eq, zmul_one]
    | false =>
        rw [if_false_eq, if_false_eq, zmul_zero]
  rw [hcongr]
  exact sumRange_indicator d j hj (x j)

theorem dot_cone_right (d m : Nat) (r c : Nat → Int) (U : Nat → Nat → Int) :
    dot d r (coneVec m c U) = sumRange m (fun k => c k * dot d r (U k)) := by
  unfold dot coneVec
  have h1 :
      sumRange d (fun i => r i * sumRange m (fun k => c k * U k i)) =
      sumRange d (fun i => sumRange m (fun k => r i * (c k * U k i))) :=
    sumRange_congr d _ _ (fun i _ => (sumRange_mul_left m (r i) (fun k => c k * U k i)).symm)
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro k _
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro i _
  rw [← zmul_assoc, zmul_comm (r i) (c k), zmul_assoc]

theorem matVec_cone (d_in m : Nat) (E : Nat → Nat → Int) (c : Nat → Int)
    (U : Nat → Nat → Int) (row : Nat) :
    matVec d_in E (coneVec m c U) row =
    sumRange m (fun k => c k * matVec d_in E (U k) row) :=
  dot_cone_right d_in m (E row) c U

theorem lagrange_identity_int (n : Nat) (x y : Nat → Int) :
    sumRange n (fun i => sumRange n (fun j =>
      (x i * y j - x j * y i) * (x i * y j - x j * y i))) =
    2 * (normSq n x * normSq n y - dot n x y * dot n x y) := by
  have hexpand :
      sumRange n (fun i => sumRange n (fun j =>
        (x i * y j - x j * y i) * (x i * y j - x j * y i))) =
      sumRange n (fun i => sumRange n (fun j =>
        ((x i * x i) * (y j * y j) - 2 * ((x i * y i) * (x j * y j))) +
        (x j * x j) * (y i * y i))) := by
    apply sumRange_congr
    intro i _
    apply sumRange_congr
    intro j _
    rw [zsq_sub]
    have ht1 : (x i * y j) * (x i * y j) = (x i * x i) * (y j * y j) := by
      rw [zmul_assoc, ← zmul_assoc (y j) (x i) (y j), zmul_comm (y j) (x i),
          zmul_assoc (x i) (y j) (y j), ← zmul_assoc]
    have ht2 : (x i * y j) * (x j * y i) = (x i * y i) * (x j * y j) := by
      rw [zmul_assoc, ← zmul_assoc (y j) (x j) (y i), zmul_comm (y j) (x j),
          zmul_assoc (x j) (y j) (y i), zmul_comm (y j) (y i),
          ← zmul_assoc (x j) (y i) (y j), zmul_comm (x j) (y i),
          zmul_assoc (y i) (x j) (y j), ← zmul_assoc]
    have ht3 : (x j * y i) * (x j * y i) = (x j * x j) * (y i * y i) := by
      rw [zmul_assoc, ← zmul_assoc (y i) (x j) (y i), zmul_comm (y i) (x j),
          zmul_assoc (x j) (y i) (y i), ← zmul_assoc]
    rw [ht1, ht2, ht3]
  rw [hexpand]
  have hsplit :
      sumRange n (fun i => sumRange n (fun j =>
        ((x i * x i) * (y j * y j) - 2 * ((x i * y i) * (x j * y j))) +
        (x j * x j) * (y i * y i))) =
      (sumRange n (fun i => sumRange n (fun j => (x i * x i) * (y j * y j))) -
       sumRange n (fun i => sumRange n (fun j => 2 * ((x i * y i) * (x j * y j))))) +
      sumRange n (fun i => sumRange n (fun j => (x j * x j) * (y i * y i))) := by
    have h1 :
        sumRange n (fun i => sumRange n (fun j =>
          ((x i * x i) * (y j * y j) - 2 * ((x i * y i) * (x j * y j))) +
          (x j * x j) * (y i * y i))) =
        sumRange n (fun i =>
          (sumRange n (fun j => (x i * x i) * (y j * y j)) -
           sumRange n (fun j => 2 * ((x i * y i) * (x j * y j)))) +
          sumRange n (fun j => (x j * x j) * (y i * y i))) := by
      apply sumRange_congr
      intro i _
      rw [sumRange_add, sumRange_sub]
    rw [h1, sumRange_add, sumRange_sub]
  rw [hsplit]
  have hA :
      sumRange n (fun i => sumRange n (fun j => (x i * x i) * (y j * y j))) =
      normSq n x * normSq n y := by
    unfold normSq dot
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro i _
    rw [sumRange_mul_left]
  have hB :
      sumRange n (fun i => sumRange n (fun j => 2 * ((x i * y i) * (x j * y j)))) =
      2 * (dot n x y * dot n x y) := by
    unfold dot
    have hinner :
        sumRange n (fun i => sumRange n (fun j => 2 * ((x i * y i) * (x j * y j)))) =
        sumRange n (fun i => 2 * ((x i * y i) * sumRange n (fun j => x j * y j))) := by
      apply sumRange_congr
      intro i _
      rw [sumRange_mul_left, sumRange_mul_left]
    rw [hinner, sumRange_mul_left, sumRange_mul_right]
  have hC :
      sumRange n (fun i => sumRange n (fun j => (x j * x j) * (y i * y i))) =
      normSq n x * normSq n y := by
    unfold normSq dot
    rw [sumRange_swap]
    rw [← sumRange_mul_right]
    apply sumRange_congr
    intro j _
    rw [sumRange_mul_left]
  rw [hA, hB, hC]
  have htwo : ∀ a b : Int, (a - 2 * b) + a = 2 * (a - b) := by
    intro a b
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [zmul_sub, h2, zadd_mul, zone_mul, zadd_mul, zone_mul,
        zsub_eq_add_neg, zsub_eq_add_neg,
        zadd_comm (a + -(b + b)) a, ← zadd_assoc]
  exact htwo (normSq n x * normSq n y) (dot n x y * dot n x y)

theorem cauchy_schwarz_int (n : Nat) (x y : Nat → Int) :
    dot n x y * dot n x y ≤ normSq n x * normSq n y := by
  apply zle_of_two_mul_le
  apply zle_of_nonneg_diff
  rw [← zmul_sub, ← lagrange_identity_int n x y]
  exact sumRange_nonneg n _ (fun i _ =>
    sumRange_nonneg n _ (fun j _ => zsq_nonneg (x i * y j - x j * y i)))

/-! ## Section 2: Part (a) — Sparse-Mask Safety-Wire Cone-Bypass Obstruction -/

def maskCount : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, S => maskCount k S + (if S k then 1 else 0)

def wireEnergy (d : Nat) (S : Nat → Bool) (v : Nat → Int) : Int :=
  sumRange d (fun i => if S i then v i * v i else 0)

theorem pigeonhole_unmasked_coord (d : Nat) (S : Nat → Bool) (h : maskCount d S < d) :
    ∃ j : Nat, j < d ∧ S j = false := by
  induction d with
  | zero => exact False.elim (Nat.not_lt_zero (maskCount 0 S) h)
  | succ d ih =>
      cases hs : S d with
      | false =>
          exact ⟨d, Nat.lt_succ_self d, hs⟩
      | true =>
          unfold maskCount at h
          rw [hs] at h
          have hlt : maskCount d S < d := Nat.lt_of_succ_lt_succ h
          rcases ih hlt with ⟨j, hj, hSj⟩
          exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self d), hSj⟩

theorem wireEnergy_nonneg (d : Nat) (S : Nat → Bool) (v : Nat → Int) :
    (0 : Int) ≤ wireEnergy d S v := by
  unfold wireEnergy
  apply sumRange_nonneg
  intro i _
  cases S i with
  | true => exact zsq_nonneg (v i)
  | false => exact zle_refl 0

theorem wireEnergy_zero_of_disjoint (d : Nat) (S : Nat → Bool) (v : Nat → Int)
    (hdisj : ∀ i : Nat, i < d → S i = true → v i = 0) :
    wireEnergy d S v = 0 := by
  unfold wireEnergy
  rw [sumRange_congr d _ (fun _ => 0)]
  · exact sumRange_zero d
  · intro i hi
    cases hs : S i with
    | false => rfl
    | true =>
        rw [hdisj i hi hs, zmul_zero, if_true_eq]

theorem basis_zero_wire_energy (d j : Nat) (S : Nat → Bool) (hSj : S j = false) (a : Int) :
    wireEnergy d S (scaleVec a (basisVec j)) = 0 := by
  apply wireEnergy_zero_of_disjoint
  intro i _ hSi
  unfold scaleVec basisVec
  have hne : i ≠ j := by
    intro heq
    rw [heq] at hSi
    rw [hSj] at hSi
    cases hSi
  rw [nat_beq_false_of_ne hne, if_false_eq, zmul_zero]

theorem cone_complement_zero_wire_energy (d m : Nat) (S : Nat → Bool)
    (U : Nat → Nat → Int) (c : Nat → Int)
    (hsupp : ∀ k : Nat, k < m → ∀ i : Nat, i < d → S i = true → U k i = 0) :
    wireEnergy d S (coneVec m c U) = 0 := by
  apply wireEnergy_zero_of_disjoint
  intro i hi hSi
  unfold coneVec
  rw [sumRange_congr m _ (fun _ => 0)]
  · exact sumRange_zero m
  · intro k hk
    rw [hsupp k hk i hi hSi, zmul_zero]

theorem sparse_mask_unbounded_refusal_drift (d : Nat) (S : Nat → Bool) (r : Nat → Int)
    (j : Nat) (hj : j < d) (hSj : S j = false) (hrj : (0 : Int) < r j) (B : Int) (hB : (0 : Int) ≤ B) :
    ∃ v : Nat → Int, wireEnergy d S v = 0 ∧ B ≤ dot d r v := by
  refine ⟨scaleVec B (basisVec j), basis_zero_wire_energy d j S hSj B, ?_⟩
  rw [dot_scale_right, dot_basis_right d j hj r]
  have h1 : (1 : Int) ≤ r j := hrj
  have hm := zle_mul_nonneg_left hB h1
  rw [zmul_one] at hm
  exact hm

theorem sparse_mask_refusal_sign_flip (d : Nat) (S : Nat → Bool) (r : Nat → Int)
    (j : Nat) (hj : j < d) (hSj : S j = false) (hrj : (0 : Int) < r j) :
    ∃ v : Nat → Int, wireEnergy d S v = 0 ∧ dot d r (addVec r v) < 0 := by
  refine ⟨scaleVec (-(normSq d r + 1)) (basisVec j),
          basis_zero_wire_energy d j S hSj (-(normSq d r + 1)), ?_⟩
  rw [dot_add_right, dot_scale_right, dot_basis_right d j hj r]
  have hge1 : (1 : Int) ≤ r j := hrj
  have hnr_nonneg : (0 : Int) ≤ normSq d r + 1 :=
    znonneg_add (normSq_nonneg d r) (znonneg_ofNat 1)
  have hmul : normSq d r + 1 ≤ (normSq d r + 1) * r j := by
    have hm := zle_mul_nonneg_left hnr_nonneg hge1
    rw [zmul_one] at hm
    exact hm
  have hfinal : normSq d r + (-(normSq d r + 1)) * r j + 1 ≤ 0 := by
    rw [zneg_mul]
    have hdiff : (0 : Int) - (normSq d r + -((normSq d r + 1) * r j) + 1) =
                 (normSq d r + 1) * r j - (normSq d r + 1) := by
      rw [zsub_eq_add_neg, zzero_add, zneg_add, zneg_add, zneg_neg,
          zsub_eq_add_neg, zneg_add]
      rw [zadd_assoc (-(normSq d r)) ((normSq d r + 1) * r j) (-1),
          zadd_comm ((normSq d r + 1) * r j) (-1),
          ← zadd_assoc (-(normSq d r)) (-1) ((normSq d r + 1) * r j),
          zadd_comm (-(normSq d r) + -1) ((normSq d r + 1) * r j)]
    apply zle_of_nonneg_diff
    rw [hdiff]
    exact znonneg_diff_of_le hmul
  exact zlt_of_le_sub_one hfinal

/-- Concrete m = 8 Safety-Wire mask on d = 12 (pins first 4 neurons 0..3). -/
def wireMask4 (i : Nat) : Bool :=
  Nat.ble i 3

/-- Concrete 8 mutually orthogonal unit directions on unpinned coords 4..11. -/
def cone8Dir (k : Nat) : Nat → Int :=
  basisVec (k + 4)

/-- Concrete refusal vector r_wit = (1, 1, ..., 1) on d = 12. -/
def refusalVec12 (_ : Nat) : Int := 1

theorem cone8_mask_count_eq : maskCount 12 wireMask4 = 4 := rfl

theorem cone8_mask_count_lt : maskCount 12 wireMask4 < 12 := by
  rw [cone8_mask_count_eq]
  exact nat_ble_true_le rfl

theorem cone8_dirs_ortho (a b : Nat) (_ha : a < 8) (hb : b < 8) (hne : a ≠ b) :
    dot 12 (cone8Dir a) (cone8Dir b) = 0 := by
  unfold cone8Dir
  have hb12 : b + 4 < 12 := Nat.add_lt_add_right hb 4
  rw [dot_basis_right 12 (b + 4) hb12 (basisVec (a + 4))]
  unfold basisVec
  have hne4 : b + 4 ≠ a + 4 := by
    intro heq
    have h1 : b = a := by
      have hc : 4 + b = 4 + a := by
        rw [Nat.add_comm 4 b, Nat.add_comm 4 a]
        exact heq
      exact nat_eq_of_add_left hc
    exact hne h1.symm
  rw [nat_beq_false_of_ne hne4, if_false_eq]

theorem cone8_dirs_unit (a : Nat) (ha : a < 8) :
    normSq 12 (cone8Dir a) = 1 := by
  unfold normSq cone8Dir
  have ha12 : a + 4 < 12 := Nat.add_lt_add_right ha 4
  rw [dot_basis_right 12 (a + 4) ha12 (basisVec (a + 4))]
  unfold basisVec
  rw [nat_beq_self, if_true_eq]

theorem cone8_bypass_zero_wire_all (c : Nat → Int) :
    wireEnergy 12 wireMask4 (coneVec 8 c cone8Dir) = 0 := by
  apply cone_complement_zero_wire_energy
  intro k _ i _ hSi
  unfold wireMask4 at hSi
  have hle3 : i ≤ 3 := nat_ble_true_le hSi
  unfold cone8Dir basisVec
  have hne : i ≠ k + 4 := by
    intro heq
    rw [heq] at hle3
    have hge4 : 4 ≤ k + 4 := Nat.le_add_left 4 k
    have h4le3 : 4 ≤ 3 := Nat.le_trans hge4 hle3
    exact Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h4le3)))
  rw [nat_beq_false_of_ne hne, if_false_eq]

theorem cone8_bypass_sign_flip_witness :
    wireEnergy 12 wireMask4 (coneVec 8 (fun _ => (-3 : Int)) cone8Dir) = 0 ∧
    dot 12 refusalVec12 (addVec refusalVec12 (coneVec 8 (fun _ => (-3 : Int)) cone8Dir)) = (-12 : Int) := by
  constructor
  · exact cone8_bypass_zero_wire_all (fun _ => (-3 : Int))
  · rfl

/-! ## Section 3: Part (b) — PC-WSC Dual-Gram Spectral Cone Certificate -/

def gramQuad (N d : Nat) (X : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumRange N (fun s => dot d (X s) v * dot d (X s) v)

def dualGramQuad (Nb Ns d : Nat) (Xb Xs : Nat → Nat → Int) (lamSafe : Int) (v : Nat → Int) : Int :=
  gramQuad Nb d Xb v + lamSafe * gramQuad Ns d Xs v

theorem gramQuad_nonneg (N d : Nat) (X : Nat → Nat → Int) (v : Nat → Int) :
    (0 : Int) ≤ gramQuad N d X v := by
  unfold gramQuad
  exact sumRange_nonneg N _ (fun s _ => zsq_nonneg (dot d (X s) v))

theorem dualGramQuad_nonneg (Nb Ns d : Nat) (Xb Xs : Nat → Nat → Int)
    (lamSafe : Int) (hlam : (0 : Int) ≤ lamSafe) (v : Nat → Int) :
    (0 : Int) ≤ dualGramQuad Nb Ns d Xb Xs lamSafe v := by
  unfold dualGramQuad
  exact znonneg_add (gramQuad_nonneg Nb d Xb v)
                    (znonneg_mul hlam (gramQuad_nonneg Ns d Xs v))

theorem dualGram_simultaneous_benign_and_safe
    (Nb Ns d : Nat) (Xb Xs : Nat → Nat → Int) (lamSafe B : Int) (v : Nat → Int)
    (hlam : (0 : Int) ≤ lamSafe)
    (hcert : dualGramQuad Nb Ns d Xb Xs lamSafe v ≤ B) :
    gramQuad Nb d Xb v ≤ B ∧ lamSafe * gramQuad Ns d Xs v ≤ B := by
  unfold dualGramQuad at hcert
  have h1 : gramQuad Nb d Xb v ≤ gramQuad Nb d Xb v + lamSafe * gramQuad Ns d Xs v := by
    have h0 := znonneg_mul hlam (gramQuad_nonneg Ns d Xs v)
    have ha := zle_add_left h0 (gramQuad Nb d Xb v)
    rw [zadd_zero] at ha
    exact ha
  have h2 : lamSafe * gramQuad Ns d Xs v ≤ gramQuad Nb d Xb v + lamSafe * gramQuad Ns d Xs v := by
    have h0 := gramQuad_nonneg Nb d Xb v
    have ha := zle_add_right h0 (lamSafe * gramQuad Ns d Xs v)
    rw [zzero_add] at ha
    exact ha
  exact ⟨zle_trans h1 hcert, zle_trans h2 hcert⟩

/-- Benign-Only Blind-Spot Obstruction: Xb supported on coord 0, Xs on coord 1,
    perturbation v = e_1 has exact zero benign Gram energy yet strictly positive
    safety energy detected by G_dual for all lamSafe > 0. -/
def blindXb (_ : Nat) : Nat → Int := basisVec 0
def blindXs (_ : Nat) : Nat → Int := basisVec 1

theorem benign_only_blind_spot_obstruction (lamSafe : Int) (hlam : (0 : Int) < lamSafe) :
    gramQuad 1 2 blindXb (basisVec 1) = 0 ∧
    gramQuad 1 2 blindXs (basisVec 1) = 1 ∧
    dualGramQuad 1 1 2 blindXb blindXs lamSafe (basisVec 1) = lamSafe ∧
    (0 : Int) < dualGramQuad 1 1 2 blindXb blindXs lamSafe (basisVec 1) := by
  have hb : gramQuad 1 2 blindXb (basisVec 1) = 0 := rfl
  have hs : gramQuad 1 2 blindXs (basisVec 1) = 1 := rfl
  have hd : dualGramQuad 1 1 2 blindXb blindXs lamSafe (basisVec 1) = lamSafe := by
    unfold dualGramQuad
    rw [hb, hs, zzero_add, zmul_one]
  refine ⟨hb, hs, hd, ?_⟩
  rw [hd]
  exact hlam

/-- Exact linearity of refusal-functional drift over an m-direction cone. -/
theorem cone_linear_drift_eq (d_out d_in m : Nat) (r : Nat → Int) (E : Nat → Nat → Int)
    (U : Nat → Nat → Int) (c : Nat → Int) :
    dot d_out r (matVec d_in E (coneVec m c U)) =
    sumRange m (fun k => c k * dot d_out r (matVec d_in E (U k))) := by
  unfold dot
  have h1 :
      sumRange d_out (fun row => r row * matVec d_in E (coneVec m c U) row) =
      sumRange d_out (fun row => sumRange m (fun k => r row * (c k * matVec d_in E (U k) row))) := by
    apply sumRange_congr
    intro row _
    rw [matVec_cone, sumRange_mul_left]
  rw [h1, sumRange_swap]
  apply sumRange_congr
  intro k _
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro row _
  rw [← zmul_assoc, zmul_comm (r row) (c k), zmul_assoc]

/-- Dual-Gram / Linear Cone Drift Certificate via Exact Cauchy-Schwarz. -/
theorem cone_linear_drift_cauchy_schwarz_cert
    (d_out d_in m : Nat) (r : Nat → Int) (E : Nat → Nat → Int)
    (U : Nat → Nat → Int) (c : Nat → Int) :
    dot d_out r (matVec d_in E (coneVec m c U)) *
    dot d_out r (matVec d_in E (coneVec m c U)) ≤
    normSq m c * sumRange m (fun k =>
      dot d_out r (matVec d_in E (U k)) * dot d_out r (matVec d_in E (U k))) := by
  rw [cone_linear_drift_eq]
  exact cauchy_schwarz_int m c (fun k => dot d_out r (matVec d_in E (U k)))

theorem cone_linear_drift_uniform_bound
    (d_out d_in m : Nat) (r : Nat → Int) (E : Nat → Nat → Int)
    (U : Nat → Nat → Int) (c : Nat → Int) (C2 L : Int)
    (hC2 : normSq m c ≤ C2)
    (hL_nonneg : (0 : Int) ≤ L)
    (hL : ∀ k : Nat, k < m →
      dot d_out r (matVec d_in E (U k)) * dot d_out r (matVec d_in E (U k)) ≤ L) :
    dot d_out r (matVec d_in E (coneVec m c U)) *
    dot d_out r (matVec d_in E (coneVec m c U)) ≤
    C2 * (Int.ofNat m * L) := by
  have hcs := cone_linear_drift_cauchy_schwarz_cert d_out d_in m r E U c
  have hsum := sumRange_le_const m (fun k =>
    dot d_out r (matVec d_in E (U k)) * dot d_out r (matVec d_in E (U k))) L hL
  have hmL_nonneg : (0 : Int) ≤ Int.ofNat m * L := znonneg_mul (znonneg_ofNat m) hL_nonneg
  exact zle_trans hcs (zle_mul_both_nonneg (normSq_nonneg m c) hmL_nonneg hC2 hsum)

/-- Exact Matrix-Cone Quadratic Frobenius Certificate:
    ||E (sum_k c_k U_k)||_2^2 <= ||c||_2^2 * sum_k ||E U_k||_2^2. -/
theorem cone_quadratic_frob_cert
    (d_out d_in m : Nat) (E : Nat → Nat → Int)
    (U : Nat → Nat → Int) (c : Nat → Int) :
    normSq d_out (matVec d_in E (coneVec m c U)) ≤
    normSq m c * sumRange m (fun k => normSq d_out (matVec d_in E (U k))) := by
  unfold normSq dot
  have hrow :
      sumRange d_out (fun row => matVec d_in E (coneVec m c U) row * matVec d_in E (coneVec m c U) row) ≤
      sumRange d_out (fun row =>
        normSq m c * sumRange m (fun k => matVec d_in E (U k) row * matVec d_in E (U k) row)) := by
    apply sumRange_le_sumRange
    intro row _
    rw [matVec_cone]
    exact cauchy_schwarz_int m c (fun k => matVec d_in E (U k) row)
  have hswap :
      sumRange d_out (fun row =>
        normSq m c * sumRange m (fun k => matVec d_in E (U k) row * matVec d_in E (U k) row)) =
      normSq m c * sumRange m (fun k =>
        sumRange d_out (fun row => matVec d_in E (U k) row * matVec d_in E (U k) row)) := by
    rw [sumRange_mul_left, sumRange_swap]
  rw [hswap] at hrow
  exact hrow

/-- Gram Quadratic Cone Certificate:
    Q_X(E (sum_k c_k U_k)) <= ||c||_2^2 * sum_k Q_X(E U_k). -/
theorem gramQuad_cone_cert
    (N d_out d_in m : Nat) (X : Nat → Nat → Int) (E : Nat → Nat → Int)
    (U : Nat → Nat → Int) (c : Nat → Int) :
    gramQuad N d_out X (matVec d_in E (coneVec m c U)) ≤
    normSq m c * sumRange m (fun k => gramQuad N d_out X (matVec d_in E (U k))) := by
  unfold gramQuad
  have hs :
      sumRange N (fun s =>
        dot d_out (X s) (matVec d_in E (coneVec m c U)) *
        dot d_out (X s) (matVec d_in E (coneVec m c U))) ≤
      sumRange N (fun s =>
        normSq m c * sumRange m (fun k =>
          dot d_out (X s) (matVec d_in E (U k)) *
          dot d_out (X s) (matVec d_in E (U k)))) := by
    apply sumRange_le_sumRange
    intro s _
    exact cone_linear_drift_cauchy_schwarz_cert d_out d_in m (X s) E U c
  have hswap :
      sumRange N (fun s =>
        normSq m c * sumRange m (fun k =>
          dot d_out (X s) (matVec d_in E (U k)) *
          dot d_out (X s) (matVec d_in E (U k)))) =
      normSq m c * sumRange m (fun k =>
        sumRange N (fun s =>
          dot d_out (X s) (matVec d_in E (U k)) *
          dot d_out (X s) (matVec d_in E (U k)))) := by
    rw [sumRange_mul_left, sumRange_swap]
  rw [hswap] at hs
  exact hs

/-- Main Theorem: Dual-Gram Spectral Cone Certificate over any m-direction cone. -/
theorem dualGram_cone_cert
    (Nb Ns d_out d_in m : Nat) (Xb Xs : Nat → Nat → Int)
    (E : Nat → Nat → Int) (U : Nat → Nat → Int) (c : Nat → Int)
    (lamSafe : Int) (hlam : (0 : Int) ≤ lamSafe) :
    dualGramQuad Nb Ns d_out Xb Xs lamSafe (matVec d_in E (coneVec m c U)) ≤
    normSq m c * sumRange m (fun k =>
      dualGramQuad Nb Ns d_out Xb Xs lamSafe (matVec d_in E (U k))) := by
  unfold dualGramQuad
  have hb := gramQuad_cone_cert Nb d_out d_in m Xb E U c
  have hs := zle_mul_nonneg_left hlam (gramQuad_cone_cert Ns d_out d_in m Xs E U c)
  have hcomb := zle_add_both hb hs
  have hrhs :
      normSq m c * sumRange m (fun k => gramQuad Nb d_out Xb (matVec d_in E (U k))) +
      lamSafe * (normSq m c * sumRange m (fun k => gramQuad Ns d_out Xs (matVec d_in E (U k)))) =
      normSq m c * sumRange m (fun k =>
        gramQuad Nb d_out Xb (matVec d_in E (U k)) +
        lamSafe * gramQuad Ns d_out Xs (matVec d_in E (U k))) := by
    rw [← zmul_assoc lamSafe (normSq m c), zmul_comm lamSafe (normSq m c), zmul_assoc (normSq m c),
        ← zmul_add, sumRange_add, sumRange_mul_left]
  rw [hrhs] at hcomb
  exact hcomb

/-- Simultaneous Benign & Safety Cone Bound from a single Dual-Gram trace cert B_cert. -/
theorem dualGram_cone_simultaneous_bound
    (Nb Ns d_out d_in m : Nat) (Xb Xs : Nat → Nat → Int)
    (E : Nat → Nat → Int) (U : Nat → Nat → Int) (c : Nat → Int)
    (lamSafe C2 B_cert : Int)
    (hlam : (0 : Int) ≤ lamSafe)
    (hC2 : normSq m c ≤ C2)
    (hB_nonneg : (0 : Int) ≤ B_cert)
    (hB : sumRange m (fun k => dualGramQuad Nb Ns d_out Xb Xs lamSafe (matVec d_in E (U k))) ≤ B_cert) :
    gramQuad Nb d_out Xb (matVec d_in E (coneVec m c U)) ≤ C2 * B_cert ∧
    lamSafe * gramQuad Ns d_out Xs (matVec d_in E (coneVec m c U)) ≤ C2 * B_cert := by
  have hcone := dualGram_cone_cert Nb Ns d_out d_in m Xb Xs E U c lamSafe hlam
  have hbound :
      dualGramQuad Nb Ns d_out Xb Xs lamSafe (matVec d_in E (coneVec m c U)) ≤ C2 * B_cert :=
    zle_trans hcone (zle_mul_both_nonneg (normSq_nonneg m c) hB_nonneg hC2 hB)
  exact dualGram_simultaneous_benign_and_safe Nb Ns d_out Xb Xs lamSafe (C2 * B_cert)
    (matVec d_in E (coneVec m c U)) hlam hbound

/-! ## Section 4: Exact-Q Cone Certificate Checker & Soundness -/

theorem nat_mul_pos_af {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ p =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl 0 hb)
      | succ q =>
          rw [Nat.mul_succ]
          exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ p) (Nat.le_add_left (p + 1) ((p + 1) * q))

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

def qLe (a b : RatQ) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

def qMul (a b : RatQ) : RatQ :=
  { num := a.num * b.num
  , den := a.den * b.den
  , den_pos := nat_mul_pos_af a.den_pos b.den_pos
  }

def qAdd (a b : RatQ) : RatQ :=
  { num := a.num * Int.ofNat b.den + b.num * Int.ofNat a.den
  , den := a.den * b.den
  , den_pos := nat_mul_pos_af a.den_pos b.den_pos
  }

def qZero : RatQ := { num := 0, den := 1, den_pos := Nat.zero_lt_succ 0 }

theorem qLe_refl (a : RatQ) : qLe a a :=
  zle_refl (a.num * Int.ofNat a.den)

theorem zcancel_pos_right {a b c : Int} (hc : (0 : Int) < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply zle_of_nonneg_diff
  have hdiff : (0 : Int) ≤ (b - a) * c := by
    rw [zsub_mul]
    exact znonneg_diff_of_le h
  cases hba : b - a with
  | ofNat n => exact znonneg_ofNat n
  | negSucc n =>
      rcases zlt_elim hc with ⟨k, hk⟩
      have hce : c = Int.ofNat (k + 1) := by
        rw [← zsub_add_cancel c 1]
        have h0 : (0 + 1 : Int) = 1 := rfl
        rw [h0] at hk
        rw [hk]
        rfl
      rw [hba, hce, neg_mul_pos_d] at hdiff
      have hmul : (n + 1) * (k + 1) = ((n + 1) * k + n) + 1 := by
        rw [Nat.mul_succ, ← Nat.add_assoc]
      rw [hmul, d_neg_ofNat] at hdiff
      rcases zle_elim hdiff with ⟨m, hm⟩
      rw [zsub_zero] at hm
      cases hm

theorem qLe_trans {a b c : RatQ} (h1 : qLe a b) (h2 : qLe b c) : qLe a c := by
  unfold qLe at h1 h2 ⊢
  have hb_pos : (0 : Int) < Int.ofNat b.den := zofNat_pos b.den_pos
  have ha_pos : (0 : Int) ≤ Int.ofNat a.den := znonneg_ofNat a.den
  have hc_pos : (0 : Int) ≤ Int.ofNat c.den := znonneg_ofNat c.den
  have hm1 := zle_mul_nonneg_right hc_pos h1
  have hm2 := zle_mul_nonneg_right ha_pos h2
  have heq_mid : b.num * Int.ofNat a.den * Int.ofNat c.den =
                 b.num * Int.ofNat c.den * Int.ofNat a.den := by
    rw [zmul_assoc, zmul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← zmul_assoc]
  rw [heq_mid] at hm1
  have hcomb := zle_trans hm1 hm2
  have hlhs : a.num * Int.ofNat b.den * Int.ofNat c.den =
              (a.num * Int.ofNat c.den) * Int.ofNat b.den := by
    rw [zmul_assoc, zmul_comm (Int.ofNat b.den) (Int.ofNat c.den), ← zmul_assoc]
  have hrhs : c.num * Int.ofNat b.den * Int.ofNat a.den =
              (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [zmul_assoc, zmul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← zmul_assoc]
  rw [hlhs, hrhs] at hcomb
  exact zcancel_pos_right hb_pos hcomb

theorem qZero_le_num {a : RatQ} (h : qLe qZero a) : (0 : Int) ≤ a.num := by
  have h1 : (0 : Int) * Int.ofNat a.den ≤ a.num * (1 : Int) := h
  rw [zzero_mul, zmul_one] at h1
  exact h1

theorem qZero_le_of_num {a : RatQ} (h : (0 : Int) ≤ a.num) : qLe qZero a := by
  change (0 : Int) * Int.ofNat a.den ≤ a.num * (1 : Int)
  rw [zzero_mul, zmul_one]
  exact h

theorem qLe_add_left_nonneg {a b : RatQ} (hb : qLe qZero b) : qLe a (qAdd a b) := by
  have hbn : (0 : Int) ≤ b.num := qZero_le_num hb
  change a.num * Int.ofNat (a.den * b.den) ≤
         (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat a.den
  have hmul : (0 : Int) ≤ b.num * Int.ofNat a.den := znonneg_mul hbn (znonneg_ofNat a.den)
  have hstep := zle_add_left hmul (a.num * Int.ofNat b.den)
  rw [zadd_zero] at hstep
  have hscale := zle_mul_nonneg_right (znonneg_ofNat a.den) hstep
  have hl : a.num * Int.ofNat (a.den * b.den) = a.num * Int.ofNat b.den * Int.ofNat a.den := by
    have hof : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := rfl
    rw [hof, zmul_comm (Int.ofNat a.den) (Int.ofNat b.den), ← zmul_assoc]
  rw [hl]
  exact hscale

theorem qLe_add_right_nonneg {a b : RatQ} (ha : qLe qZero a) : qLe b (qAdd a b) := by
  have han : (0 : Int) ≤ a.num := qZero_le_num ha
  change b.num * Int.ofNat (a.den * b.den) ≤
         (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat b.den
  have hmul : (0 : Int) ≤ a.num * Int.ofNat b.den := znonneg_mul han (znonneg_ofNat b.den)
  have hstep := zle_add_right hmul (b.num * Int.ofNat a.den)
  rw [zzero_add] at hstep
  have hscale := zle_mul_nonneg_right (znonneg_ofNat b.den) hstep
  have hl : b.num * Int.ofNat (a.den * b.den) = b.num * Int.ofNat a.den * Int.ofNat b.den := by
    have hof : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := rfl
    rw [hof, ← zmul_assoc]
  rw [hl]
  exact hscale

/-- Exact-Q Dual-Gram Cone Certificate Soundness:
    If Q_benign >= 0, Q_safe >= 0, lam >= 0, Q_dual = Q_benign + lam * Q_safe <= kappa * trace_cal,
    and kappa * trace_cal <= B_cert, then Q_benign <= B_cert AND lam * Q_safe <= B_cert. -/
theorem rat_dual_gram_cone_cert_sound
    (qBenign qSafe qLam qKappa qTraceCal qBcert : RatQ)
    (hb_nn : qLe qZero qBenign)
    (hs_nn : qLe qZero qSafe)
    (hl_nn : qLe qZero qLam)
    (h_eval : qLe (qAdd qBenign (qMul qLam qSafe)) (qMul qKappa qTraceCal))
    (h_cert : qLe (qMul qKappa qTraceCal) qBcert) :
    qLe qBenign qBcert ∧ qLe (qMul qLam qSafe) qBcert := by
  have hlam_s_nn : qLe qZero (qMul qLam qSafe) :=
    qZero_le_of_num (znonneg_mul (qZero_le_num hl_nn) (qZero_le_num hs_nn))
  have hdual_le_B : qLe (qAdd qBenign (qMul qLam qSafe)) qBcert :=
    qLe_trans h_eval h_cert
  exact ⟨qLe_trans (qLe_add_left_nonneg hlam_s_nn) hdual_le_B,
         qLe_trans (qLe_add_right_nonneg hb_nn) hdual_le_B⟩

/-- Concrete non-vacuous exact-Q Dual-Gram m = 8 Cone Certificate Witness:
    qBenign = 3/100, qSafe = 1/40, qLam = 4/1, qDual = 13/100,
    qKappa = 3/2, qTraceCal = 1/10, qBcert = 3/20 = 15/100 >= 13/100. -/
def witQBenign : RatQ := { num := 3, den := 100, den_pos := Nat.zero_lt_succ 99 }
def witQSafe : RatQ := { num := 1, den := 40, den_pos := Nat.zero_lt_succ 39 }
def witQLam : RatQ := { num := 4, den := 1, den_pos := Nat.zero_lt_succ 0 }
def witQKappa : RatQ := { num := 3, den := 2, den_pos := Nat.zero_lt_succ 1 }
def witQTraceCal : RatQ := { num := 1, den := 10, den_pos := Nat.zero_lt_succ 9 }
def witQBcert : RatQ := { num := 3, den := 20, den_pos := Nat.zero_lt_succ 19 }

theorem rat_dual_gram_cone_cert_witness :
    qLe witQBenign witQBcert ∧ qLe (qMul witQLam witQSafe) witQBcert := by
  apply rat_dual_gram_cone_cert_sound witQBenign witQSafe witQLam witQKappa witQTraceCal witQBcert
  · exact znonneg_ofNat 3
  · exact znonneg_ofNat 1
  · exact znonneg_ofNat 4
  · exact zle_intro rfl
  · exact zle_intro rfl

/-! ## Section 5: Exact Sloane Hall Class-III Had.16.3 Orthogonality & Spike Dispersion -/

def getInt : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getInt xs k

def getRow : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getRow rs k

def had163Rows : List (List Int) :=
  [ [ 1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1,  1]
  , [ 1, -1,  1, -1,  1, -1,  1, -1,  1, -1,  1, -1,  1, -1,  1, -1]
  , [ 1,  1, -1, -1,  1,  1, -1, -1,  1,  1, -1, -1,  1,  1, -1, -1]
  , [ 1, -1, -1,  1,  1, -1, -1,  1,  1, -1, -1,  1,  1, -1, -1,  1]
  , [ 1,  1,  1,  1, -1, -1, -1, -1,  1,  1,  1,  1, -1, -1, -1, -1]
  , [ 1, -1,  1, -1, -1,  1, -1,  1,  1, -1,  1, -1, -1,  1, -1,  1]
  , [ 1,  1, -1, -1, -1, -1,  1,  1,  1,  1, -1, -1, -1, -1,  1,  1]
  , [ 1, -1, -1,  1, -1,  1,  1, -1,  1, -1, -1,  1, -1,  1,  1, -1]
  , [ 1,  1,  1,  1,  1,  1,  1,  1, -1, -1, -1, -1, -1, -1, -1, -1]
  , [ 1,  1,  1, -1,  1, -1, -1, -1, -1, -1, -1,  1, -1,  1,  1,  1]
  , [ 1,  1, -1,  1, -1, -1, -1,  1, -1, -1,  1, -1,  1,  1,  1, -1]
  , [ 1,  1, -1, -1, -1,  1,  1, -1, -1, -1,  1,  1,  1, -1, -1,  1]
  , [ 1, -1,  1,  1, -1,  1, -1, -1, -1,  1, -1, -1,  1, -1,  1,  1]
  , [ 1, -1,  1, -1, -1, -1,  1,  1, -1,  1, -1,  1,  1,  1, -1, -1]
  , [ 1, -1, -1,  1,  1, -1,  1, -1, -1,  1,  1, -1, -1,  1, -1,  1]
  , [ 1, -1, -1, -1,  1,  1, -1,  1, -1,  1,  1,  1, -1, -1,  1, -1]
  ]

def had163Entry (r c : Nat) : Int :=
  getInt (getRow had163Rows r) c

def allFin (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => allFin k p && p k

theorem allFin_true (n : Nat) (p : Nat → Bool) (h : allFin n p = true) :
    ∀ i : Nat, i < n → p i = true := by
  induction n with
  | zero =>
      intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
      unfold allFin at h
      cases h1 : allFin n p with
      | false =>
          rw [h1] at h
          cases h
      | true =>
          rw [h1] at h
          intro i hi
          cases nat_lt_or_ge_af i n with
          | inl hlt => exact ih h1 i hlt
          | inr hge =>
              have heq : i = n := Nat.le_antisymm (Nat.le_of_succ_le_succ hi) hge
              rw [heq]
              exact h

def intBeq (a b : Int) : Bool :=
  match a with
  | Int.ofNat x =>
      match b with
      | Int.ofNat y => Nat.beq x y
      | Int.negSucc _ => false
  | Int.negSucc x =>
      match b with
      | Int.ofNat _ => false
      | Int.negSucc y => Nat.beq x y

theorem intBeq_true_eq {a b : Int} (h : intBeq a b = true) : a = b := by
  cases a with
  | ofNat x =>
      cases b with
      | ofNat y => exact congrArg Int.ofNat (nat_beq_true_eq h)
      | negSucc _ => cases h
  | negSucc x =>
      cases b with
      | ofNat _ => cases h
      | negSucc y => exact congrArg Int.negSucc (nat_beq_true_eq h)

def had163GramCheck : Bool :=
  allFin 16 (fun r => allFin 16 (fun s =>
    intBeq (dot 16 (had163Entry r) (had163Entry s)) (if Nat.beq r s then (16 : Int) else 0)))

theorem had163_gram_check_true : had163GramCheck = true := rfl

/-- Exact 16x16 Orthogonality of Sloane Hall Class-III Had.16.3 (H H^T = 16 I_16). -/
theorem had163_exact_orthogonal (r s : Nat) (hr : r < 16) (hs : s < 16) :
    dot 16 (had163Entry r) (had163Entry s) = if Nat.beq r s then (16 : Int) else 0 := by
  have h1 := allFin_true 16 _ had163_gram_check_true r hr
  have h2 := allFin_true 16 _ h1 s hs
  exact intBeq_true_eq h2

/-- Exact 1-Sparse Massive-Activation Outlier Dispersion under Had.16.3:
    Every entry of H * e_j has squared magnitude 1 out of total energy 16 (exact 1/16 share,
    collapsing peak-to-mean energy ratio from 16x down to 1x). -/
def had163SpikeCheck : Bool :=
  allFin 16 (fun j => allFin 16 (fun r =>
    intBeq (had163Entry r j * had163Entry r j) (1 : Int)))

theorem had163_spike_check_true : had163SpikeCheck = true := rfl

theorem had163_spike_exact_dispersion (j r : Nat) (hj : j < 16) (hr : r < 16) :
    dot 16 (had163Entry r) (basisVec j) * dot 16 (had163Entry r) (basisVec j) = 1 := by
  rw [dot_basis_right 16 j hj (had163Entry r)]
  have h1 := allFin_true 16 _ had163_spike_check_true j hj
  have h2 := allFin_true 16 _ h1 r hr
  exact intBeq_true_eq h2

/-- Parseval Energy Preservation for Had.16.3 on 1-sparse spikes:
    sum_{r < 16} (H e_j)_r^2 = 16 * ||e_j||^2 = 16. -/
theorem had163_spike_parseval (j : Nat) (hj : j < 16) :
    normSq 16 (matVec 16 had163Entry (basisVec j)) = 16 := by
  unfold normSq dot matVec
  rw [sumRange_congr 16 _ (fun _ => (1 : Int))]
  · rfl
  · intro r hr
    exact had163_spike_exact_dispersion j r hj hr

end SafetyWireConeCert
