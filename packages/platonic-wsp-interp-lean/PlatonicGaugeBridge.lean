/-
SPDX-License-Identifier: Apache-2.0
Platonic Gauge Bridge: Pure-Init Lean 4.36.0 Formalization of:
  1. Exact Algebraic Platonic Key Existence, Invertibility, Uniqueness & Groupoid
     Cocycle over Exact Integers and Scaled Rationals (GL_r(Q));
  2. Orthogonal Core-vs-Nuisance Gauge Decomposition, Nuisance Task Invariance,
     and Constructive Alignment-Failure Converse Obstructions (Zero Dot, Sign-Flip,
     Unbounded Nuisance Drift, and Massive-Activation Constant-Sink Floor);
  3. Exact Procrustes / Scaled-Orthogonal Invariance (Inner Product, Norm, Cosine^2,
     Key Conjugation, Linear R^2 Invariance), Exact Sloane Hall Class-III Had163
     Orthogonality & 1-Sparse/3-Sparse Outlier Dispersion, and PC-WSC G_dual
     Quadratic Form Dominance.

Zero Mathlib, packages = [], zero sorry/admit/axiom/unsafe/opaque/simp/dsimp,
zero set_option, literal [] axioms on every public theorem, leanchecker --fresh RC=0.
-/

namespace PlatonicGaugeBridge

/-! ## Section 1: Axiom-Free Constructive Nat & Int Ring + Constructive Order -/

def D (p n : Nat) : Int := Int.subNatNat p n

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_add_mid_swap (k b l : Nat) : k + (b + l) = b + (k + l) := by
  rw [← Nat.add_assoc k b l, Nat.add_comm k b, Nat.add_assoc b k l]

theorem nat_add_four_swap (a k b l : Nat) : (a + k) + (b + l) = (a + b) + (k + l) := by
  rw [Nat.add_assoc a k (b + l), nat_add_mid_swap k b l, ← Nat.add_assoc a b (k + l)]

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

theorem nat_eq_of_add_left_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
      rw [Nat.zero_add, Nat.zero_add] at h
      exact h
  | succ k ih =>
      rw [Nat.succ_add, Nat.succ_add] at h
      exact ih (Nat.succ.inj h)

theorem nat_eq_of_add_right_af {k a b : Nat} (h : a + k = b + k) : a = b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_eq_of_add_left_af h

theorem nat_mul_cancel_pos_af {k a b : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b =>
          rw [Nat.mul_zero, Nat.mul_succ] at h
          cases k with
          | zero => exact False.elim (Nat.lt_irrefl 0 hk)
          | succ k' =>
              rw [Nat.add_succ] at h
              cases h
  | succ a ih =>
      cases b with
      | zero =>
          rw [Nat.mul_zero, Nat.mul_succ] at h
          cases k with
          | zero => exact False.elim (Nat.lt_irrefl 0 hk)
          | succ k' =>
              rw [Nat.add_succ] at h
              cases h
      | succ b =>
          rw [Nat.mul_succ, Nat.mul_succ] at h
          exact congrArg Nat.succ (ih (nat_eq_of_add_right_af h))

theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ _ => cases h
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact congrArg Nat.succ (ih h)

theorem nat_beq_self_af (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem nat_beq_false_of_ne_af {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true_eq_af hb))

theorem nat_beq_comm_af (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases hb : Nat.beq a b with
  | true =>
      have heq := nat_beq_true_eq_af hb
      rw [heq, nat_beq_self_af]
  | false =>
      cases hc : Nat.beq b a with
      | false => rfl
      | true =>
          have heq := nat_beq_true_eq_af hc
          rw [heq, nat_beq_self_af] at hb
          cases hb

theorem nat_blt_true_lt_af {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.zero_lt_succ b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_lt_succ (ih h)

theorem if_true_eq {α : Type} (t f : α) : (if true = true then t else f) = t := rfl

theorem if_false_eq {α : Type} (t f : α) : (if false = true then t else f) = f := rfl

theorem nat_blt_of_lt_af {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact False.elim (Nat.lt_irrefl 0 h)
      | succ _ => rfl
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_lt_zero (a + 1) h)
      | succ b => exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_blt_false_of_ge_af {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true =>
      have hlt := nat_blt_true_lt_af hb
      exact False.elim (Nat.lt_irrefl a (Nat.lt_of_lt_of_le hlt h))

theorem d_pos (p : Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem d_succ_succ (p n : Nat) : D (p + 1) (n + 1) = D p n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub]
  cases h : n - p with
  | zero => rw [Nat.succ_sub_succ_eq_sub]
  | succ _ => rfl

theorem d_add_add (p n k : Nat) : D (p + k) (n + k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ p k, Nat.add_succ n k, d_succ_succ, ih]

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

theorem d_cross_of_eq {a b c d : Nat} (h : D a b = D c d) : a + d = c + b := by
  cases d_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k1, hk1, hd1⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨k2, hk2, hd2⟩
          rw [hd1, hd2] at h
          have hk : k1 = k2 := Int.ofNat.inj h
          rw [hk1, hk2, hk, Nat.add_assoc b k2 d, Nat.add_comm k2 d,
              ← Nat.add_assoc b d k2, Nat.add_comm b d,
              Nat.add_assoc d b k2, Nat.add_comm b k2, ← Nat.add_assoc d k2 b]
      | inr h2 =>
          rcases h2 with ⟨k2, _, hd2⟩
          rw [hd1, hd2] at h
          cases h
  | inr h1 =>
      rcases h1 with ⟨k1, hk1, hd1⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨k2, _, hd2⟩
          rw [hd1, hd2] at h
          cases h
      | inr h2 =>
          rcases h2 with ⟨k2, hk2, hd2⟩
          rw [hd1, hd2] at h
          have hk : k1 = k2 := Int.negSucc.inj h
          rw [hk1, hk2, hk, Nat.add_comm a (c + (k2 + 1)), Nat.add_assoc c (k2 + 1) a,
              Nat.add_comm (k2 + 1) a]

theorem int_as_d (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat k => exact ⟨k, 0, (d_pos k).symm⟩
  | negSucc k => exact ⟨0, k + 1, rfl⟩

theorem neg_add_neg_d (a b : Nat) :
    Int.negSucc a + Int.negSucc b = D 0 ((a + 1) + (b + 1)) := by
  have h1 : (a + 1) + (b + 1) = (a + b + 1) + 1 := by
    rw [Nat.add_assoc a 1 (b + 1), Nat.add_comm 1 (b + 1), ← Nat.add_assoc a (b + 1) 1,
        ← Nat.add_assoc a b 1]
  rw [h1, d_neg_ofNat]
  rfl

theorem d_add (a b c d : Nat) : D a b + D c d = D (a + c) (b + d) := by
  cases d_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k1, hk1, hd1⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨k2, hk2, hd2⟩
          rw [hd1, hd2]
          have hsum : Int.ofNat k1 + Int.ofNat k2 = D (k1 + k2) 0 := by rw [d_pos]; rfl
          rw [hsum]
          apply d_eq_of_cross
          rw [hk1, hk2, Nat.add_zero]
          rw [nat_add_four_swap b k1 d k2, Nat.add_comm (b + d) (k1 + k2)]
      | inr h2 =>
          rcases h2 with ⟨k2, hk2, hd2⟩
          rw [hd1, hd2]
          have hsum : Int.ofNat k1 + Int.negSucc k2 = D k1 (k2 + 1) := rfl
          rw [hsum]
          apply d_eq_of_cross
          rw [hk1, hk2]
          have hl : k1 + (b + (c + (k2 + 1))) = (b + c) + (k1 + (k2 + 1)) := by
            rw [Nat.add_comm k1 (b + (c + (k2 + 1))), Nat.add_assoc b (c + (k2 + 1)) k1,
                Nat.add_assoc c (k2 + 1) k1, Nat.add_comm (k2 + 1) k1,
                ← Nat.add_assoc b c (k1 + (k2 + 1))]
          have hr : (b + k1 + c) + (k2 + 1) = (b + c) + (k1 + (k2 + 1)) := by
            rw [Nat.add_assoc b k1 c, Nat.add_comm k1 c, ← Nat.add_assoc b c k1,
                Nat.add_assoc (b + c) k1 (k2 + 1)]
          rw [hl, hr]
  | inr h1 =>
      rcases h1 with ⟨k1, hk1, hd1⟩
      cases d_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨k2, hk2, hd2⟩
          rw [hd1, hd2]
          have hsum : Int.negSucc k1 + Int.ofNat k2 = D k2 (k1 + 1) := rfl
          rw [hsum]
          apply d_eq_of_cross
          rw [hk1, hk2]
          have hl : k2 + (a + (k1 + 1) + d) = (a + d) + (k1 + 1 + k2) := by
            rw [Nat.add_assoc a (k1 + 1) d, Nat.add_comm (k1 + 1) d, ← Nat.add_assoc a d (k1 + 1),
                Nat.add_comm k2 ((a + d) + (k1 + 1)), Nat.add_assoc (a + d) (k1 + 1) k2]
          have hr : (a + (d + k2)) + (k1 + 1) = (a + d) + (k1 + 1 + k2) := by
            rw [← Nat.add_assoc a d k2, Nat.add_assoc (a + d) k2 (k1 + 1), Nat.add_comm k2 (k1 + 1)]
          rw [hl, hr]
      | inr h2 =>
          rcases h2 with ⟨k2, hk2, hd2⟩
          rw [hd1, hd2, neg_add_neg_d]
          apply d_eq_of_cross
          rw [hk1, hk2, Nat.zero_add, nat_add_four_swap a (k1 + 1) c (k2 + 1)]

theorem d_neg (a b : Nat) : -(D a b) = D b a := by
  cases d_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      rw [hdk]
      cases k with
      | zero =>
          rw [Nat.add_zero] at hk
          rw [hk, d_self_zero]
          rfl
      | succ k' =>
          have hneg : -(Int.ofNat (k' + 1)) = Int.negSucc k' := rfl
          rw [hneg, hk, d_neg_shift b k']
  | inr h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      rw [hdk]
      have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
      rw [hneg, hk, d_pos_shift (k + 1) a]

theorem d_mul_pos (k c d : Nat) : Int.ofNat k * D c d = D (k * c) (k * d) := by
  cases d_decomp c d with
  | inl h2 =>
      rcases h2 with ⟨m, hm, hdm⟩
      rw [hdm]
      have hmul : Int.ofNat k * Int.ofNat m = Int.ofNat (k * m) := rfl
      rw [hmul, hm, Nat.mul_add, d_pos_shift (k * m) (k * d)]
  | inr h2 =>
      rcases h2 with ⟨m, hm, hdm⟩
      rw [hdm]
      cases k with
      | zero =>
          rw [Nat.zero_mul, Nat.zero_mul, d_self_zero]
          have hz : Int.ofNat 0 * Int.negSucc m = Int.negOfNat (0 * (m + 1)) := rfl
          rw [hz, Nat.zero_mul]
          rfl
      | succ k' =>
          have hmul : Int.ofNat (k' + 1) * Int.negSucc m = D 0 ((k' + 1) * (m + 1)) := by
            have hz : (k' + 1) * (m + 1) = ((k' + 1) * m + k') + 1 := by
              rw [Nat.mul_succ, Nat.add_assoc]
            rw [hz, d_neg_ofNat]
            rfl
          rw [hmul]
          apply d_eq_of_cross
          rw [hm, Nat.mul_add, Nat.zero_add, Nat.add_comm ((k' + 1) * c) ((k' + 1) * (m + 1))]

theorem d_mul_neg (k c d : Nat) : Int.negSucc k * D c d = D ((k + 1) * d) ((k + 1) * c) := by
  cases d_decomp c d with
  | inl h2 =>
      rcases h2 with ⟨m, hm, hdm⟩
      rw [hdm]
      cases m with
      | zero =>
          rw [Nat.add_zero] at hm
          rw [hm, d_self_zero]
          rfl
      | succ m' =>
          have hmul : Int.negSucc k * Int.ofNat (m' + 1) = D 0 ((k + 1) * (m' + 1)) := by
            have hz : (k + 1) * (m' + 1) = ((k + 1) * m' + k) + 1 := by
              rw [Nat.mul_succ, Nat.add_assoc]
            rw [hz, d_neg_ofNat]
            rfl
          rw [hmul]
          apply d_eq_of_cross
          rw [hm, Nat.mul_add, Nat.zero_add, Nat.add_comm ((k + 1) * d) ((k + 1) * (m' + 1))]
  | inr h2 =>
      rcases h2 with ⟨m, hm, hdm⟩
      rw [hdm]
      have hmul : Int.negSucc k * Int.negSucc m = Int.ofNat ((k + 1) * (m + 1)) := rfl
      rw [hmul, hm, Nat.mul_add (k + 1) c (m + 1), d_pos_shift ((k + 1) * (m + 1)) ((k + 1) * c)]

theorem d_mul (a b c d : Nat) : D a b * D c d = D (a * c + b * d) (a * d + b * c) := by
  cases d_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      rw [hdk, d_mul_pos k c d]
      apply d_eq_of_cross
      rw [hk, nat_add_mul_af b k d, nat_add_mul_af b k c]
      have hl : k * c + (b * d + k * d + b * c) = (b * c + b * d) + (k * c + k * d) := by
        rw [Nat.add_assoc (b * d) (k * d) (b * c), Nat.add_comm (k * d) (b * c),
            ← Nat.add_assoc (b * d) (b * c) (k * d), Nat.add_comm (b * d) (b * c),
            Nat.add_comm (k * c) ((b * c + b * d) + k * d),
            Nat.add_assoc (b * c + b * d) (k * d) (k * c), Nat.add_comm (k * d) (k * c)]
      have hr : (b * c + k * c + b * d) + k * d = (b * c + b * d) + (k * c + k * d) := by
        rw [Nat.add_assoc (b * c) (k * c) (b * d), Nat.add_comm (k * c) (b * d),
            ← Nat.add_assoc (b * c) (b * d) (k * c), Nat.add_assoc (b * c + b * d) (k * c) (k * d)]
      rw [hl, hr]
  | inr h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      rw [hdk, d_mul_neg k c d]
      apply d_eq_of_cross
      rw [hk, nat_add_mul_af a (k + 1) d, nat_add_mul_af a (k + 1) c]
      have hl : (k + 1) * d + (a * d + (a * c + (k + 1) * c)) =
          (a * c + a * d) + ((k + 1) * c + (k + 1) * d) := by
        rw [Nat.add_comm (a * c) ((k + 1) * c), ← Nat.add_assoc (a * d) ((k + 1) * c) (a * c),
            Nat.add_comm ((k + 1) * d) ((a * d + (k + 1) * c) + a * c),
            Nat.add_assoc (a * d) ((k + 1) * c) (a * c), Nat.add_comm ((k + 1) * c) (a * c),
            ← Nat.add_assoc (a * d) (a * c) ((k + 1) * c), Nat.add_comm (a * d) (a * c),
            Nat.add_assoc (a * c + a * d) ((k + 1) * c) ((k + 1) * d)]
      have hr : (a * c + (a * d + (k + 1) * d)) + (k + 1) * c =
          (a * c + a * d) + ((k + 1) * c + (k + 1) * d) := by
        rw [← Nat.add_assoc (a * c) (a * d) ((k + 1) * d),
            Nat.add_assoc (a * c + a * d) ((k + 1) * d) ((k + 1) * c),
            Nat.add_comm ((k + 1) * d) ((k + 1) * c)]
      rw [hl, hr]

theorem int_add_comm_af (x y : Int) : x + y = y + x := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rw [d_add, d_add, Nat.add_comm a c, Nat.add_comm b d]

theorem int_add_assoc_af (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rcases int_as_d z with ⟨e, f, rfl⟩
  rw [d_add, d_add, d_add, d_add, Nat.add_assoc, Nat.add_assoc]

theorem int_add_zero_af (x : Int) : x + 0 = x := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = D 0 0 := rfl
  rw [h0, d_add, Nat.add_zero, Nat.add_zero]

theorem int_zero_add_af (x : Int) : 0 + x = x := by
  rw [int_add_comm_af, int_add_zero_af]

theorem int_add_right_neg_af (x : Int) : x + -x = 0 := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rw [d_neg, d_add, Nat.add_comm b a, d_self_zero]

theorem int_add_left_neg_af (x : Int) : -x + x = 0 := by
  rw [int_add_comm_af, int_add_right_neg_af]

theorem int_neg_neg_af (x : Int) : -(-x) = x := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rw [d_neg, d_neg]

theorem int_neg_add_af (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rw [d_add, d_neg, d_neg, d_neg, d_add]

theorem int_sub_eq_add_neg_af (x y : Int) : x - y = x + -y := rfl

theorem int_sub_self_af (x : Int) : x - x = 0 := int_add_right_neg_af x

theorem int_sub_zero_af (x : Int) : x - 0 = x := by
  rw [int_sub_eq_add_neg_af]
  exact int_add_zero_af x

theorem int_zero_sub_af (x : Int) : 0 - x = -x := by
  rw [int_sub_eq_add_neg_af, int_zero_add_af]

theorem int_add_sub_cancel_af (x y : Int) : (x + y) - y = x := by
  rw [int_sub_eq_add_neg_af, int_add_assoc_af, int_add_right_neg_af, int_add_zero_af]

theorem int_sub_add_cancel_af (x y : Int) : (x - y) + y = x := by
  rw [int_sub_eq_add_neg_af, int_add_assoc_af, int_add_left_neg_af, int_add_zero_af]

theorem int_mul_comm_af (x y : Int) : x * y = y * x := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rw [d_mul, d_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c,
      Nat.add_comm (d * a) (c * b)]

theorem int_mul_zero_af (x : Int) : x * 0 = 0 := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = D 0 0 := rfl
  rw [h0, d_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem int_zero_mul_af (x : Int) : 0 * x = 0 := by
  rw [int_mul_comm_af, int_mul_zero_af]

theorem int_mul_one_af (x : Int) : x * 1 = x := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = D 1 0 := rfl
  rw [h1, d_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add]

theorem int_one_mul_af (x : Int) : 1 * x = x := by
  rw [int_mul_comm_af, int_mul_one_af]

theorem int_neg_mul_af (x y : Int) : (-x) * y = -(x * y) := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rw [d_neg, d_mul, d_mul, d_neg, Nat.add_comm (b * c) (a * d), Nat.add_comm (b * d) (a * c)]

theorem int_mul_neg_af (x y : Int) : x * (-y) = -(x * y) := by
  rw [int_mul_comm_af, int_neg_mul_af, int_mul_comm_af]

theorem int_mul_add_af (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rcases int_as_d z with ⟨e, f, rfl⟩
  rw [d_add, d_mul, d_mul, d_mul, d_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      nat_add_four_swap (a * c) (a * e) (b * d) (b * f),
      nat_add_four_swap (a * d) (a * f) (b * c) (b * e)]

theorem int_add_mul_af (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm_af, int_mul_add_af, int_mul_comm_af z x, int_mul_comm_af z y]

theorem int_mul_sub_af (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg_af, int_mul_add_af, int_mul_neg_af, ← int_sub_eq_add_neg_af]

theorem int_sub_mul_af (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg_af, int_add_mul_af, int_neg_mul_af, ← int_sub_eq_add_neg_af]

theorem int_mul_assoc_af (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_as_d x with ⟨a, b, rfl⟩
  rcases int_as_d y with ⟨c, d, rfl⟩
  rcases int_as_d z with ⟨e, f, rfl⟩
  rw [d_mul, d_mul, d_mul, d_mul]
  rw [nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc_af a c e, nat_mul_assoc_af b d e, nat_mul_assoc_af a d f, nat_mul_assoc_af b c f,
      nat_mul_assoc_af a c f, nat_mul_assoc_af b d f, nat_mul_assoc_af a d e, nat_mul_assoc_af b c e]
  have h1 : (a * (c * e) + b * (d * e)) + (a * (d * f) + b * (c * f)) =
      (a * (c * e) + a * (d * f)) + (b * (c * f) + b * (d * e)) := by
    rw [nat_add_four_swap (a * (c * e)) (b * (d * e)) (a * (d * f)) (b * (c * f)),
        Nat.add_comm (b * (d * e)) (b * (c * f))]
  have h2 : (a * (c * f) + b * (d * f)) + (a * (d * e) + b * (c * e)) =
      (a * (c * f) + a * (d * e)) + (b * (c * e) + b * (d * f)) := by
    rw [nat_add_four_swap (a * (c * f)) (b * (d * f)) (a * (d * e)) (b * (c * e)),
        Nat.add_comm (b * (d * f)) (b * (c * e))]
  rw [h1, h2]

theorem int_add_left_cancel_af {k a b : Int} (h : k + a = k + b) : a = b := by
  have h1 : -k + (k + a) = -k + (k + b) := congrArg (fun t => -k + t) h
  rw [← int_add_assoc_af, ← int_add_assoc_af, int_add_left_neg_af,
      int_zero_add_af, int_zero_add_af] at h1
  exact h1

theorem int_add_right_cancel_af {k a b : Int} (h : a + k = b + k) : a = b := by
  rw [int_add_comm_af a k, int_add_comm_af b k] at h
  exact int_add_left_cancel_af h

def IntLe (a b : Int) : Prop := ∃ k : Nat, b = a + Int.ofNat k
def IntLt (a b : Int) : Prop := ∃ k : Nat, b = a + Int.ofNat (k + 1)

theorem intLe_refl (a : Int) : IntLe a a :=
  ⟨0, (int_add_zero_af a).symm⟩

theorem intLe_trans {a b c : Int} (h1 : IntLe a b) (h2 : IntLe b c) : IntLe a c := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 + k2, ?_⟩
  rw [int_add_assoc_af]
  rfl

theorem intLt_imp_intLe {a b : Int} (h : IntLt a b) : IntLe a b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k + 1, rfl⟩

theorem intLt_trans {a b c : Int} (h1 : IntLt a b) (h2 : IntLt b c) : IntLt a c := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 + k2 + 1, ?_⟩
  rw [int_add_assoc_af]
  have hn : Int.ofNat (k1 + 1) + Int.ofNat (k2 + 1) = Int.ofNat ((k1 + k2 + 1) + 1) := by
    have hnat : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
      rw [Nat.add_assoc k1 1 (k2 + 1), Nat.add_comm 1 (k2 + 1), ← Nat.add_assoc k1 (k2 + 1) 1,
          ← Nat.add_assoc k1 k2 1]
    have ha : Int.ofNat (k1 + 1) + Int.ofNat (k2 + 1) = Int.ofNat ((k1 + 1) + (k2 + 1)) := rfl
    rw [ha, hnat]
  rw [hn]

theorem intLt_of_lt_of_le {a b c : Int} (h1 : IntLt a b) (h2 : IntLe b c) : IntLt a c := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 + k2, ?_⟩
  rw [int_add_assoc_af]
  have hn : Int.ofNat (k1 + 1) + Int.ofNat k2 = Int.ofNat ((k1 + k2) + 1) := by
    have ha : Int.ofNat (k1 + 1) + Int.ofNat k2 = Int.ofNat ((k1 + 1) + k2) := rfl
    rw [ha, Nat.add_assoc k1 1 k2, Nat.add_comm 1 k2, ← Nat.add_assoc k1 k2 1]
  rw [hn]

theorem intLt_of_le_of_lt {a b c : Int} (h1 : IntLe a b) (h2 : IntLt b c) : IntLt a c := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 + k2, ?_⟩
  rw [int_add_assoc_af]
  have hn : Int.ofNat k1 + Int.ofNat (k2 + 1) = Int.ofNat ((k1 + k2) + 1) := by
    have ha : Int.ofNat k1 + Int.ofNat (k2 + 1) = Int.ofNat (k1 + (k2 + 1)) := rfl
    rw [ha, ← Nat.add_assoc k1 k2 1]
  rw [hn]

theorem intLe_add {a b c d : Int} (h1 : IntLe a b) (h2 : IntLe c d) : IntLe (a + c) (b + d) := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  refine ⟨k1 + k2, ?_⟩
  have hof : Int.ofNat (k1 + k2) = Int.ofNat k1 + Int.ofNat k2 := rfl
  rw [hof, int_add_assoc_af, ← int_add_assoc_af (Int.ofNat k1) c (Int.ofNat k2),
      int_add_comm_af (Int.ofNat k1) c, int_add_assoc_af c (Int.ofNat k1) (Int.ofNat k2),
      ← int_add_assoc_af a c (Int.ofNat k1 + Int.ofNat k2)]

theorem intLe_mul_nonneg {a b : Int} (h1 : IntLe 0 a) (h2 : IntLe 0 b) : IntLe 0 (a * b) := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  rw [int_zero_add_af, int_zero_add_af]
  refine ⟨k1 * k2, ?_⟩
  rw [int_zero_add_af]
  rfl

theorem intLt_mul_pos {a b : Int} (h1 : IntLt 0 a) (h2 : IntLt 0 b) : IntLt 0 (a * b) := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  rw [int_zero_add_af, int_zero_add_af]
  refine ⟨k1 * k2 + k1 + k2, ?_⟩
  rw [int_zero_add_af]
  have hm : Int.ofNat (k1 + 1) * Int.ofNat (k2 + 1) = Int.ofNat ((k1 + 1) * (k2 + 1)) := rfl
  rw [hm]
  have hnat : (k1 + 1) * (k2 + 1) = (k1 * k2 + k1 + k2) + 1 := by
    rw [nat_add_mul_af k1 1 (k2 + 1), Nat.mul_succ k1 k2, Nat.one_mul,
        Nat.add_assoc (k1 * k2 + k1) k2 1]
  rw [hnat]

theorem intLe_mul_of_nonneg_left {c a b : Int} (hc : IntLe 0 c) (h : IntLe a b) :
    IntLe (c * a) (c * b) := by
  rcases hc with ⟨kc, rfl⟩
  rcases h with ⟨k, rfl⟩
  rw [int_zero_add_af, int_mul_add_af]
  exact ⟨kc * k, rfl⟩

theorem int_sq_nonneg_af (a : Int) : IntLe 0 (a * a) := by
  cases a with
  | ofNat n =>
      refine ⟨n * n, ?_⟩
      rw [int_zero_add_af]
      rfl
  | negSucc n =>
      refine ⟨(n + 1) * (n + 1), ?_⟩
      rw [int_zero_add_af]
      rfl

theorem int_mul_pos_cancel_left {s a b : Int} (hs : IntLt 0 s) (h : s * a = s * b) : a = b := by
  rcases hs with ⟨k, rfl⟩
  rw [int_zero_add_af] at h
  rcases int_as_d a with ⟨p1, n1, rfl⟩
  rcases int_as_d b with ⟨p2, n2, rfl⟩
  rw [d_mul_pos (k + 1) p1 n1, d_mul_pos (k + 1) p2 n2] at h
  have hcr := d_cross_of_eq h
  rw [← Nat.mul_add, ← Nat.mul_add] at hcr
  have hlin := nat_mul_cancel_pos_af (Nat.zero_lt_succ k) hcr
  exact d_eq_of_cross hlin

theorem int_mul_pos_cancel_right {s a b : Int} (hs : IntLt 0 s) (h : a * s = b * s) : a = b := by
  rw [int_mul_comm_af a s, int_mul_comm_af b s] at h
  exact int_mul_pos_cancel_left hs h

theorem int_three_sq_cauchy_schwarz (a b c : Int) :
    IntLe ((a + b + c) * (a + b + c)) (3 * (a * a + b * b + c * c)) := by
  have hd : IntLe 0 ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
    have h1 := intLe_add (int_sq_nonneg_af (a - b)) (int_sq_nonneg_af (b - c))
    rw [int_add_zero_af] at h1
    have h2 := intLe_add h1 (int_sq_nonneg_af (c - a))
    rw [int_add_zero_af] at h2
    exact h2
  rcases hd with ⟨k, hk⟩
  rw [int_zero_add_af] at hk
  refine ⟨k, ?_⟩
  rw [← hk]
  have h4swap : ∀ w x y z : Int, (w + x) + (y + z) = (w + y) + (x + z) := by
    intro w x y z
    rw [int_add_assoc_af w x (y + z), ← int_add_assoc_af x y z, int_add_comm_af x y,
        int_add_assoc_af y x z, ← int_add_assoc_af w y (x + z)]
  have h3x : ∀ u : Int, u + u + u = 3 * u := by
    intro u
    have h111 : (3 : Int) = 1 + 1 + 1 := rfl
    rw [h111, int_add_mul_af, int_add_mul_af, int_one_mul_af]
  have hpair : ∀ u v : Int, (u + v) * (u + v) + (u - v) * (u - v) = (u * u + u * u) + (v * v + v * v) := by
    intro u v
    rw [int_add_mul_af, int_mul_add_af, int_mul_add_af,
        int_sub_mul_af, int_mul_sub_af, int_mul_sub_af, int_mul_comm_af v u]
    rw [int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_sub_eq_add_neg_af,
        int_neg_add_af, int_neg_neg_af]
    have hl : (u * u + u * v) + (u * v + v * v) = (u * u + v * v) + (u * v + u * v) := by
      rw [h4swap (u * u) (u * v) (u * v) (v * v), int_add_comm_af (u * v) (v * v),
          h4swap (u * u) (u * v) (v * v) (u * v)]
    have hr : (u * u + -(u * v)) + (-(u * v) + v * v) = (u * u + v * v) + -(u * v + u * v) := by
      rw [h4swap (u * u) (-(u * v)) (-(u * v)) (v * v), int_add_comm_af (-(u * v)) (v * v),
          h4swap (u * u) (-(u * v)) (v * v) (-(u * v)), ← int_neg_add_af]
    rw [hl, hr, h4swap (u * u + v * v) (u * v + u * v) (u * u + v * v) (-(u * v + u * v)),
        int_add_right_neg_af, int_add_zero_af, h4swap (u * u) (v * v) (u * u) (v * v)]
  have hexp : (a + b + c) * (a + b + c) +
      ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) =
      (a * a + b * b + c * c) + (a * a + b * b + c * c) + (a * a + b * b + c * c) := by
    have hsq : ∀ u v : Int, (u - v) * (u - v) = (u * u + v * v) + -(u * v + u * v) := by
      intro u v
      rw [int_sub_mul_af, int_mul_sub_af, int_mul_sub_af, int_mul_comm_af v u,
          int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_sub_eq_add_neg_af,
          int_neg_add_af, int_neg_neg_af]
      rw [h4swap (u * u) (-(u * v)) (-(u * v)) (v * v), int_add_comm_af (-(u * v)) (v * v),
          h4swap (u * u) (-(u * v)) (v * v) (-(u * v)), ← int_neg_add_af]
    have h1 : (a + b + c) * (a + b + c) =
        (a * a + b * b + c * c) + ((a * b + a * b) + (b * c + b * c) + (c * a + c * a)) := by
      rw [int_add_mul_af (a + b) c (a + b + c), int_mul_add_af (a + b) (a + b) c,
          int_mul_add_af c (a + b) c, int_add_mul_af a b (a + b),
          int_mul_add_af a a b, int_mul_add_af b a b,
          int_add_mul_af a b c, int_mul_add_af c a b,
          int_mul_comm_af b a, int_mul_comm_af a c, int_mul_comm_af c b]
      have hA : (a * a + a * b) + (a * b + b * b) = (a * a + b * b) + (a * b + a * b) := by
        rw [h4swap (a * a) (a * b) (a * b) (b * b), int_add_comm_af (a * b) (b * b),
            h4swap (a * a) (a * b) (b * b) (a * b)]
      have hB : (c * a + b * c) + (c * a + b * c) = (b * c + b * c) + (c * a + c * a) := by
        rw [h4swap (c * a) (b * c) (c * a) (b * c), int_add_comm_af (c * a + c * a) (b * c + b * c)]
      rw [hA, int_add_assoc_af ((a * a + b * b) + (a * b + a * b)) (c * a + b * c),
          ← int_add_assoc_af (c * a + b * c) (c * a + b * c) (c * c), hB,
          int_add_comm_af ((b * c + b * c) + (c * a + c * a)) (c * c),
          h4swap (a * a + b * b) (a * b + a * b) (c * c) ((b * c + b * c) + (c * a + c * a)),
          ← int_add_assoc_af (a * b + a * b) (b * c + b * c) (c * a + c * a)]
    have h2 : (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) =
        ((a * a + b * b + c * c) + (a * a + b * b + c * c)) +
        -((a * b + a * b) + (b * c + b * c) + (c * a + c * a)) := by
      rw [hsq a b, hsq b c, hsq c a,
          h4swap (a * a + b * b) (-(a * b + a * b)) (b * b + c * c) (-(b * c + b * c)),
          h4swap ((a * a + b * b) + (b * b + c * c)) (-(a * b + a * b) + -(b * c + b * c))
            (c * c + a * a) (-(c * a + c * a)),
          ← int_neg_add_af (a * b + a * b), ← int_neg_add_af ((a * b + a * b) + (b * c + b * c))]
      apply congrArg (fun t => t + -((a * b + a * b) + (b * c + b * c) + (c * a + c * a)))
      rw [int_add_comm_af (b * b) (c * c),
          ← int_add_assoc_af (a * a + b * b) (c * c) (b * b),
          int_add_assoc_af ((a * a + b * b) + c * c) (b * b) (c * c + a * a),
          int_add_comm_af (c * c) (a * a),
          ← int_add_assoc_af (b * b) (a * a) (c * c), int_add_comm_af (b * b) (a * a)]
    rw [h1, h2, h4swap (a * a + b * b + c * c) _ ((a * a + b * b + c * c) + (a * a + b * b + c * c)),
        int_add_right_neg_af, int_add_zero_af, ← int_add_assoc_af]
  have _ := hpair
  rw [hexp, h3x]

/-! ## Section 2: Exact Rational (`RatPair`) Arithmetic & Equivalence -/

structure RatPair where
  num : Int
  den : Int
  den_pos : IntLt 0 den

def ratEq (a b : RatPair) : Prop := a.num * b.den = b.num * a.den

def ratLe (a b : RatPair) : Prop := IntLe (a.num * b.den) (b.num * a.den)

def ratZero : RatPair := ⟨0, 1, ⟨0, rfl⟩⟩

def ratOne : RatPair := ⟨1, 1, ⟨0, rfl⟩⟩

def ratNeg (a : RatPair) : RatPair := ⟨-a.num, a.den, a.den_pos⟩

def ratAdd (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, intLt_mul_pos a.den_pos b.den_pos⟩

def ratSub (a b : RatPair) : RatPair := ratAdd a (ratNeg b)

def ratMul (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, intLt_mul_pos a.den_pos b.den_pos⟩

def ratInvPos (a : RatPair) (hpos : IntLt 0 a.num) : RatPair :=
  ⟨a.den, a.num, hpos⟩

theorem ratEq_refl (a : RatPair) : ratEq a a := rfl

theorem ratEq_symm {a b : RatPair} (h : ratEq a b) : ratEq b a := h.symm

theorem ratEq_trans {a b c : RatPair} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  unfold ratEq at h1 h2 ⊢
  apply int_mul_pos_cancel_right b.den_pos
  rw [int_mul_assoc_af a.num c.den b.den, int_mul_comm_af c.den b.den,
      ← int_mul_assoc_af a.num b.den c.den, h1,
      int_mul_assoc_af b.num a.den c.den, int_mul_comm_af a.den c.den,
      ← int_mul_assoc_af b.num c.den a.den, h2,
      int_mul_assoc_af c.num b.den a.den, int_mul_comm_af b.den a.den,
      ← int_mul_assoc_af c.num a.den b.den]

theorem ratAdd_comm (a b : RatPair) : ratEq (ratAdd a b) (ratAdd b a) := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [int_add_comm_af (a.num * b.den) (b.num * a.den), int_mul_comm_af b.den a.den]

theorem ratAdd_assoc (a b c : RatPair) :
    ratEq (ratAdd (ratAdd a b) c) (ratAdd a (ratAdd b c)) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
         (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
         ((a.den * b.den) * c.den)
  rw [int_mul_assoc_af a.den b.den c.den]
  apply congrArg (fun t => t * (a.den * (b.den * c.den)))
  rw [int_add_mul_af, int_add_mul_af, int_mul_assoc_af a.num b.den c.den, int_add_assoc_af]
  apply congrArg (fun t => a.num * (b.den * c.den) + t)
  have h1 : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [int_mul_assoc_af, int_mul_comm_af a.den c.den, ← int_mul_assoc_af]
  have h2 : c.num * (a.den * b.den) = c.num * b.den * a.den := by
    rw [int_mul_comm_af a.den b.den, ← int_mul_assoc_af]
  rw [h1, h2]

theorem ratAdd_zero (a : RatPair) : ratEq (ratAdd a ratZero) a := by
  change (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  rw [int_mul_one_af, int_zero_mul_af, int_add_zero_af, int_mul_one_af]

theorem ratAdd_neg (a : RatPair) : ratEq (ratAdd a (ratNeg a)) ratZero := by
  change (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  rw [int_neg_mul_af, int_add_right_neg_af, int_zero_mul_af, int_zero_mul_af]

theorem ratMul_comm (a b : RatPair) : ratEq (ratMul a b) (ratMul b a) := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [int_mul_comm_af a.num b.num, int_mul_comm_af b.den a.den]

theorem ratMul_assoc (a b c : RatPair) :
    ratEq (ratMul (ratMul a b) c) (ratMul a (ratMul b c)) := by
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  rw [int_mul_assoc_af a.num b.num c.num, int_mul_assoc_af a.den b.den c.den]

theorem ratMul_one (a : RatPair) : ratEq (ratMul a ratOne) a := by
  change (a.num * 1) * a.den = a.num * (a.den * 1)
  rw [int_mul_one_af, int_mul_one_af]

theorem ratMul_zero (a : RatPair) : ratEq (ratMul a ratZero) ratZero := by
  change (a.num * 0) * 1 = 0 * (a.den * 1)
  rw [int_mul_zero_af, int_zero_mul_af, int_zero_mul_af]

theorem ratMul_add_left (a b c : RatPair) :
    ratEq (ratMul a (ratAdd b c)) (ratAdd (ratMul a b) (ratMul a c)) := by
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
         (a.den * (b.den * c.den))
  rw [int_mul_add_af, int_add_mul_af, int_add_mul_af]
  have ht1 : a.num * (b.num * c.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * b.num * (a.den * c.den) * (a.den * (b.den * c.den)) := by
    rw [← int_mul_assoc_af a.num b.num c.den,
        int_mul_assoc_af (a.num * b.num) c.den (a.den * b.den * (a.den * c.den)),
        int_mul_assoc_af (a.num * b.num) (a.den * c.den) (a.den * (b.den * c.den))]
    apply congrArg (fun t => a.num * b.num * t)
    rw [int_mul_comm_af (a.den * b.den) (a.den * c.den),
        ← int_mul_assoc_af c.den (a.den * c.den) (a.den * b.den),
        int_mul_comm_af c.den (a.den * c.den),
        int_mul_assoc_af (a.den * c.den) c.den (a.den * b.den),
        int_mul_comm_af c.den (a.den * b.den), int_mul_assoc_af a.den b.den c.den]
  have ht2 : a.num * (c.num * b.den) * (a.den * b.den * (a.den * c.den)) =
      a.num * c.num * (a.den * b.den) * (a.den * (b.den * c.den)) := by
    rw [← int_mul_assoc_af a.num c.num b.den,
        int_mul_assoc_af (a.num * c.num) b.den (a.den * b.den * (a.den * c.den)),
        int_mul_assoc_af (a.num * c.num) (a.den * b.den) (a.den * (b.den * c.den))]
    apply congrArg (fun t => a.num * c.num * t)
    rw [← int_mul_assoc_af b.den (a.den * b.den) (a.den * c.den),
        int_mul_comm_af b.den (a.den * b.den),
        int_mul_assoc_af (a.den * b.den) b.den (a.den * c.den),
        int_mul_comm_af b.den (a.den * c.den),
        int_mul_assoc_af a.den c.den b.den, int_mul_comm_af c.den b.den]
  rw [ht1, ht2]

theorem ratMul_add_right (a b c : RatPair) :
    ratEq (ratMul (ratAdd a b) c) (ratAdd (ratMul a c) (ratMul b c)) := by
  have h1 := ratMul_comm (ratAdd a b) c
  have h2 := ratMul_add_left c a b
  have h3 : ratEq (ratAdd (ratMul c a) (ratMul c b)) (ratAdd (ratMul a c) (ratMul b c)) := by
    change ((c.num * a.num) * (c.den * b.den) + (c.num * b.num) * (c.den * a.den)) *
           ((a.den * c.den) * (b.den * c.den)) =
           ((a.num * c.num) * (b.den * c.den) + (b.num * c.num) * (a.den * c.den)) *
           ((c.den * a.den) * (c.den * b.den))
    rw [int_mul_comm_af c.num a.num, int_mul_comm_af c.num b.num,
        int_mul_comm_af c.den a.den, int_mul_comm_af c.den b.den]
  exact ratEq_trans (ratEq_trans h1 h2) h3

theorem ratInvPos_mul_cancel (a : RatPair) (hpos : IntLt 0 a.num) :
    ratEq (ratMul a (ratInvPos a hpos)) ratOne := by
  change (a.num * a.den) * 1 = 1 * (a.den * a.num)
  rw [int_mul_one_af, int_one_mul_af, int_mul_comm_af a.num a.den]

theorem ratLe_refl (a : RatPair) : ratLe a a := intLe_refl (a.num * a.den)

theorem ratLe_trans {a b c : RatPair} (h1 : ratLe a b) (h2 : ratLe b c) : ratLe a c := by
  unfold ratLe at h1 h2 ⊢
  have h1' := intLe_mul_of_nonneg_left (intLt_imp_intLe c.den_pos) h1
  have h2' := intLe_mul_of_nonneg_left (intLt_imp_intLe a.den_pos) h2
  have he1 : c.den * (a.num * b.den) = b.den * (a.num * c.den) := by
    rw [int_mul_comm_af c.den (a.num * b.den), int_mul_assoc_af a.num b.den c.den,
        int_mul_comm_af b.den c.den, ← int_mul_assoc_af a.num c.den b.den,
        int_mul_comm_af (a.num * c.den) b.den]
  have he2 : c.den * (b.num * a.den) = a.den * (b.num * c.den) := by
    rw [int_mul_comm_af c.den (b.num * a.den), int_mul_assoc_af b.num a.den c.den,
        int_mul_comm_af a.den c.den, ← int_mul_assoc_af b.num c.den a.den,
        int_mul_comm_af (b.num * c.den) a.den]
  have he3 : a.den * (c.num * b.den) = b.den * (c.num * a.den) := by
    rw [int_mul_comm_af a.den (c.num * b.den), int_mul_assoc_af c.num b.den a.den,
        int_mul_comm_af b.den a.den, ← int_mul_assoc_af c.num a.den b.den,
        int_mul_comm_af (c.num * a.den) b.den]
  rw [he1, he2] at h1'
  rw [he3] at h2'
  have hcomb := intLe_trans h1' h2'
  rcases hcomb with ⟨k, hk⟩
  rcases b.den_pos with ⟨m, hm⟩
  rw [int_zero_add_af] at hm
  rcases int_as_d (c.num * a.den - a.num * c.den) with ⟨p, n, hpn⟩
  have hbm : b.den * (c.num * a.den - a.num * c.den) = Int.ofNat k := by
    rw [int_mul_sub_af, hk, int_add_comm_af (b.den * (a.num * c.den)) (Int.ofNat k),
        int_add_sub_cancel_af]
  rw [hm, hpn, d_mul_pos (m + 1) p n] at hbm
  have hcr := d_cross_of_eq (hbm.trans (d_pos k).symm)
  rw [Nat.add_zero] at hcr
  have hle_np : n ≤ p := by
    cases nat_lt_or_ge_af p n with
    | inr hge => exact hge
    | inl hlt =>
        have hsub : p + (n - p) = n := nat_add_sub_of_le_af (Nat.le_of_lt hlt)
        cases hd : n - p with
        | zero =>
            rw [hd, Nat.add_zero] at hsub
            rw [hsub] at hlt
            exact False.elim (Nat.lt_irrefl n hlt)
        | succ d' =>
            rw [hd] at hsub
            rw [← hsub, Nat.mul_add] at hcr
            have hlt1 : (m + 1) * p < (m + 1) * p + (k + (m + 1) * (d' + 1)) := by
              rw [Nat.mul_succ (m + 1) d', ← Nat.add_assoc k ((m + 1) * d') (m + 1),
                  Nat.add_succ (k + (m + 1) * d') m, Nat.add_succ ((m + 1) * p)]
              exact Nat.lt_of_le_of_lt (Nat.le_add_right ((m + 1) * p) (k + (m + 1) * d' + m))
                (Nat.lt_succ_self _)
            rw [Nat.add_comm k ((m + 1) * p + (m + 1) * (d' + 1)),
                Nat.add_assoc ((m + 1) * p) ((m + 1) * (d' + 1)) k,
                Nat.add_comm ((m + 1) * (d' + 1)) k] at hcr
            rw [← hcr] at hlt1
            exact False.elim (Nat.lt_irrefl ((m + 1) * p) hlt1)
  have hdiff := nat_add_sub_of_le_af hle_np
  have hdpn : D p n = Int.ofNat (p - n) := by
    have hsh := d_pos_shift (p - n) n
    rw [hdiff] at hsh
    exact hsh
  rw [hdpn] at hpn
  refine ⟨p - n, ?_⟩
  rw [← hpn, int_add_comm_af, int_sub_add_cancel_af]

theorem rat_sq_nonneg (a : RatPair) : ratLe ratZero (ratMul a a) := by
  unfold ratLe ratZero ratMul
  rw [int_zero_mul_af, int_mul_one_af]
  exact int_sq_nonneg_af a.num

/-! ## Section 3: General-Dimension Exact Finite Sums & Matrix Algebra -/

def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

theorem sumN_zero (f : Nat → Int) : sumN 0 f = 0 := rfl

theorem sumN_succ (n : Nat) (f : Nat → Int) : sumN (n + 1) f = sumN n f + f n := rfl

theorem sumN_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumN_succ, sumN_succ,
          ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))),
          h n (Nat.lt_succ_self n)]

theorem sumN_const_zero (n : Nat) : sumN n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, ih, int_add_zero_af]

theorem sumN_add (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumN_succ, sumN_succ, sumN_succ, ih]
      rw [int_add_assoc_af (sumN n f) (sumN n g) (f n + g n),
          ← int_add_assoc_af (sumN n g) (f n) (g n),
          int_add_comm_af (sumN n g) (f n),
          int_add_assoc_af (f n) (sumN n g) (g n),
          ← int_add_assoc_af (sumN n f) (f n) (sumN n g + g n)]

theorem sumN_neg (n : Nat) (f : Nat → Int) :
    sumN n (fun i => -(f i)) = -(sumN n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN_succ, sumN_succ, ih, int_neg_add_af]

theorem sumN_sub (n : Nat) (f g : Nat → Int) :
    sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  have h1 : sumN n (fun i => f i - g i) = sumN n (fun i => f i + -(g i)) := rfl
  rw [h1, sumN_add, sumN_neg, ← int_sub_eq_add_neg_af]

theorem sumN_scale_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => rw [sumN_zero, sumN_zero, int_mul_zero_af]
  | succ n ih => rw [sumN_succ, sumN_succ, ih, int_mul_add_af]

theorem sumN_scale_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumN n (fun i => f i * c) = sumN n f * c := by
  induction n with
  | zero => rw [sumN_zero, sumN_zero, int_zero_mul_af]
  | succ n ih => rw [sumN_succ, sumN_succ, ih, int_add_mul_af]

theorem sumN_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumN m (fun i => sumN n (fun j => f i j)) = sumN n (fun j => sumN m (fun i => f i j)) := by
  induction m with
  | zero =>
      rw [sumN_zero]
      have hz := sumN_const_zero n
      exact hz.symm
  | succ m ih =>
      rw [sumN_succ, ih]
      have hadd := sumN_add n (fun j => sumN m (fun i => f i j)) (fun j => f m j)
      exact hadd.symm

theorem sumN_split (r nuis : Nat) (f : Nat → Int) :
    sumN (r + nuis) f = sumN r f + sumN nuis (fun t => f (r + t)) := by
  induction nuis with
  | zero => rw [Nat.add_zero, sumN_zero, int_add_zero_af]
  | succ k ih =>
      rw [Nat.add_succ, sumN_succ, sumN_succ, ih, int_add_assoc_af]

theorem sumN_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → IntLe 0 (f i)) :
    IntLe 0 (sumN n f) := by
  induction n with
  | zero => exact intLe_refl 0
  | succ n ih =>
      rw [sumN_succ]
      have h1 := ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have h2 := h n (Nat.lt_succ_self n)
      have h3 := intLe_add h1 h2
      rw [int_add_zero_af] at h3
      exact h3

theorem sumN_sq_nonneg (n : Nat) (f : Nat → Int) :
    IntLe 0 (sumN n (fun i => f i * f i)) :=
  sumN_nonneg (fun i _ => int_sq_nonneg_af (f i))

theorem sumN_le_sumN {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → IntLe (f i) (g i)) :
    IntLe (sumN n f) (sumN n g) := by
  induction n with
  | zero => exact intLe_refl 0
  | succ n ih =>
      rw [sumN_succ, sumN_succ]
      exact intLe_add (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
        (h n (Nat.lt_succ_self n))

def deltaInt (i j : Nat) : Int := if Nat.beq i j then 1 else 0

theorem deltaInt_self (i : Nat) : deltaInt i i = 1 := by
  unfold deltaInt
  rw [nat_beq_self_af]
  rfl

theorem deltaInt_ne {i j : Nat} (h : i ≠ j) : deltaInt i j = 0 := by
  unfold deltaInt
  rw [nat_beq_false_of_ne_af h]
  rfl

theorem deltaInt_comm (i j : Nat) : deltaInt i j = deltaInt j i := by
  unfold deltaInt
  rw [nat_beq_comm_af]

theorem sumN_delta_left {n k : Nat} (hk : k < n) (f : Nat → Int) :
    sumN n (fun t => deltaInt k t * f t) = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
      rw [sumN_succ]
      cases nat_lt_or_ge_af k n with
      | inl hlt =>
          have hne : k ≠ n := Nat.ne_of_lt hlt
          rw [ih hlt, deltaInt_ne hne, int_zero_mul_af, int_add_zero_af]
      | inr hge =>
          have heq : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hge
          rw [heq]
          have hzero : sumN n (fun t => deltaInt n t * f t) = 0 := by
            have hc : sumN n (fun t => deltaInt n t * f t) = sumN n (fun _ => 0) := by
              apply sumN_congr
              intro t ht
              have hne : n ≠ t := fun h => Nat.lt_irrefl t (h ▸ ht)
              rw [deltaInt_ne hne, int_zero_mul_af]
            rw [hc, sumN_const_zero]
          rw [hzero, int_zero_add_af, deltaInt_self, int_one_mul_af]

theorem sumN_delta_right {n k : Nat} (hk : k < n) (f : Nat → Int) :
    sumN n (fun t => f t * deltaInt t k) = f k := by
  have hc : sumN n (fun t => f t * deltaInt t k) = sumN n (fun t => deltaInt k t * f t) := by
    apply sumN_congr
    intro t _
    rw [deltaInt_comm t k, int_mul_comm_af]
  rw [hc]
  exact sumN_delta_left hk f

abbrev Mat := Nat → Nat → Int
abbrev Vec := Nat → Int

def matMul (k : Nat) (A B : Mat) : Mat := fun i j => sumN k (fun t => A i t * B t j)
def matId : Mat := fun i j => deltaInt i j
def matZero : Mat := fun _ _ => 0
def matAdd (A B : Mat) : Mat := fun i j => A i j + B i j
def matSub (A B : Mat) : Mat := fun i j => A i j - B i j
def matNeg (A : Mat) : Mat := fun i j => -(A i j)
def matScale (s : Int) (A : Mat) : Mat := fun i j => s * A i j
def matTrans (A : Mat) : Mat := fun i j => A j i
def matVec (k : Nat) (A : Mat) (x : Vec) : Vec := fun i => sumN k (fun t => A i t * x t)
def vecDot (d : Nat) (u v : Vec) : Int := sumN d (fun i => u i * v i)
def vecNormSq (d : Nat) (v : Vec) : Int := vecDot d v v
def frobSq (m n : Nat) (A : Mat) : Int :=
  sumN m (fun i => sumN n (fun j => A i j * A i j))

theorem matMul_assoc (p q : Nat) (A B C : Mat) (i j : Nat) :
    matMul q (matMul p A B) C i j = matMul p A (matMul q B C) i j := by
  unfold matMul
  have h1 : sumN q (fun t => sumN p (fun s => A i s * B s t) * C t j) =
      sumN q (fun t => sumN p (fun s => A i s * (B s t * C t j))) := by
    apply sumN_congr
    intro t _
    rw [← sumN_scale_right p (C t j)]
    apply sumN_congr
    intro s _
    rw [int_mul_assoc_af]
  rw [h1, sumN_swap]
  apply sumN_congr
  intro s _
  rw [sumN_scale_left]

theorem matMul_id_left {r : Nat} (A : Mat) {i : Nat} (hi : i < r) (j : Nat) :
    matMul r matId A i j = A i j :=
  sumN_delta_left hi (fun t => A t j)

theorem matMul_id_right {r : Nat} (A : Mat) (i : Nat) {j : Nat} (hj : j < r) :
    matMul r A matId i j = A i j :=
  sumN_delta_right hj (fun t => A i t)

theorem matMul_zero_left (k : Nat) (A : Mat) (i j : Nat) :
    matMul k matZero A i j = 0 := by
  unfold matMul matZero
  have hc : sumN k (fun t => 0 * A t j) = sumN k (fun _ => 0) :=
    sumN_congr (fun t _ => int_zero_mul_af (A t j))
  rw [hc, sumN_const_zero]

theorem matMul_zero_right (k : Nat) (A : Mat) (i j : Nat) :
    matMul k A matZero i j = 0 := by
  unfold matMul matZero
  have hc : sumN k (fun t => A i t * 0) = sumN k (fun _ => 0) :=
    sumN_congr (fun t _ => int_mul_zero_af (A i t))
  rw [hc, sumN_const_zero]

theorem matMul_add_left (k : Nat) (A B C : Mat) (i j : Nat) :
    matMul k (matAdd A B) C i j = matMul k A C i j + matMul k B C i j := by
  unfold matMul matAdd
  have hc : sumN k (fun t => (A i t + B i t) * C t j) =
      sumN k (fun t => A i t * C t j + B i t * C t j) :=
    sumN_congr (fun t _ => int_add_mul_af (A i t) (B i t) (C t j))
  rw [hc, sumN_add]

theorem matMul_add_right (k : Nat) (A B C : Mat) (i j : Nat) :
    matMul k A (matAdd B C) i j = matMul k A B i j + matMul k A C i j := by
  unfold matMul matAdd
  have hc : sumN k (fun t => A i t * (B t j + C t j)) =
      sumN k (fun t => A i t * B t j + A i t * C t j) :=
    sumN_congr (fun t _ => int_mul_add_af (A i t) (B t j) (C t j))
  rw [hc, sumN_add]

theorem matMul_sub_left (k : Nat) (A B C : Mat) (i j : Nat) :
    matMul k (matSub A B) C i j = matMul k A C i j - matMul k B C i j := by
  unfold matMul matSub
  have hc : sumN k (fun t => (A i t - B i t) * C t j) =
      sumN k (fun t => A i t * C t j - B i t * C t j) :=
    sumN_congr (fun t _ => int_sub_mul_af (A i t) (B i t) (C t j))
  rw [hc, sumN_sub]

theorem matMul_sub_right (k : Nat) (A B C : Mat) (i j : Nat) :
    matMul k A (matSub B C) i j = matMul k A B i j - matMul k A C i j := by
  unfold matMul matSub
  have hc : sumN k (fun t => A i t * (B t j - C t j)) =
      sumN k (fun t => A i t * B t j - A i t * C t j) :=
    sumN_congr (fun t _ => int_mul_sub_af (A i t) (B t j) (C t j))
  rw [hc, sumN_sub]

theorem matMul_scale_left (k : Nat) (s : Int) (A B : Mat) (i j : Nat) :
    matMul k (matScale s A) B i j = s * matMul k A B i j := by
  unfold matMul matScale
  have hc : sumN k (fun t => (s * A i t) * B t j) = sumN k (fun t => s * (A i t * B t j)) :=
    sumN_congr (fun t _ => int_mul_assoc_af s (A i t) (B t j))
  rw [hc, sumN_scale_left]

theorem matMul_scale_right (k : Nat) (s : Int) (A B : Mat) (i j : Nat) :
    matMul k A (matScale s B) i j = s * matMul k A B i j := by
  unfold matMul matScale
  have hc : sumN k (fun t => A i t * (s * B t j)) = sumN k (fun t => s * (A i t * B t j)) :=
    sumN_congr (fun t _ => by
      rw [← int_mul_assoc_af, int_mul_comm_af (A i t) s, int_mul_assoc_af])
  rw [hc, sumN_scale_left]

theorem matTrans_involutive (A : Mat) (i j : Nat) : matTrans (matTrans A) i j = A i j := rfl

theorem matTrans_id (i j : Nat) : matTrans matId i j = matId i j := deltaInt_comm j i

theorem matTrans_mul (k : Nat) (A B : Mat) (i j : Nat) :
    matTrans (matMul k A B) i j = matMul k (matTrans B) (matTrans A) i j := by
  unfold matTrans matMul
  exact sumN_congr (fun t _ => int_mul_comm_af (A j t) (B t i))

theorem vecDot_comm (d : Nat) (u v : Vec) : vecDot d u v = vecDot d v u :=
  sumN_congr (fun i _ => int_mul_comm_af (u i) (v i))

theorem vecDot_add_left (d : Nat) (u v w : Vec) :
    vecDot d (fun i => u i + v i) w = vecDot d u w + vecDot d v w := by
  unfold vecDot
  have hc : sumN d (fun i => (u i + v i) * w i) = sumN d (fun i => u i * w i + v i * w i) :=
    sumN_congr (fun i _ => int_add_mul_af (u i) (v i) (w i))
  rw [hc, sumN_add]

theorem vecDot_add_right (d : Nat) (u v w : Vec) :
    vecDot d u (fun i => v i + w i) = vecDot d u v + vecDot d u w := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm d v u, vecDot_comm d w u]

theorem vecDot_scale_left (d : Nat) (s : Int) (u v : Vec) :
    vecDot d (fun i => s * u i) v = s * vecDot d u v := by
  unfold vecDot
  have hc : sumN d (fun i => (s * u i) * v i) = sumN d (fun i => s * (u i * v i)) :=
    sumN_congr (fun i _ => int_mul_assoc_af s (u i) (v i))
  rw [hc, sumN_scale_left]

theorem vecNormSq_nonneg (d : Nat) (v : Vec) : IntLe 0 (vecNormSq d v) :=
  sumN_sq_nonneg d v

theorem frobSq_nonneg (m n : Nat) (A : Mat) : IntLe 0 (frobSq m n A) :=
  sumN_nonneg (fun i _ => sumN_sq_nonneg n (fun j => A i j))

theorem frobSq_trans (m n : Nat) (A : Mat) : frobSq m n A = frobSq n m (matTrans A) :=
  sumN_swap m n (fun i j => A i j * A i j)

theorem frobSq_scale (m n : Nat) (s : Int) (A : Mat) :
    frobSq m n (matScale s A) = (s * s) * frobSq m n A := by
  unfold frobSq matScale
  have h1 : sumN m (fun i => sumN n (fun j => (s * A i j) * (s * A i j))) =
      sumN m (fun i => (s * s) * sumN n (fun j => A i j * A i j)) := by
    apply sumN_congr
    intro i _
    rw [← sumN_scale_left]
    apply sumN_congr
    intro j _
    rw [int_mul_assoc_af s (A i j) (s * A i j), ← int_mul_assoc_af (A i j) s (A i j),
        int_mul_comm_af (A i j) s, int_mul_assoc_af s (A i j) (A i j),
        ← int_mul_assoc_af s s (A i j * A i j)]
  rw [h1, sumN_scale_left]

/-! ## Section 4: Exact Algebraic Platonic Key Existence, Invertibility, Uniqueness & Groupoid -/

def MatEqOn (m n : Nat) (A B : Mat) : Prop :=
  ∀ i, i < m → ∀ j, j < n → A i j = B i j

def platonicKey (n_out : Nat) (L2 B1 : Mat) : Mat := matMul n_out L2 B1

theorem matMul_congr_left {m k n : Nat} {A1 A2 B : Mat}
    (h : MatEqOn m k A1 A2) : MatEqOn m n (matMul k A1 B) (matMul k A2 B) := by
  intro i hi j _
  unfold matMul
  exact sumN_congr (fun t ht => by rw [h i hi t ht])

theorem matMul_congr_right {m k n : Nat} {A B1 B2 : Mat}
    (h : MatEqOn k n B1 B2) : MatEqOn m n (matMul k A B1) (matMul k A B2) := by
  intro i _ j hj
  unfold matMul
  exact sumN_congr (fun t ht => by rw [h t ht j hj])

theorem platonic_key_A_transport {n_out r n_in : Nat}
    {A1 B1 A2 B2 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId) :
    MatEqOn r n_in (matMul r (platonicKey n_out L2 B1) A1) A2 := by
  intro i hi j hj
  unfold platonicKey
  rw [matMul_assoc n_out r L2 B1 A1 i j]
  have h1 : matMul n_out L2 (matMul r B1 A1) i j = matMul n_out L2 (matMul r B2 A2) i j :=
    matMul_congr_right htask i hi j hj
  rw [h1, ← matMul_assoc n_out r L2 B2 A2 i j]
  have h2 : matMul r (matMul n_out L2 B2) A2 i j = matMul r matId A2 i j :=
    matMul_congr_left hL2 i hi j hj
  rw [h2, matMul_id_left A2 hi j]

theorem platonic_key_B_right_transport {n_out r n_in : Nat}
    {A1 B1 A2 B2 R1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId) :
    MatEqOn n_out r (matMul r B2 (platonicKey n_out L2 B1)) B1 := by
  intro i hi j hj
  have hA := platonic_key_A_transport htask hL2
  have hBA : MatEqOn n_out n_in (matMul r B2 (matMul r (platonicKey n_out L2 B1) A1))
      (matMul r B1 A1) := by
    intro u hu v hv
    rw [matMul_congr_right hA u hu v hv, ← htask u hu v hv]
  have hmul : matMul n_in (matMul r (matMul r B2 (platonicKey n_out L2 B1)) A1) R1 i j =
      matMul n_in (matMul r B1 A1) R1 i j := by
    apply matMul_congr_left _ i hi j hj
    intro u hu v hv
    rw [matMul_assoc r r B2 (platonicKey n_out L2 B1) A1 u v, hBA u hu v hv]
  rw [matMul_assoc r n_in (matMul r B2 (platonicKey n_out L2 B1)) A1 R1 i j,
      matMul_assoc r n_in B1 A1 R1 i j] at hmul
  rw [matMul_congr_right hR1 i hi j hj, matMul_congr_right hR1 i hi j hj,
      matMul_id_right _ i hj, matMul_id_right _ i hj] at hmul
  exact hmul

theorem platonic_key_left_inv {n_out r n_in : Nat}
    {A1 B1 A2 B2 R1 L1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) matId)
    (hL1 : MatEqOn r r (matMul n_out L1 B1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId) :
    MatEqOn r r (matMul r (platonicKey n_out L1 B2) (platonicKey n_out L2 B1)) matId := by
  intro i hi j hj
  have hB := platonic_key_B_right_transport htask hR1 hL2
  unfold platonicKey
  rw [matMul_assoc n_out r L1 B2 (matMul n_out L2 B1) i j]
  have h1 : matMul n_out L1 (matMul r B2 (matMul n_out L2 B1)) i j = matMul n_out L1 B1 i j :=
    matMul_congr_right hB i hi j hj
  rw [h1, hL1 i hi j hj]

theorem platonic_key_right_inv {n_out r n_in : Nat}
    {A1 B1 A2 B2 R2 L1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR2 : MatEqOn r r (matMul n_in A2 R2) matId)
    (hL1 : MatEqOn r r (matMul n_out L1 B1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId) :
    MatEqOn r r (matMul r (platonicKey n_out L2 B1) (platonicKey n_out L1 B2)) matId :=
  platonic_key_left_inv (fun i hi j hj => (htask i hi j hj).symm) hR2 hL2 hL1

theorem platonic_key_B_inv_transport {n_out r n_in : Nat}
    {A1 B1 A2 B2 R2 L1 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR2 : MatEqOn r r (matMul n_in A2 R2) matId)
    (hL1 : MatEqOn r r (matMul n_out L1 B1) matId) :
    MatEqOn n_out r (matMul r B1 (platonicKey n_out L1 B2)) B2 :=
  platonic_key_B_right_transport (fun i hi j hj => (htask i hi j hj).symm) hR2 hL1

theorem platonic_key_A_inv_transport {n_out r n_in : Nat}
    {A1 B1 A2 B2 L1 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hL1 : MatEqOn r r (matMul n_out L1 B1) matId) :
    MatEqOn r n_in (matMul r (platonicKey n_out L1 B2) A2) A1 :=
  platonic_key_A_transport (fun i hi j hj => (htask i hi j hj).symm) hL1

theorem platonic_key_unique_from_A {n_out r n_in : Nat}
    {A1 B1 A2 B2 R1 L2 Q : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId)
    (hQ : MatEqOn r n_in (matMul r Q A1) A2) :
    MatEqOn r r Q (platonicKey n_out L2 B1) := by
  intro i hi j hj
  have hA := platonic_key_A_transport htask hL2
  have hEqA : MatEqOn r n_in (matMul r Q A1) (matMul r (platonicKey n_out L2 B1) A1) :=
    fun u hu v hv => (hQ u hu v hv).trans (hA u hu v hv).symm
  have hmul : matMul n_in (matMul r Q A1) R1 i j =
      matMul n_in (matMul r (platonicKey n_out L2 B1) A1) R1 i j :=
    matMul_congr_left hEqA i hi j hj
  rw [matMul_assoc r n_in Q A1 R1 i j,
      matMul_assoc r n_in (platonicKey n_out L2 B1) A1 R1 i j,
      matMul_congr_right hR1 i hi j hj, matMul_congr_right hR1 i hi j hj,
      matMul_id_right Q i hj, matMul_id_right (platonicKey n_out L2 B1) i hj] at hmul
  exact hmul

theorem platonic_key_unique_from_B {n_out r n_in : Nat}
    {A1 B1 A2 B2 R1 L2 Q : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId)
    (hQ : MatEqOn n_out r (matMul r B2 Q) B1) :
    MatEqOn r r Q (platonicKey n_out L2 B1) := by
  intro i hi j hj
  have hB := platonic_key_B_right_transport htask hR1 hL2
  have hEqB : MatEqOn n_out r (matMul r B2 Q) (matMul r B2 (platonicKey n_out L2 B1)) :=
    fun u hu v hv => (hQ u hu v hv).trans (hB u hu v hv).symm
  have hmul : matMul n_out L2 (matMul r B2 Q) i j =
      matMul n_out L2 (matMul r B2 (platonicKey n_out L2 B1)) i j :=
    matMul_congr_right hEqB i hi j hj
  rw [← matMul_assoc n_out r L2 B2 Q i j,
      ← matMul_assoc n_out r L2 B2 (platonicKey n_out L2 B1) i j,
      matMul_congr_left hL2 i hi j hj, matMul_congr_left hL2 i hi j hj,
      matMul_id_left Q hi j, matMul_id_left (platonicKey n_out L2 B1) hi j] at hmul
  exact hmul

theorem platonic_key_exists_unique {n_out r n_in : Nat}
    {A1 B1 A2 B2 R1 R2 L1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) matId)
    (hR2 : MatEqOn r r (matMul n_in A2 R2) matId)
    (hL1 : MatEqOn r r (matMul n_out L1 B1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId) :
    ∃ P Pinv : Mat,
      MatEqOn r n_in (matMul r P A1) A2 ∧
      MatEqOn n_out r (matMul r B1 Pinv) B2 ∧
      MatEqOn r r (matMul r Pinv P) matId ∧
      MatEqOn r r (matMul r P Pinv) matId ∧
      (∀ Q : Mat, MatEqOn r n_in (matMul r Q A1) A2 → MatEqOn r r Q P) :=
  ⟨platonicKey n_out L2 B1, platonicKey n_out L1 B2,
   platonic_key_A_transport htask hL2,
   platonic_key_B_inv_transport htask hR2 hL1,
   platonic_key_left_inv htask hR1 hL1 hL2,
   platonic_key_right_inv htask hR2 hL1 hL2,
   fun _ hQ => platonic_key_unique_from_A htask hR1 hL2 hQ⟩

theorem platonic_key_refl {n_out r : Nat} {B1 L1 : Mat}
    (hL1 : MatEqOn r r (matMul n_out L1 B1) matId) :
    MatEqOn r r (platonicKey n_out L1 B1) matId := hL1

theorem platonic_key_cocycle {n_out r n_in : Nat}
    {A1 B1 A2 B2 A3 B3 R1 L2 L3 : Mat}
    (h12 : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (h23 : MatEqOn n_out n_in (matMul r B2 A2) (matMul r B3 A3))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) matId)
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId)
    (hL3 : MatEqOn r r (matMul n_out L3 B3) matId) :
    MatEqOn r r (matMul r (platonicKey n_out L3 B2) (platonicKey n_out L2 B1))
      (platonicKey n_out L3 B1) := by
  have h13 : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B3 A3) :=
    fun i hi j hj => (h12 i hi j hj).trans (h23 i hi j hj)
  apply platonic_key_unique_from_A h13 hR1 hL3
  intro i hi j hj
  rw [matMul_assoc r r (platonicKey n_out L3 B2) (platonicKey n_out L2 B1) A1 i j]
  have hA12 := platonic_key_A_transport h12 hL2
  have hA23 := platonic_key_A_transport h23 hL3
  rw [matMul_congr_right hA12 i hi j hj, hA23 i hi j hj]

theorem platonic_key_sufficiency {n_out r n_in : Nat} {A1 B1 A2 B2 P : Mat}
    (hA : MatEqOn r n_in (matMul r P A1) A2)
    (hB : MatEqOn n_out r (matMul r B2 P) B1) :
    MatEqOn n_out n_in (matMul r B2 A2) (matMul r B1 A1) := by
  intro i hi j hj
  rw [← matMul_congr_right hA i hi j hj, ← matMul_assoc r r B2 P A1 i j,
      matMul_congr_left hB i hi j hj]

/-! ### Exact-Q Scaled Rational Platonic Key (`GL_r(Q)` over arbitrary integer scales `s1, s2 > 0`) -/

theorem scaled_platonic_key_A_transport {n_out r n_in : Nat} {s2 : Int}
    {A1 B1 A2 B2 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId)) :
    MatEqOn r n_in (matMul r (platonicKey n_out L2 B1) A1) (matScale s2 A2) := by
  intro i hi j hj
  unfold platonicKey
  rw [matMul_assoc n_out r L2 B1 A1 i j,
      matMul_congr_right htask i hi j hj,
      ← matMul_assoc n_out r L2 B2 A2 i j,
      matMul_congr_left hL2 i hi j hj,
      matMul_scale_left r s2 matId A2 i j,
      matMul_id_left A2 hi j]
  rfl

theorem scaled_platonic_key_B_transport {n_out r n_in : Nat} {s2 t1 : Int}
    (ht1 : IntLt 0 t1)
    {A1 B1 A2 B2 R1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) (matScale t1 matId))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId)) :
    MatEqOn n_out r (matMul r B2 (platonicKey n_out L2 B1)) (matScale s2 B1) := by
  intro i hi j hj
  have hA := scaled_platonic_key_A_transport htask hL2
  have hBA : MatEqOn n_out n_in (matMul r (matMul r B2 (platonicKey n_out L2 B1)) A1)
      (matMul r (matScale s2 B1) A1) := by
    intro u hu v hv
    rw [matMul_assoc r r B2 (platonicKey n_out L2 B1) A1 u v,
        matMul_congr_right hA u hu v hv,
        matMul_scale_right r s2 B2 A2 u v,
        ← htask u hu v hv,
        matMul_scale_left r s2 B1 A1 u v]
  have hmul : matMul n_in (matMul r (matMul r B2 (platonicKey n_out L2 B1)) A1) R1 i j =
      matMul n_in (matMul r (matScale s2 B1) A1) R1 i j :=
    matMul_congr_left hBA i hi j hj
  rw [matMul_assoc r n_in (matMul r B2 (platonicKey n_out L2 B1)) A1 R1 i j,
      matMul_assoc r n_in (matScale s2 B1) A1 R1 i j,
      matMul_congr_right hR1 i hi j hj, matMul_congr_right hR1 i hi j hj,
      matMul_scale_right r t1 _ matId i j, matMul_scale_right r t1 _ matId i j,
      matMul_id_right _ i hj, matMul_id_right _ i hj] at hmul
  exact int_mul_pos_cancel_left ht1 hmul

theorem scaled_platonic_key_left_inv {n_out r n_in : Nat} {s1 s2 t1 : Int}
    (ht1 : IntLt 0 t1)
    {A1 B1 A2 B2 R1 L1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) (matScale t1 matId))
    (hL1 : MatEqOn r r (matMul n_out L1 B1) (matScale s1 matId))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId)) :
    MatEqOn r r (matMul r (platonicKey n_out L1 B2) (platonicKey n_out L2 B1))
      (matScale (s1 * s2) matId) := by
  intro i hi j hj
  have hB := scaled_platonic_key_B_transport ht1 htask hR1 hL2
  have hstep : matMul r (platonicKey n_out L1 B2) (platonicKey n_out L2 B1) i j =
      matMul n_out L1 (matMul r B2 (platonicKey n_out L2 B1)) i j :=
    matMul_assoc n_out r L1 B2 (platonicKey n_out L2 B1) i j
  rw [hstep, matMul_congr_right hB i hi j hj,
      matMul_scale_right n_out s2 L1 B1 i j,
      hL1 i hi j hj]
  unfold matScale
  rw [← int_mul_assoc_af, int_mul_comm_af s2 s1]

theorem scaled_platonic_key_right_inv {n_out r n_in : Nat} {s1 s2 t2 : Int}
    (ht2 : IntLt 0 t2)
    {A1 B1 A2 B2 R2 L1 L2 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR2 : MatEqOn r r (matMul n_in A2 R2) (matScale t2 matId))
    (hL1 : MatEqOn r r (matMul n_out L1 B1) (matScale s1 matId))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId)) :
    MatEqOn r r (matMul r (platonicKey n_out L2 B1) (platonicKey n_out L1 B2))
      (matScale (s2 * s1) matId) :=
  scaled_platonic_key_left_inv ht2 (fun i hi j hj => (htask i hi j hj).symm) hR2 hL2 hL1

theorem scaled_platonic_key_B_inv_transport {n_out r n_in : Nat} {s1 t2 : Int}
    (ht2 : IntLt 0 t2)
    {A1 B1 A2 B2 R2 L1 : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR2 : MatEqOn r r (matMul n_in A2 R2) (matScale t2 matId))
    (hL1 : MatEqOn r r (matMul n_out L1 B1) (matScale s1 matId)) :
    MatEqOn n_out r (matMul r B1 (platonicKey n_out L1 B2)) (matScale s1 B2) :=
  scaled_platonic_key_B_transport ht2 (fun i hi j hj => (htask i hi j hj).symm) hR2 hL1

theorem scaled_platonic_key_unique_from_A {n_out r n_in : Nat} {s2 t1 : Int}
    (ht1 : IntLt 0 t1)
    {A1 B1 A2 B2 R1 L2 Q : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) (matScale t1 matId))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId))
    (hQ : MatEqOn r n_in (matMul r Q A1) (matScale s2 A2)) :
    MatEqOn r r Q (platonicKey n_out L2 B1) := by
  intro i hi j hj
  have hA := scaled_platonic_key_A_transport htask hL2
  have hEqA : MatEqOn r n_in (matMul r Q A1) (matMul r (platonicKey n_out L2 B1) A1) :=
    fun u hu v hv => (hQ u hu v hv).trans (hA u hu v hv).symm
  have hmul : matMul n_in (matMul r Q A1) R1 i j =
      matMul n_in (matMul r (platonicKey n_out L2 B1) A1) R1 i j :=
    matMul_congr_left hEqA i hi j hj
  rw [matMul_assoc r n_in Q A1 R1 i j,
      matMul_assoc r n_in (platonicKey n_out L2 B1) A1 R1 i j,
      matMul_congr_right hR1 i hi j hj, matMul_congr_right hR1 i hi j hj,
      matMul_scale_right r t1 Q matId i j,
      matMul_scale_right r t1 (platonicKey n_out L2 B1) matId i j,
      matMul_id_right Q i hj, matMul_id_right (platonicKey n_out L2 B1) i hj] at hmul
  exact int_mul_pos_cancel_left ht1 hmul

theorem scaled_platonic_key_unique_from_B {n_out r n_in : Nat} {s2 t1 : Int}
    (hs2 : IntLt 0 s2) (ht1 : IntLt 0 t1)
    {A1 B1 A2 B2 R1 L2 Q : Mat}
    (htask : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) (matScale t1 matId))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId))
    (hQ : MatEqOn n_out r (matMul r B2 Q) (matScale s2 B1)) :
    MatEqOn r r Q (platonicKey n_out L2 B1) := by
  intro i hi j hj
  have hB := scaled_platonic_key_B_transport ht1 htask hR1 hL2
  have hEqB : MatEqOn n_out r (matMul r B2 Q) (matMul r B2 (platonicKey n_out L2 B1)) :=
    fun u hu v hv => (hQ u hu v hv).trans (hB u hu v hv).symm
  have hmul : matMul n_out L2 (matMul r B2 Q) i j =
      matMul n_out L2 (matMul r B2 (platonicKey n_out L2 B1)) i j :=
    matMul_congr_right hEqB i hi j hj
  rw [← matMul_assoc n_out r L2 B2 Q i j,
      ← matMul_assoc n_out r L2 B2 (platonicKey n_out L2 B1) i j,
      matMul_congr_left hL2 i hi j hj, matMul_congr_left hL2 i hi j hj,
      matMul_scale_left r s2 matId Q i j,
      matMul_scale_left r s2 matId (platonicKey n_out L2 B1) i j,
      matMul_id_left Q hi j, matMul_id_left (platonicKey n_out L2 B1) hi j] at hmul
  exact int_mul_pos_cancel_left hs2 hmul

theorem scaled_platonic_key_cocycle {n_out r n_in : Nat} {s2 s3 t1 : Int}
    (ht1 : IntLt 0 t1)
    {A1 B1 A2 B2 A3 B3 R1 L2 L3 : Mat}
    (h12 : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2))
    (h23 : MatEqOn n_out n_in (matMul r B2 A2) (matMul r B3 A3))
    (hR1 : MatEqOn r r (matMul n_in A1 R1) (matScale t1 matId))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) (matScale s2 matId))
    (hL3 : MatEqOn r r (matMul n_out L3 B3) (matScale s3 matId)) :
    MatEqOn r r (matMul r (platonicKey n_out L3 B2) (platonicKey n_out L2 B1))
      (matScale s2 (platonicKey n_out L3 B1)) := by
  have h13 : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B3 A3) :=
    fun i hi j hj => (h12 i hi j hj).trans (h23 i hi j hj)
  intro i hi j hj
  have hA12 := scaled_platonic_key_A_transport h12 hL2
  have hA23 := scaled_platonic_key_A_transport h23 hL3
  have hA13 := scaled_platonic_key_A_transport h13 hL3
  have hEqA : MatEqOn r n_in
      (matMul r (matMul r (platonicKey n_out L3 B2) (platonicKey n_out L2 B1)) A1)
      (matMul r (matScale s2 (platonicKey n_out L3 B1)) A1) := by
    intro u hu v hv
    rw [matMul_assoc r r (platonicKey n_out L3 B2) (platonicKey n_out L2 B1) A1 u v,
        matMul_congr_right hA12 u hu v hv,
        matMul_scale_right r s2 (platonicKey n_out L3 B2) A2 u v,
        hA23 u hu v hv, matMul_scale_left r s2 (platonicKey n_out L3 B1) A1 u v,
        hA13 u hu v hv]
  have hmulR : matMul n_in
      (matMul r (matMul r (platonicKey n_out L3 B2) (platonicKey n_out L2 B1)) A1) R1 i j =
      matMul n_in (matMul r (matScale s2 (platonicKey n_out L3 B1)) A1) R1 i j :=
    matMul_congr_left hEqA i hi j hj
  rw [matMul_assoc r n_in _ A1 R1 i j, matMul_assoc r n_in _ A1 R1 i j,
      matMul_congr_right hR1 i hi j hj, matMul_congr_right hR1 i hi j hj,
      matMul_scale_right r t1 _ matId i j, matMul_scale_right r t1 _ matId i j,
      matMul_id_right _ i hj, matMul_id_right _ i hj] at hmulR
  exact int_mul_pos_cancel_left ht1 hmulR

/-! ### Concrete Rank-2 Exact-Q Non-Unimodular Witness (det P = 5, matches Python Exact-Q Oracle) -/

def wA1 : Mat
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => -1
  | _, _ => 0

def wB1 : Mat
  | 0, 0 => 3 | 0, 1 => 1
  | 1, 0 => -2 | 1, 1 => 4
  | 2, 0 => 1 | 2, 1 => 2
  | _, _ => 0

-- P = [[2, 1], [-1, 2]] (det P = 5), Pinv_num = [[2, -1], [1, 2]]
def wP : Mat
  | 0, 0 => 2 | 0, 1 => 1
  | 1, 0 => -1 | 1, 1 => 2
  | _, _ => 0

def wPinvNum : Mat
  | 0, 0 => 2 | 0, 1 => -1
  | 1, 0 => 1 | 1, 1 => 2
  | _, _ => 0

def wA2 : Mat := matMul 2 wP wA1
def wB2Num : Mat := matMul 2 wB1 wPinvNum -- represents 5 * B2

theorem witness_rk2_P_inv_left (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 wPinvNum wP i j = 5 * matId i j := by
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j1 =>
          cases j1 with
          | zero => rfl
          | succ j2 => exact False.elim (Nat.not_lt_zero j2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  | succ i1 =>
      cases i1 with
      | zero =>
          cases j with
          | zero => rfl
          | succ j1 =>
              cases j1 with
              | zero => rfl
              | succ j2 => exact False.elim (Nat.not_lt_zero j2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
      | succ i2 => exact False.elim (Nat.not_lt_zero i2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

theorem witness_rk2_P_inv_right (i j : Nat) (hi : i < 2) (hj : j < 2) :
    matMul 2 wP wPinvNum i j = 5 * matId i j := by
  cases i with
  | zero =>
      cases j with
      | zero => rfl
      | succ j1 =>
          cases j1 with
          | zero => rfl
          | succ j2 => exact False.elim (Nat.not_lt_zero j2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
  | succ i1 =>
      cases i1 with
      | zero =>
          cases j with
          | zero => rfl
          | succ j1 =>
              cases j1 with
              | zero => rfl
              | succ j2 => exact False.elim (Nat.not_lt_zero j2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))
      | succ i2 => exact False.elim (Nat.not_lt_zero i2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))

theorem witness_rk2_scaled_task_eq (i j : Nat) (hi : i < 3) (hj : j < 3) :
    matMul 2 wB2Num wA2 i j = 5 * matMul 2 wB1 wA1 i j := by
  unfold wB2Num wA2
  rw [matMul_assoc 2 2 wB1 wPinvNum (matMul 2 wP wA1) i j]
  have hass : MatEqOn 2 3 (matMul 2 wPinvNum (matMul 2 wP wA1)) (matMul 2 (matMul 2 wPinvNum wP) wA1) :=
    fun u _ v _ => (matMul_assoc 2 2 wPinvNum wP wA1 u v).symm
  rw [matMul_congr_right hass i hi j hj]
  have hc : MatEqOn 2 3 (matMul 2 (matMul 2 wPinvNum wP) wA1) (matMul 2 (matScale 5 matId) wA1) :=
    matMul_congr_left (fun u hu v hv => witness_rk2_P_inv_left u v hu hv)
  rw [matMul_congr_right hc i hi j hj]
  have h3 : MatEqOn 2 3 (matMul 2 (matScale 5 matId) wA1) (matScale 5 wA1) := by
    intro u hu v _
    rw [matMul_scale_left 2 5 matId wA1 u v, matMul_id_left wA1 hu v]
    rfl
  rw [matMul_congr_right h3 i hi j hj, matMul_scale_right]

theorem witness_rk2_entry_check :
    matMul 2 wB1 wA1 0 2 = 5 ∧ matMul 2 wB2Num wA2 0 2 = 25 ∧
    matMul 2 wB1 wA1 1 2 = -8 ∧ matMul 2 wB2Num wA2 1 2 = -40 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Orthogonal Core-vs-Nuisance Gauge Decomposition & Converse Obstruction -/

def projCore (r : Nat) : Mat :=
  fun i j => if Nat.blt i r then deltaInt i j else 0

def projNuis (r : Nat) : Mat :=
  fun i j => if Nat.blt i r then 0 else deltaInt i j

def vecCore (r : Nat) (v : Vec) : Vec :=
  fun i => if Nat.blt i r then v i else 0

def vecNuis (r : Nat) (v : Vec) : Vec :=
  fun i => if Nat.blt i r then 0 else v i

def AnnihilatesNuis (r : Nat) (B : Mat) : Prop :=
  ∀ i k, r ≤ k → B i k = 0

def NuisSupported (r : Nat) (N : Mat) : Prop :=
  ∀ k j, k < r → N k j = 0

theorem projCore_add_projNuis (r i j : Nat) :
    projCore r i j + projNuis r i j = matId i j := by
  unfold projCore projNuis matId
  cases Nat.blt i r with
  | true => exact int_add_zero_af (deltaInt i j)
  | false => exact int_zero_add_af (deltaInt i j)

theorem vecCore_add_vecNuis (r : Nat) (v : Vec) (i : Nat) :
    vecCore r v i + vecNuis r v i = v i := by
  unfold vecCore vecNuis
  cases Nat.blt i r with
  | true => exact int_add_zero_af (v i)
  | false => exact int_zero_add_af (v i)

theorem projCore_idempotent {r nuis : Nat} (i j : Nat) (hi : i < r + nuis) :
    matMul (r + nuis) (projCore r) (projCore r) i j = projCore r i j := by
  unfold matMul projCore
  cases hb : Nat.blt i r with
  | false =>
      have hc : sumN (r + nuis) (fun t => (if false = true then deltaInt i t else 0) *
          (if Nat.blt t r then deltaInt t j else 0)) = sumN (r + nuis) (fun _ => 0) :=
        sumN_congr (fun t _ => by rw [if_false_eq, int_zero_mul_af])
      rw [hc, sumN_const_zero, if_false_eq]
  | true =>
      have hc : sumN (r + nuis) (fun t => (if true = true then deltaInt i t else 0) *
          (if Nat.blt t r then deltaInt t j else 0)) =
          sumN (r + nuis) (fun t => deltaInt i t * (if Nat.blt t r then deltaInt t j else 0)) :=
        sumN_congr (fun t _ => by rw [if_true_eq])
      rw [hc, sumN_delta_left hi (fun t => if Nat.blt t r then deltaInt t j else 0), hb]

theorem projNuis_idempotent {r nuis : Nat} (i j : Nat) (hi : i < r + nuis) :
    matMul (r + nuis) (projNuis r) (projNuis r) i j = projNuis r i j := by
  unfold matMul projNuis
  cases hb : Nat.blt i r with
  | true =>
      have hc : sumN (r + nuis) (fun t => (if true = true then 0 else deltaInt i t) *
          (if Nat.blt t r then 0 else deltaInt t j)) = sumN (r + nuis) (fun _ => 0) :=
        sumN_congr (fun t _ => by rw [if_true_eq, int_zero_mul_af])
      rw [hc, sumN_const_zero, if_true_eq]
  | false =>
      have hc : sumN (r + nuis) (fun t => (if false = true then 0 else deltaInt i t) *
          (if Nat.blt t r then 0 else deltaInt t j)) =
          sumN (r + nuis) (fun t => deltaInt i t * (if Nat.blt t r then 0 else deltaInt t j)) :=
        sumN_congr (fun t _ => by rw [if_false_eq])
      rw [hc, sumN_delta_left hi (fun t => if Nat.blt t r then 0 else deltaInt t j), hb]

theorem projCore_projNuis_zero {r nuis : Nat} (i j : Nat) (hi : i < r + nuis) :
    matMul (r + nuis) (projCore r) (projNuis r) i j = 0 := by
  unfold matMul projCore projNuis
  cases hb : Nat.blt i r with
  | false =>
      have hc : sumN (r + nuis) (fun t => (if false = true then deltaInt i t else 0) *
          (if Nat.blt t r then 0 else deltaInt t j)) = sumN (r + nuis) (fun _ => 0) :=
        sumN_congr (fun t _ => by rw [if_false_eq, int_zero_mul_af])
      rw [hc, sumN_const_zero]
  | true =>
      have hc : sumN (r + nuis) (fun t => (if true = true then deltaInt i t else 0) *
          (if Nat.blt t r then 0 else deltaInt t j)) =
          sumN (r + nuis) (fun t => deltaInt i t * (if Nat.blt t r then 0 else deltaInt t j)) :=
        sumN_congr (fun t _ => by rw [if_true_eq])
      rw [hc, sumN_delta_left hi (fun t => if Nat.blt t r then 0 else deltaInt t j), hb, if_true_eq]

theorem projNuis_projCore_zero {r nuis : Nat} (i j : Nat) (hi : i < r + nuis) :
    matMul (r + nuis) (projNuis r) (projCore r) i j = 0 := by
  unfold matMul projCore projNuis
  cases hb : Nat.blt i r with
  | true =>
      have hc : sumN (r + nuis) (fun t => (if true = true then 0 else deltaInt i t) *
          (if Nat.blt t r then deltaInt t j else 0)) = sumN (r + nuis) (fun _ => 0) :=
        sumN_congr (fun t _ => by rw [if_true_eq, int_zero_mul_af])
      rw [hc, sumN_const_zero]
  | false =>
      have hc : sumN (r + nuis) (fun t => (if false = true then 0 else deltaInt i t) *
          (if Nat.blt t r then deltaInt t j else 0)) =
          sumN (r + nuis) (fun t => deltaInt i t * (if Nat.blt t r then deltaInt t j else 0)) :=
        sumN_congr (fun t _ => by rw [if_false_eq])
      rw [hc, sumN_delta_left hi (fun t => if Nat.blt t r then deltaInt t j else 0), hb, if_false_eq]

theorem projCore_trans (r i j : Nat) : matTrans (projCore r) i j = projCore r i j := by
  unfold matTrans projCore
  cases hji : Nat.beq j i with
  | true =>
      have heq := nat_beq_true_eq_af hji
      rw [heq]
  | false =>
      have hne : j ≠ i := fun h => by rw [h, nat_beq_self_af] at hji; cases hji
      have hne' : i ≠ j := fun h => hne h.symm
      rw [deltaInt_ne hne, deltaInt_ne hne']
      cases Nat.blt j r <;> cases Nat.blt i r <;> rfl

theorem projNuis_trans (r i j : Nat) : matTrans (projNuis r) i j = projNuis r i j := by
  unfold matTrans projNuis
  cases hji : Nat.beq j i with
  | true =>
      have heq := nat_beq_true_eq_af hji
      rw [heq]
  | false =>
      have hne : j ≠ i := fun h => by rw [h, nat_beq_self_af] at hji; cases hji
      have hne' : i ≠ j := fun h => hne h.symm
      rw [deltaInt_ne hne, deltaInt_ne hne']
      cases Nat.blt j r <;> cases Nat.blt i r <;> rfl

theorem vecDot_core_nuis_zero (d r : Nat) (u v : Vec) :
    vecDot d (vecCore r u) (vecNuis r v) = 0 := by
  unfold vecDot vecCore vecNuis
  have hc : sumN d (fun i => (if Nat.blt i r then u i else 0) * (if Nat.blt i r then 0 else v i)) =
      sumN d (fun _ => 0) := by
    apply sumN_congr
    intro i _
    cases Nat.blt i r with
    | true => exact int_mul_zero_af (u i)
    | false => exact int_zero_mul_af (v i)
  rw [hc, sumN_const_zero]

theorem vecDot_core_add_nuis (d r : Nat) (u v : Vec) :
    vecDot d u v = vecDot d (vecCore r u) (vecCore r v) + vecDot d (vecNuis r u) (vecNuis r v) := by
  have hu : vecDot d u v =
      vecDot d (fun i => vecCore r u i + vecNuis r u i) (fun i => vecCore r v i + vecNuis r v i) := by
    unfold vecDot
    apply sumN_congr
    intro i _
    change u i * v i = (vecCore r u i + vecNuis r u i) * (vecCore r v i + vecNuis r v i)
    rw [vecCore_add_vecNuis, vecCore_add_vecNuis]
  rw [hu, vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_core_nuis_zero, int_add_zero_af,
      vecDot_comm d (vecNuis r u) (vecCore r v), vecDot_core_nuis_zero, int_zero_add_af]

theorem vecNormSq_pythagorean_core_nuis (d r : Nat) (v : Vec) :
    vecNormSq d v = vecNormSq d (vecCore r v) + vecNormSq d (vecNuis r v) :=
  vecDot_core_add_nuis d r v v

theorem task_equals_core_restriction (r nuis : Nat) {B : Mat} (hB : AnnihilatesNuis r B)
    (A : Mat) (i j : Nat) :
    matMul (r + nuis) B A i j = matMul r B A i j := by
  unfold matMul
  rw [sumN_split r nuis]
  have hzero : sumN nuis (fun t => B i (r + t) * A (r + t) j) = 0 := by
    have hc : sumN nuis (fun t => B i (r + t) * A (r + t) j) = sumN nuis (fun _ => 0) := by
      apply sumN_congr
      intro t _
      rw [hB i (r + t) (Nat.le_add_right r t), int_zero_mul_af]
    rw [hc, sumN_const_zero]
  rw [hzero, int_add_zero_af]

theorem task_invariance_under_nuisance (r nuis : Nat) {B N : Mat}
    (hB : AnnihilatesNuis r B) (hN : NuisSupported r N) (A : Mat) (i j : Nat) :
    matMul (r + nuis) B (matAdd A N) i j = matMul (r + nuis) B A i j := by
  rw [task_equals_core_restriction r nuis hB (matAdd A N) i j,
      task_equals_core_restriction r nuis hB A i j]
  unfold matMul matAdd
  apply sumN_congr
  intro t ht
  rw [hN t j ht, int_add_zero_af]

theorem task_nuisance_product_zero (r nuis : Nat) {B N : Mat}
    (hB : AnnihilatesNuis r B) (hN : NuisSupported r N) (i j : Nat) :
    matMul (r + nuis) B N i j = 0 := by
  rw [task_equals_core_restriction r nuis hB N i j]
  unfold matMul
  have hc : sumN r (fun t => B i t * N t j) = sumN r (fun _ => 0) := by
    apply sumN_congr
    intro t ht
    rw [hN t j ht, int_mul_zero_af]
  rw [hc, sumN_const_zero]

theorem core_key_invariant_under_nuisance {n_out r nuis n_in : Nat}
    {A1 B1 A2 B2 N1 N2 L2 : Mat}
    (hB1 : AnnihilatesNuis r B1) (hB2 : AnnihilatesNuis r B2)
    (hN1 : NuisSupported r N1) (hN2 : NuisSupported r N2)
    (htask : MatEqOn n_out n_in (matMul (r + nuis) B1 (matAdd A1 N1))
      (matMul (r + nuis) B2 (matAdd A2 N2)))
    (hL2 : MatEqOn r r (matMul n_out L2 B2) matId) :
    MatEqOn r n_in (matMul r (platonicKey n_out L2 B1) (matAdd A1 N1)) (matAdd A2 N2) := by
  have htCore : MatEqOn n_out n_in (matMul r B1 A1) (matMul r B2 A2) := by
    intro i hi j hj
    have h := htask i hi j hj
    rw [task_invariance_under_nuisance r nuis hB1 hN1 A1 i j,
        task_invariance_under_nuisance r nuis hB2 hN2 A2 i j,
        task_equals_core_restriction r nuis hB1 A1 i j,
        task_equals_core_restriction r nuis hB2 A2 i j] at h
    exact h
  have hkey := platonic_key_A_transport htCore hL2
  intro i hi j hj
  have h1 : matMul r (platonicKey n_out L2 B1) (matAdd A1 N1) i j =
      matMul r (platonicKey n_out L2 B1) A1 i j := by
    unfold matMul matAdd
    apply sumN_congr
    intro t ht
    rw [hN1 t j ht, int_add_zero_af]
  rw [h1, hkey i hi j hj]
  unfold matAdd
  rw [hN2 i j hi, int_add_zero_af]

theorem centered_cancels_constant_sink (h mu c : Vec) (i : Nat) :
    (h i + c i) - (mu i + c i) = h i - mu i := by
  rw [int_sub_eq_add_neg_af, int_neg_add_af,
      int_add_assoc_af (h i) (c i) (-mu i + -c i),
      int_add_comm_af (-mu i) (-c i),
      ← int_add_assoc_af (c i) (-c i) (-mu i),
      int_add_right_neg_af (c i), int_zero_add_af, ← int_sub_eq_add_neg_af]

theorem centered_dot_cancels_constant_sink (d : Nat) (h1 mu1 c1 h2 mu2 c2 : Vec) :
    vecDot d (fun i => (h1 i + c1 i) - (mu1 i + c1 i))
             (fun i => (h2 i + c2 i) - (mu2 i + c2 i)) =
    vecDot d (fun i => h1 i - mu1 i) (fun i => h2 i - mu2 i) := by
  unfold vecDot
  apply sumN_congr
  intro i _
  change ((h1 i + c1 i) - (mu1 i + c1 i)) * ((h2 i + c2 i) - (mu2 i + c2 i)) =
         (h1 i - mu1 i) * (h2 i - mu2 i)
  rw [centered_cancels_constant_sink, centered_cancels_constant_sink]

/-! ### Constructive Alignment-Failure Converse Obstruction Witnesses (`d = 4, r = 2, nuis = 2`) -/

def obsB : Mat
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 0
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
  | _, _ => 0

def obsA1 (nVal : Int) : Mat
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 0 | 1, 1 => 1
  | 2, 0 => nVal | 2, 1 => 0
  | 3, 0 => 0 | 3, 1 => nVal
  | _, _ => 0

def obsA2 (nVal : Int) : Mat
  | 0, 0 => 1 | 0, 1 => 0
  | 1, 0 => 0 | 1, 1 => 1
  | 2, 0 => -nVal | 2, 1 => 0
  | 3, 0 => 0 | 3, 1 => -nVal
  | _, _ => 0

def obsX : Vec
  | 0 => 1
  | 1 => 1
  | _ => 0

theorem obsB_annihilates_nuis : AnnihilatesNuis 2 obsB := by
  intro i k hk
  cases i with
  | zero =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero 1 hk)
      | succ k1 =>
          cases k1 with
          | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ hk))
          | succ k2 =>
              cases k2 with
              | zero => rfl
              | succ k3 => cases k3 <;> rfl
  | succ i1 =>
      cases i1 with
      | zero =>
          cases k with
          | zero => exact False.elim (Nat.not_lt_zero 1 hk)
          | succ k1 =>
              cases k1 with
              | zero => exact False.elim (Nat.not_lt_zero 0 (Nat.le_of_succ_le_succ hk))
              | succ k2 =>
                  cases k2 with
                  | zero => rfl
                  | succ k3 => cases k3 <;> rfl
      | succ _ => rfl

theorem obs_same_task (nVal : Int) (i j : Nat) :
    matMul 4 obsB (obsA1 nVal) i j = matMul 4 obsB (obsA2 nVal) i j := by
  rw [task_equals_core_restriction 2 2 obsB_annihilates_nuis (obsA1 nVal) i j,
      task_equals_core_restriction 2 2 obsB_annihilates_nuis (obsA2 nVal) i j]
  unfold matMul
  apply sumN_congr
  intro t ht
  cases t with
  | zero => cases j with | zero => rfl | succ j1 => cases j1 <;> rfl
  | succ t1 =>
      cases t1 with
      | zero => cases j with | zero => rfl | succ j1 => cases j1 <;> rfl
      | succ t2 => exact False.elim (Nat.not_lt_zero t2 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ ht)))

theorem obs_zero_dot_witness :
    matMul 4 obsB (obsA1 1) 0 0 = matMul 4 obsB (obsA2 1) 0 0 ∧
    vecDot 4 (vecCore 2 (matVec 2 (obsA1 1) obsX)) (vecCore 2 (matVec 2 (obsA2 1) obsX)) = 2 ∧
    vecDot 4 (matVec 2 (obsA1 1) obsX) (matVec 2 (obsA2 1) obsX) = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem obs_neg_dot_witness :
    matMul 4 obsB (obsA1 3) 0 0 = matMul 4 obsB (obsA2 3) 0 0 ∧
    vecDot 4 (vecCore 2 (matVec 2 (obsA1 3) obsX)) (vecCore 2 (matVec 2 (obsA2 3) obsX)) = 2 ∧
    vecDot 4 (matVec 2 (obsA1 3) obsX) (matVec 2 (obsA2 3) obsX) = -16 :=
  ⟨rfl, rfl, rfl⟩

theorem obs_full_dot_formula (nVal : Int) :
    vecDot 4 (matVec 2 (obsA1 nVal) obsX) (matVec 2 (obsA2 nVal) obsX) = 2 - 2 * (nVal * nVal) := by
  have hv10 : matVec 2 (obsA1 nVal) obsX 0 = 1 := rfl
  have hv11 : matVec 2 (obsA1 nVal) obsX 1 = 1 := rfl
  have hv12 : matVec 2 (obsA1 nVal) obsX 2 = nVal := by
    change ((0 + nVal * 1) + 0 * 1) = nVal
    rw [int_zero_add_af, int_mul_one_af, int_zero_mul_af, int_add_zero_af]
  have hv13 : matVec 2 (obsA1 nVal) obsX 3 = nVal := by
    change ((0 + 0 * 1) + nVal * 1) = nVal
    rw [int_zero_mul_af, int_add_zero_af, int_zero_add_af, int_mul_one_af]
  have hv20 : matVec 2 (obsA2 nVal) obsX 0 = 1 := rfl
  have hv21 : matVec 2 (obsA2 nVal) obsX 1 = 1 := rfl
  have hv22 : matVec 2 (obsA2 nVal) obsX 2 = -nVal := by
    change ((0 + (-nVal) * 1) + 0 * 1) = -nVal
    rw [int_zero_add_af, int_mul_one_af, int_zero_mul_af, int_add_zero_af]
  have hv23 : matVec 2 (obsA2 nVal) obsX 3 = -nVal := by
    change ((0 + 0 * 1) + (-nVal) * 1) = -nVal
    rw [int_zero_mul_af, int_add_zero_af, int_zero_add_af, int_mul_one_af]
  change ((((0 + matVec 2 (obsA1 nVal) obsX 0 * matVec 2 (obsA2 nVal) obsX 0) +
            matVec 2 (obsA1 nVal) obsX 1 * matVec 2 (obsA2 nVal) obsX 1) +
            matVec 2 (obsA1 nVal) obsX 2 * matVec 2 (obsA2 nVal) obsX 2) +
            matVec 2 (obsA1 nVal) obsX 3 * matVec 2 (obsA2 nVal) obsX 3) = 2 - 2 * (nVal * nVal)
  rw [hv10, hv11, hv12, hv13, hv20, hv21, hv22, hv23, int_mul_neg_af]
  have h12 : ((0 + (1 : Int) * 1) + 1 * 1) = 2 := rfl
  have h2m : -(nVal * nVal) + -(nVal * nVal) = -(2 * (nVal * nVal)) := by
    rw [← int_neg_add_af]
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2, int_add_mul_af, int_one_mul_af]
  rw [h12, int_add_assoc_af 2 (-(nVal * nVal)) (-(nVal * nVal)), h2m,
      ← int_sub_eq_add_neg_af]

theorem obs_unbounded_negative_dot (M : Nat) :
    ∃ nVal : Int,
      (∀ i j, matMul 4 obsB (obsA1 nVal) i j = matMul 4 obsB (obsA2 nVal) i j) ∧
      IntLt (vecDot 4 (matVec 2 (obsA1 nVal) obsX) (matVec 2 (obsA2 nVal) obsX)) (-Int.ofNat M) := by
  refine ⟨Int.ofNat (M + 2), obs_same_task (Int.ofNat (M + 2)), ?_⟩
  rw [obs_full_dot_formula]
  refine ⟨2 * (M * M) + 7 * M + 5, ?_⟩
  have hn : Int.ofNat (M + 2) * Int.ofNat (M + 2) = Int.ofNat ((M + 2) * (M + 2)) := rfl
  rw [hn]
  have h2m : (2 : Int) * Int.ofNat ((M + 2) * (M + 2)) = Int.ofNat (2 * ((M + 2) * (M + 2))) := rfl
  rw [h2m, int_sub_eq_add_neg_af]
  have hm2 : (M + 2) * (M + 2) = M * M + 4 * M + 4 := by
    rw [nat_add_mul_af M 2 (M + 2), Nat.mul_add M M 2, Nat.mul_add 2 M 2,
        Nat.mul_comm M 2, Nat.add_assoc (M * M) (2 * M) (2 * M + 4),
        ← Nat.add_assoc (2 * M) (2 * M) 4, ← nat_add_mul_af 2 2 M,
        ← Nat.add_assoc (M * M) (4 * M) 4]
  have hexp : 2 * ((M + 2) * (M + 2)) = 2 * (M * M) + 8 * M + 8 := by
    rw [hm2, Nat.mul_add, Nat.mul_add, ← nat_mul_assoc_af 2 4 M]
  have hneg : -(Int.ofNat M) = D 0 M := by
    cases M with
    | zero => rfl
    | succ _ => rfl
  have hneg2 : -(Int.ofNat (2 * ((M + 2) * (M + 2)))) = D 0 (2 * ((M + 2) * (M + 2))) := by
    rw [hexp]
    have hsucc : 2 * (M * M) + 8 * M + 8 = (2 * (M * M) + 8 * M + 7) + 1 := rfl
    rw [hsucc, d_neg_ofNat]
    rfl
  have h2d : (2 : Int) = D 2 0 := rfl
  have hkd : Int.ofNat ((2 * (M * M) + 7 * M + 5) + 1) = D ((2 * (M * M) + 7 * M + 5) + 1) 0 :=
    (d_pos _).symm
  rw [hneg, hneg2, h2d, hkd, d_add, d_add, Nat.add_zero, Nat.zero_add, Nat.add_zero]
  apply d_eq_of_cross
  rw [Nat.zero_add, Nat.add_zero, hexp]
  have h78 : 7 * M + M = 8 * M := by
    have h1 : 7 * M + 1 * M = (7 + 1) * M := (nat_add_mul_af 7 1 M).symm
    rw [Nat.one_mul] at h1
    exact h1
  rw [Nat.add_comm 2 (2 * (M * M) + 7 * M + 5 + 1),
      Nat.add_assoc (2 * (M * M) + 7 * M) 5 1,
      Nat.add_assoc (2 * (M * M) + 7 * M) 6 2,
      Nat.add_assoc (2 * (M * M) + 7 * M) 8 M,
      Nat.add_comm 8 M, ← Nat.add_assoc (2 * (M * M) + 7 * M) M 8,
      Nat.add_assoc (2 * (M * M)) (7 * M) M, h78]

def sinkU : Vec | 0 => 1 | 1 => 1 | 2 => 100 | 3 => 100 | _ => 0
def sinkV : Vec | 0 => -1 | 1 => -1 | 2 => 100 | 3 => 100 | _ => 0
def sinkMu : Vec | 0 => 0 | 1 => 0 | 2 => 100 | 3 => 100 | _ => 0

theorem obs_massive_sink_false_positive :
    vecDot 4 sinkU sinkV = 19998 ∧
    vecDot 4 (vecCore 2 sinkU) (vecCore 2 sinkV) = -2 ∧
    vecDot 4 (fun i => sinkU i - sinkMu i) (fun i => sinkV i - sinkMu i) = -2 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 6: Exact Procrustes / Scaled-Orthogonal Invariance, Had163 & PC-WSC G_dual -/

def IsScaledOrth (d : Nat) (s : Int) (Q : Mat) : Prop :=
  IntLt 0 s ∧ MatEqOn d d (matMul d (matTrans Q) Q) (matScale s matId)

theorem scaled_orth_preserves_dot {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x y : Vec) :
    vecDot d (matVec d Q x) (matVec d Q y) = s * vecDot d x y := by
  unfold vecDot matVec
  have h1 : sumN d (fun i => sumN d (fun a => Q i a * x a) * sumN d (fun b => Q i b * y b)) =
      sumN d (fun a => x a * sumN d (fun b => (matMul d (matTrans Q) Q a b) * y b)) := by
    have hstep1 : sumN d (fun i => sumN d (fun a => Q i a * x a) * sumN d (fun b => Q i b * y b)) =
        sumN d (fun i => sumN d (fun a => sumN d (fun b => (Q i a * Q i b) * (x a * y b)))) := by
      apply sumN_congr
      intro i _
      rw [← sumN_scale_right d (sumN d (fun b => Q i b * y b))]
      apply sumN_congr
      intro a _
      rw [← sumN_scale_left d (Q i a * x a)]
      apply sumN_congr
      intro b _
      rw [int_mul_assoc_af (Q i a) (x a) (Q i b * y b),
          ← int_mul_assoc_af (x a) (Q i b) (y b),
          int_mul_comm_af (x a) (Q i b),
          int_mul_assoc_af (Q i b) (x a) (y b),
          ← int_mul_assoc_af (Q i a) (Q i b) (x a * y b)]
    rw [hstep1, sumN_swap]
    apply sumN_congr
    intro a _
    rw [sumN_swap]
    rw [← sumN_scale_left]
    apply sumN_congr
    intro b _
    have hinner : sumN d (fun i => (Q i a * Q i b) * (x a * y b)) =
        x a * (matMul d (matTrans Q) Q a b * y b) := by
      rw [sumN_scale_right]
      unfold matMul matTrans
      rw [int_mul_comm_af (sumN d (fun i => Q i a * Q i b)) (x a * y b),
          int_mul_assoc_af (x a) (y b),
          int_mul_comm_af (y b)]
    exact hinner
  rw [h1]
  have h2 : sumN d (fun a => x a * sumN d (fun b => matMul d (matTrans Q) Q a b * y b)) =
      sumN d (fun a => x a * (s * y a)) := by
    apply sumN_congr
    intro a ha
    apply congrArg (fun t => x a * t)
    have hsub : sumN d (fun b => matMul d (matTrans Q) Q a b * y b) =
        sumN d (fun b => s * (deltaInt a b * y b)) := by
      apply sumN_congr
      intro b hb
      rw [hQ.2 a ha b hb]
      unfold matScale matId
      rw [int_mul_assoc_af]
    rw [hsub, sumN_scale_left, sumN_delta_left ha y]
  rw [h2]
  rw [← sumN_scale_left]
  apply sumN_congr
  intro a _
  rw [← int_mul_assoc_af, int_mul_comm_af (x a) s, int_mul_assoc_af]

theorem scaled_orth_preserves_normSq {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x : Vec) :
    vecNormSq d (matVec d Q x) = s * vecNormSq d x :=
  scaled_orth_preserves_dot hQ x x

theorem scaled_orth_preserves_frobSq {d n : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (A : Mat) :
    frobSq d n (matMul d Q A) = s * frobSq d n A := by
  unfold frobSq
  rw [sumN_swap d n, sumN_swap d n, ← sumN_scale_left]
  apply sumN_congr
  intro j _
  exact scaled_orth_preserves_normSq hQ (fun i => A i j)

theorem scaled_orth_preserves_centered_dot {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x muX y muY : Vec) :
    vecDot d (fun i => matVec d Q x i - matVec d Q muX i)
             (fun i => matVec d Q y i - matVec d Q muY i) =
    s * vecDot d (fun i => x i - muX i) (fun i => y i - muY i) := by
  have hlin : ∀ u v : Vec, ∀ i : Nat,
      matVec d Q u i - matVec d Q v i = matVec d Q (fun t => u t - v t) i := by
    intro u v i
    unfold matVec
    rw [← sumN_sub]
    exact sumN_congr (fun t _ => (int_mul_sub_af (Q i t) (u t) (v t)).symm)
  have hc : vecDot d (fun i => matVec d Q x i - matVec d Q muX i)
                     (fun i => matVec d Q y i - matVec d Q muY i) =
      vecDot d (matVec d Q (fun t => x t - muX t)) (matVec d Q (fun t => y t - muY t)) := by
    unfold vecDot
    apply sumN_congr
    intro i _
    change (matVec d Q x i - matVec d Q muX i) * (matVec d Q y i - matVec d Q muY i) =
           matVec d Q (fun t => x t - muX t) i * matVec d Q (fun t => y t - muY t) i
    rw [hlin x muX i, hlin y muY i]
  rw [hc, scaled_orth_preserves_dot hQ]

theorem scaled_orth_preserves_cosSq_ratio {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x y : Vec) :
    (vecDot d (matVec d Q x) (matVec d Q y) * vecDot d (matVec d Q x) (matVec d Q y)) *
      (vecNormSq d x * vecNormSq d y) =
    (vecDot d x y * vecDot d x y) *
      (vecNormSq d (matVec d Q x) * vecNormSq d (matVec d Q y)) := by
  rw [scaled_orth_preserves_dot hQ x y,
      scaled_orth_preserves_normSq hQ x,
      scaled_orth_preserves_normSq hQ y]
  have halg : ∀ Dxy Nx Ny : Int,
      ((s * Dxy) * (s * Dxy)) * (Nx * Ny) = (Dxy * Dxy) * ((s * Nx) * (s * Ny)) := by
    intro Dxy Nx Ny
    rw [int_mul_assoc_af s Dxy (s * Dxy), ← int_mul_assoc_af Dxy s Dxy,
        int_mul_comm_af Dxy s, int_mul_assoc_af s Dxy Dxy, ← int_mul_assoc_af s s (Dxy * Dxy)]
    rw [int_mul_assoc_af s Nx (s * Ny), ← int_mul_assoc_af Nx s Ny,
        int_mul_comm_af Nx s, int_mul_assoc_af s Nx Ny, ← int_mul_assoc_af s s (Nx * Ny)]
    rw [int_mul_assoc_af (s * s) (Dxy * Dxy) (Nx * Ny),
        int_mul_comm_af (s * s) ((Dxy * Dxy) * (Nx * Ny)),
        int_mul_assoc_af (Dxy * Dxy) (Nx * Ny) (s * s),
        int_mul_comm_af (Nx * Ny) (s * s)]
  exact halg (vecDot d x y) (vecNormSq d x) (vecNormSq d y)

theorem scaled_orth_key_conjugation {r n_in : Nat} {s1 : Int} {Q1 Q2 P A1 A2 : Mat}
    (hQ1 : IsScaledOrth r s1 Q1)
    (hKey : MatEqOn r n_in (matMul r P A1) A2) :
    MatEqOn r n_in
      (matMul r (matMul r (matMul r Q2 P) (matTrans Q1)) (matMul r Q1 A1))
      (matScale s1 (matMul r Q2 A2)) := by
  intro i hi j hj
  rw [matMul_assoc r r (matMul r Q2 P) (matTrans Q1) (matMul r Q1 A1) i j]
  have hass : MatEqOn r n_in (matMul r (matTrans Q1) (matMul r Q1 A1))
      (matMul r (matMul r (matTrans Q1) Q1) A1) :=
    fun u _ v _ => (matMul_assoc r r (matTrans Q1) Q1 A1 u v).symm
  rw [matMul_congr_right hass i hi j hj]
  have h1 : MatEqOn r n_in (matMul r (matMul r (matTrans Q1) Q1) A1) (matScale s1 A1) := by
    intro u hu v hv
    rw [matMul_congr_left hQ1.2 u hu v hv, matMul_scale_left r s1 matId A1 u v,
        matMul_id_left A1 hu v]
    rfl
  rw [matMul_congr_right h1 i hi j hj,
      matMul_scale_right r s1 (matMul r Q2 P) A1 i j,
      matMul_assoc r r Q2 P A1 i j,
      matMul_congr_right hKey i hi j hj]
  rfl

theorem scaled_orth_key_conj_left_inv {r : Nat} {s1 s2 : Int} {Q1 Q2 P Pinv : Mat}
    (hQ1R : MatEqOn r r (matMul r Q1 (matTrans Q1)) (matScale s1 matId))
    (hQ2 : IsScaledOrth r s2 Q2)
    (hInv : MatEqOn r r (matMul r Pinv P) matId) :
    MatEqOn r r
      (matMul r (matMul r (matMul r Q1 Pinv) (matTrans Q2))
                (matMul r (matMul r Q2 P) (matTrans Q1)))
      (matScale (s1 * s2) matId) := by
  intro i hi j hj
  rw [matMul_assoc r r (matMul r Q1 Pinv) (matTrans Q2) (matMul r (matMul r Q2 P) (matTrans Q1)) i j]
  have ha1 : MatEqOn r r (matMul r (matMul r Q2 P) (matTrans Q1))
      (matMul r Q2 (matMul r P (matTrans Q1))) :=
    fun u _ v _ => matMul_assoc r r Q2 P (matTrans Q1) u v
  have ha2 : MatEqOn r r (matMul r (matTrans Q2) (matMul r (matMul r Q2 P) (matTrans Q1)))
      (matMul r (matMul r (matTrans Q2) Q2) (matMul r P (matTrans Q1))) := by
    intro u hu v hv
    rw [matMul_congr_right ha1 u hu v hv, ← matMul_assoc r r (matTrans Q2) Q2 (matMul r P (matTrans Q1)) u v]
  rw [matMul_congr_right ha2 i hi j hj]
  have h1 : MatEqOn r r (matMul r (matMul r (matTrans Q2) Q2) (matMul r P (matTrans Q1)))
      (matScale s2 (matMul r P (matTrans Q1))) := by
    intro u hu v hv
    rw [matMul_congr_left hQ2.2 u hu v hv, matMul_scale_left r s2 matId _ u v,
        matMul_id_left _ hu v]
    rfl
  rw [matMul_congr_right h1 i hi j hj,
      matMul_scale_right r s2 (matMul r Q1 Pinv) (matMul r P (matTrans Q1)) i j,
      matMul_assoc r r Q1 Pinv (matMul r P (matTrans Q1)) i j]
  have ha3 : MatEqOn r r (matMul r Pinv (matMul r P (matTrans Q1)))
      (matMul r (matMul r Pinv P) (matTrans Q1)) :=
    fun u _ v _ => (matMul_assoc r r Pinv P (matTrans Q1) u v).symm
  rw [matMul_congr_right ha3 i hi j hj]
  have h2 : MatEqOn r r (matMul r (matMul r Pinv P) (matTrans Q1)) (matTrans Q1) := by
    intro u hu v hv
    rw [matMul_congr_left hInv u hu v hv, matMul_id_left (matTrans Q1) hu v]
  rw [matMul_congr_right h2 i hi j hj, hQ1R i hi j hj]
  unfold matScale
  rw [← int_mul_assoc_af, int_mul_comm_af s2 s1]

theorem scaled_orth_key_conj_right_inv {r : Nat} {s1 s2 : Int} {Q1 Q2 P Pinv : Mat}
    (hQ1 : IsScaledOrth r s1 Q1)
    (hQ2R : MatEqOn r r (matMul r Q2 (matTrans Q2)) (matScale s2 matId))
    (hInv : MatEqOn r r (matMul r P Pinv) matId) :
    MatEqOn r r
      (matMul r (matMul r (matMul r Q2 P) (matTrans Q1))
                (matMul r (matMul r Q1 Pinv) (matTrans Q2)))
      (matScale (s2 * s1) matId) :=
  scaled_orth_key_conj_left_inv hQ2R hQ1 hInv

theorem scaled_orth_residual_frobSq_scale {r n : Nat} {s1 s2 : Int} {Q1 Q2 P A1 A2 : Mat}
    (hQ1 : IsScaledOrth r s1 Q1) (hQ2 : IsScaledOrth r s2 Q2) :
    frobSq r n (matSub (matScale s1 (matMul r Q2 A2))
      (matMul r (matMul r (matMul r Q2 P) (matTrans Q1)) (matMul r Q1 A1))) =
    ((s1 * s1) * s2) * frobSq r n (matSub A2 (matMul r P A1)) := by
  have hEq : MatEqOn r n
      (matSub (matScale s1 (matMul r Q2 A2))
        (matMul r (matMul r (matMul r Q2 P) (matTrans Q1)) (matMul r Q1 A1)))
      (matScale s1 (matMul r Q2 (matSub A2 (matMul r P A1)))) := by
    intro i hi j hj
    change s1 * matMul r Q2 A2 i j -
           matMul r (matMul r (matMul r Q2 P) (matTrans Q1)) (matMul r Q1 A1) i j =
           s1 * matMul r Q2 (matSub A2 (matMul r P A1)) i j
    rw [matMul_sub_right r Q2 A2 (matMul r P A1) i j, int_mul_sub_af]
    apply congrArg (fun t => s1 * matMul r Q2 A2 i j - t)
    rw [matMul_assoc r r (matMul r Q2 P) (matTrans Q1) (matMul r Q1 A1) i j]
    have hass : MatEqOn r n (matMul r (matTrans Q1) (matMul r Q1 A1))
        (matMul r (matMul r (matTrans Q1) Q1) A1) :=
      fun u _ v _ => (matMul_assoc r r (matTrans Q1) Q1 A1 u v).symm
    rw [matMul_congr_right hass i hi j hj]
    have h1 : MatEqOn r n (matMul r (matMul r (matTrans Q1) Q1) A1) (matScale s1 A1) := by
      intro u hu v hv
      rw [matMul_congr_left hQ1.2 u hu v hv, matMul_scale_left r s1 matId A1 u v,
          matMul_id_left A1 hu v]
      rfl
    rw [matMul_congr_right h1 i hi j hj,
        matMul_scale_right r s1 (matMul r Q2 P) A1 i j,
        matMul_assoc r r Q2 P A1 i j]
  have hf : frobSq r n (matSub (matScale s1 (matMul r Q2 A2))
      (matMul r (matMul r (matMul r Q2 P) (matTrans Q1)) (matMul r Q1 A1))) =
      frobSq r n (matScale s1 (matMul r Q2 (matSub A2 (matMul r P A1)))) := by
    unfold frobSq
    apply sumN_congr
    intro i hi
    apply sumN_congr
    intro j hj
    rw [hEq i hi j hj]
  rw [hf, frobSq_scale, scaled_orth_preserves_frobSq hQ2, ← int_mul_assoc_af]

theorem scaled_orth_r2_ratio_invariance {r n : Nat} {s1 s2 : Int} {Q1 Q2 P A1 A2 Mu : Mat}
    (hQ1 : IsScaledOrth r s1 Q1) (hQ2 : IsScaledOrth r s2 Q2) :
    frobSq r n (matSub (matScale s1 (matMul r Q2 A2))
      (matMul r (matMul r (matMul r Q2 P) (matTrans Q1)) (matMul r Q1 A1))) *
      frobSq r n (matSub A2 Mu) =
    frobSq r n (matSub A2 (matMul r P A1)) *
      frobSq r n (matScale s1 (matMul r Q2 (matSub A2 Mu))) := by
  rw [scaled_orth_residual_frobSq_scale hQ1 hQ2,
      frobSq_scale, scaled_orth_preserves_frobSq hQ2,
      ← int_mul_assoc_af (s1 * s1) s2 (frobSq r n (matSub A2 Mu))]
  have halg : ∀ k u v : Int, (k * u) * v = u * (k * v) := by
    intro k u v
    rw [int_mul_comm_af k u, int_mul_assoc_af u k v]
  exact halg ((s1 * s1) * s2) (frobSq r n (matSub A2 (matMul r P A1))) (frobSq r n (matSub A2 Mu))

/-! ### Exact Sloane Hall Class-III `Had163` (`16 x 16`) Orthogonality & Outlier Dispersion -/

def had163Mask : Nat → Nat
  | 0  => 0x0000 | 1  => 0xAAAA | 2  => 0xCCCC | 3  => 0x6666
  | 4  => 0xF0F0 | 5  => 0x5A5A | 6  => 0x3C3C | 7  => 0x9696
  | 8  => 0xFF00 | 9  => 0x17E8 | 10 => 0x8B74 | 11 => 0x639C
  | 12 => 0x2DD2 | 13 => 0xC53A | 14 => 0x59A6 | 15 => 0xB14E
  | _  => 0

def had163Bit (i j : Nat) : Bool :=
  match i with
  | 0 => match j with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | 7 => false | 8 => false | 9 => false | 10 => false | 11 => false | 12 => false | 13 => false | 14 => false | 15 => false | _ => false
  | 1 => match j with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => false | 5 => true | 6 => false | 7 => true | 8 => false | 9 => true | 10 => false | 11 => true | 12 => false | 13 => true | 14 => false | 15 => true | _ => false
  | 2 => match j with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | 6 => true | 7 => true | 8 => false | 9 => false | 10 => true | 11 => true | 12 => false | 13 => false | 14 => true | 15 => true | _ => false
  | 3 => match j with | 0 => false | 1 => true | 2 => true | 3 => false | 4 => false | 5 => true | 6 => true | 7 => false | 8 => false | 9 => true | 10 => true | 11 => false | 12 => false | 13 => true | 14 => true | 15 => false | _ => false
  | 4 => match j with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => true | 6 => true | 7 => true | 8 => false | 9 => false | 10 => false | 11 => false | 12 => true | 13 => true | 14 => true | 15 => true | _ => false
  | 5 => match j with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => true | 5 => false | 6 => true | 7 => false | 8 => false | 9 => true | 10 => false | 11 => true | 12 => true | 13 => false | 14 => true | 15 => false | _ => false
  | 6 => match j with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => true | 5 => true | 6 => false | 7 => false | 8 => false | 9 => false | 10 => true | 11 => true | 12 => true | 13 => true | 14 => false | 15 => false | _ => false
  | 7 => match j with | 0 => false | 1 => true | 2 => true | 3 => false | 4 => true | 5 => false | 6 => false | 7 => true | 8 => false | 9 => true | 10 => true | 11 => false | 12 => true | 13 => false | 14 => false | 15 => true | _ => false
  | 8 => match j with | 0 => false | 1 => false | 2 => false | 3 => false | 4 => false | 5 => false | 6 => false | 7 => false | 8 => true | 9 => true | 10 => true | 11 => true | 12 => true | 13 => true | 14 => true | 15 => true | _ => false
  | 9 => match j with | 0 => false | 1 => false | 2 => false | 3 => true | 4 => false | 5 => true | 6 => true | 7 => true | 8 => true | 9 => true | 10 => true | 11 => false | 12 => true | 13 => false | 14 => false | 15 => false | _ => false
  | 10 => match j with | 0 => false | 1 => false | 2 => true | 3 => false | 4 => true | 5 => true | 6 => true | 7 => false | 8 => true | 9 => true | 10 => false | 11 => true | 12 => false | 13 => false | 14 => false | 15 => true | _ => false
  | 11 => match j with | 0 => false | 1 => false | 2 => true | 3 => true | 4 => true | 5 => false | 6 => false | 7 => true | 8 => true | 9 => true | 10 => false | 11 => false | 12 => false | 13 => true | 14 => true | 15 => false | _ => false
  | 12 => match j with | 0 => false | 1 => true | 2 => false | 3 => false | 4 => true | 5 => false | 6 => true | 7 => true | 8 => true | 9 => false | 10 => true | 11 => true | 12 => false | 13 => true | 14 => false | 15 => false | _ => false
  | 13 => match j with | 0 => false | 1 => true | 2 => false | 3 => true | 4 => true | 5 => true | 6 => false | 7 => false | 8 => true | 9 => false | 10 => true | 11 => false | 12 => false | 13 => false | 14 => true | 15 => true | _ => false
  | 14 => match j with | 0 => false | 1 => true | 2 => true | 3 => false | 4 => false | 5 => true | 6 => false | 7 => true | 8 => true | 9 => false | 10 => false | 11 => true | 12 => true | 13 => false | 14 => true | 15 => false | _ => false
  | 15 => match j with | 0 => false | 1 => true | 2 => true | 3 => true | 4 => false | 5 => false | 6 => true | 7 => false | 8 => true | 9 => false | 10 => false | 11 => false | 12 => true | 13 => true | 14 => false | 15 => true | _ => false
  | _ => false

def had163Mat : Mat :=
  fun i j => if had163Bit i j then -1 else 1

theorem all16_of_cases {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11)
    (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) :
    ∀ i, i < 16 → P i := by
  intro i hi
  cases i with | zero => exact h0 | succ i =>
  cases i with | zero => exact h1 | succ i =>
  cases i with | zero => exact h2 | succ i =>
  cases i with | zero => exact h3 | succ i =>
  cases i with | zero => exact h4 | succ i =>
  cases i with | zero => exact h5 | succ i =>
  cases i with | zero => exact h6 | succ i =>
  cases i with | zero => exact h7 | succ i =>
  cases i with | zero => exact h8 | succ i =>
  cases i with | zero => exact h9 | succ i =>
  cases i with | zero => exact h10 | succ i =>
  cases i with | zero => exact h11 | succ i =>
  cases i with | zero => exact h12 | succ i =>
  cases i with | zero => exact h13 | succ i =>
  cases i with | zero => exact h14 | succ i =>
  cases i with | zero => exact h15 | succ i =>
    exact False.elim (Nat.not_lt_zero i
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_succ_lt_succ hi)))))))))))))))))

theorem had163_entry_sq_one (i j : Nat) : had163Mat i j * had163Mat i j = 1 := by
  unfold had163Mat
  cases had163Bit i j with
  | true => rfl
  | false => rfl

theorem had163_gram_eq_16I :
    MatEqOn 16 16 (matMul 16 had163Mat (matTrans had163Mat)) (matScale 16 matId) :=
  all16_of_cases
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem had163_trans_gram_eq_16I :
    MatEqOn 16 16 (matMul 16 (matTrans had163Mat) had163Mat) (matScale 16 matId) :=
  all16_of_cases
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (all16_of_cases rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem had163_is_scaled_orth : IsScaledOrth 16 16 had163Mat :=
  ⟨⟨15, rfl⟩, had163_trans_gram_eq_16I⟩

theorem had163_non_symmetric : had163Mat 9 1 ≠ had163Mat 1 9 := by
  intro h
  cases h

theorem had163_preserves_dot (x y : Vec) :
    vecDot 16 (matVec 16 had163Mat x) (matVec 16 had163Mat y) = 16 * vecDot 16 x y :=
  scaled_orth_preserves_dot had163_is_scaled_orth x y

theorem had163_parseval (x : Vec) :
    vecNormSq 16 (matVec 16 had163Mat x) = 16 * vecNormSq 16 x :=
  scaled_orth_preserves_normSq had163_is_scaled_orth x

theorem had163_preserves_frobSq (n : Nat) (A : Mat) :
    frobSq 16 n (matMul 16 had163Mat A) = 16 * frobSq 16 n A :=
  scaled_orth_preserves_frobSq had163_is_scaled_orth A

theorem had163_preserves_centered_dot (x muX y muY : Vec) :
    vecDot 16 (fun i => matVec 16 had163Mat x i - matVec 16 had163Mat muX i)
              (fun i => matVec 16 had163Mat y i - matVec 16 had163Mat muY i) =
    16 * vecDot 16 (fun i => x i - muX i) (fun i => y i - muY i) :=
  scaled_orth_preserves_centered_dot had163_is_scaled_orth x muX y muY

theorem had163_preserves_cosSq_ratio (x y : Vec) :
    (vecDot 16 (matVec 16 had163Mat x) (matVec 16 had163Mat y) *
     vecDot 16 (matVec 16 had163Mat x) (matVec 16 had163Mat y)) *
      (vecNormSq 16 x * vecNormSq 16 y) =
    (vecDot 16 x y * vecDot 16 x y) *
      (vecNormSq 16 (matVec 16 had163Mat x) * vecNormSq 16 (matVec 16 had163Mat y)) :=
  scaled_orth_preserves_cosSq_ratio had163_is_scaled_orth x y

theorem had163_platonic_key_conjugation {n_in : Nat} {P A1 A2 : Mat}
    (hKey : MatEqOn 16 n_in (matMul 16 P A1) A2) :
    MatEqOn 16 n_in
      (matMul 16 (matMul 16 (matMul 16 had163Mat P) (matTrans had163Mat)) (matMul 16 had163Mat A1))
      (matScale 16 (matMul 16 had163Mat A2)) :=
  scaled_orth_key_conjugation had163_is_scaled_orth hKey

theorem had163_platonic_key_conj_inv {P Pinv : Mat}
    (hInv : MatEqOn 16 16 (matMul 16 Pinv P) matId) :
    MatEqOn 16 16
      (matMul 16 (matMul 16 (matMul 16 had163Mat Pinv) (matTrans had163Mat))
                 (matMul 16 (matMul 16 had163Mat P) (matTrans had163Mat)))
      (matScale 256 matId) :=
  scaled_orth_key_conj_left_inv had163_gram_eq_16I had163_is_scaled_orth hInv

theorem had163_r2_ratio_invariance (n : Nat) (P A1 A2 Mu : Mat) :
    frobSq 16 n (matSub (matScale 16 (matMul 16 had163Mat A2))
      (matMul 16 (matMul 16 (matMul 16 had163Mat P) (matTrans had163Mat))
        (matMul 16 had163Mat A1))) *
      frobSq 16 n (matSub A2 Mu) =
    frobSq 16 n (matSub A2 (matMul 16 P A1)) *
      frobSq 16 n (matScale 16 (matMul 16 had163Mat (matSub A2 Mu))) :=
  scaled_orth_r2_ratio_invariance had163_is_scaled_orth had163_is_scaled_orth

/-! ### 1-Sparse & 3-Sparse ("v10d") Massive-Activation Outlier Dispersion under Had163 -/

def spikeVec (k : Nat) (c : Int) : Vec :=
  fun i => if Nat.beq i k then c else 0

theorem spikeVec_normSq {k : Nat} (hk : k < 16) (c : Int) :
    vecNormSq 16 (spikeVec k c) = c * c := by
  unfold vecNormSq vecDot spikeVec
  have hc : sumN 16 (fun i => (if Nat.beq i k then c else 0) * (if Nat.beq i k then c else 0)) =
      sumN 16 (fun i => deltaInt k i * (c * c)) := by
    apply sumN_congr
    intro i _
    unfold deltaInt
    rw [nat_beq_comm_af k i]
    cases Nat.beq i k with
    | true => rw [if_true_eq, if_true_eq, int_one_mul_af]
    | false => rw [if_false_eq, if_false_eq, int_zero_mul_af, int_zero_mul_af]
  rw [hc, sumN_delta_left hk]

theorem had163_spike_entry {k : Nat} (hk : k < 16) (c : Int) (i : Nat) :
    matVec 16 had163Mat (spikeVec k c) i = had163Mat i k * c := by
  unfold matVec spikeVec
  have hc : sumN 16 (fun t => had163Mat i t * (if Nat.beq t k then c else 0)) =
      sumN 16 (fun t => deltaInt k t * (had163Mat i t * c)) := by
    apply sumN_congr
    intro t _
    unfold deltaInt
    rw [nat_beq_comm_af k t]
    cases Nat.beq t k with
    | true => rw [if_true_eq, if_true_eq, int_one_mul_af]
    | false => rw [if_false_eq, if_false_eq, int_mul_zero_af, int_zero_mul_af]
  rw [hc, sumN_delta_left hk]

theorem had163_spike_coord_sq {k : Nat} (hk : k < 16) (c : Int) (i : Nat) :
    matVec 16 had163Mat (spikeVec k c) i * matVec 16 had163Mat (spikeVec k c) i = c * c := by
  rw [had163_spike_entry hk c i,
      int_mul_assoc_af (had163Mat i k) c (had163Mat i k * c),
      ← int_mul_assoc_af c (had163Mat i k) c, int_mul_comm_af c (had163Mat i k),
      int_mul_assoc_af (had163Mat i k) c c, ← int_mul_assoc_af (had163Mat i k) (had163Mat i k) (c * c),
      had163_entry_sq_one i k, int_one_mul_af]

theorem had163_spike_l2_sq {k : Nat} (hk : k < 16) (c : Int) :
    vecNormSq 16 (matVec 16 had163Mat (spikeVec k c)) = 16 * (c * c) := by
  rw [had163_parseval, spikeVec_normSq hk c]

theorem had163_spike_concentration_drop_16x {k : Nat} (hk : k < 16) (c : Int) (i : Nat) :
    16 * (matVec 16 had163Mat (spikeVec k c) i * matVec 16 had163Mat (spikeVec k c) i) =
    vecNormSq 16 (matVec 16 had163Mat (spikeVec k c)) := by
  rw [had163_spike_coord_sq hk c i, had163_spike_l2_sq hk c]

theorem had163_spike_top3_energy_share {k : Nat} (hk : k < 16) (c : Int) (i0 i1 i2 : Nat) :
    16 * ((matVec 16 had163Mat (spikeVec k c) i0 * matVec 16 had163Mat (spikeVec k c) i0) +
          (matVec 16 had163Mat (spikeVec k c) i1 * matVec 16 had163Mat (spikeVec k c) i1) +
          (matVec 16 had163Mat (spikeVec k c) i2 * matVec 16 had163Mat (spikeVec k c) i2)) =
    3 * vecNormSq 16 (matVec 16 had163Mat (spikeVec k c)) := by
  rw [had163_spike_coord_sq hk c i0, had163_spike_coord_sq hk c i1,
      had163_spike_coord_sq hk c i2, had163_spike_l2_sq hk c]
  have h3 : c * c + c * c + c * c = 3 * (c * c) := by
    have h111 : (3 : Int) = 1 + 1 + 1 := rfl
    rw [h111, int_add_mul_af, int_add_mul_af, int_one_mul_af]
  rw [h3, ← int_mul_assoc_af 16 3 (c * c), ← int_mul_assoc_af 3 16 (c * c), int_mul_comm_af 16 3]

def spike3Vec (k0 k1 k2 : Nat) (c0 c1 c2 : Int) : Vec :=
  fun t => spikeVec k0 c0 t + spikeVec k1 c1 t + spikeVec k2 c2 t

theorem had163_3sparse_entry {k0 k1 k2 : Nat} (hk0 : k0 < 16) (hk1 : k1 < 16) (hk2 : k2 < 16)
    (c0 c1 c2 : Int) (i : Nat) :
    matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2) i =
    had163Mat i k0 * c0 + had163Mat i k1 * c1 + had163Mat i k2 * c2 := by
  unfold matVec spike3Vec
  have hc : sumN 16 (fun t => had163Mat i t * (spikeVec k0 c0 t + spikeVec k1 c1 t + spikeVec k2 c2 t)) =
      sumN 16 (fun t => (had163Mat i t * spikeVec k0 c0 t + had163Mat i t * spikeVec k1 c1 t) +
        had163Mat i t * spikeVec k2 c2 t) := by
    apply sumN_congr
    intro t _
    rw [int_mul_add_af, int_mul_add_af]
  rw [hc, sumN_add, sumN_add]
  exact congrArg (fun t => t + matVec 16 had163Mat (spikeVec k2 c2) i)
    (congrArg (fun u => u + matVec 16 had163Mat (spikeVec k1 c1) i) (had163_spike_entry hk0 c0 i)
      |>.trans (congrArg (fun v => had163Mat i k0 * c0 + v) (had163_spike_entry hk1 c1 i)))
    |>.trans (congrArg (fun w => had163Mat i k0 * c0 + had163Mat i k1 * c1 + w) (had163_spike_entry hk2 c2 i))

theorem had163_3sparse_coord_sq_bound {k0 k1 k2 : Nat}
    (hk0 : k0 < 16) (hk1 : k1 < 16) (hk2 : k2 < 16)
    (c0 c1 c2 : Int) (i : Nat) :
    IntLe
      (matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2) i *
       matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2) i)
      (3 * (c0 * c0 + c1 * c1 + c2 * c2)) := by
  rw [had163_3sparse_entry hk0 hk1 hk2 c0 c1 c2 i]
  have hcs := int_three_sq_cauchy_schwarz
    (had163Mat i k0 * c0) (had163Mat i k1 * c1) (had163Mat i k2 * c2)
  have hsq : ∀ k : Nat, ∀ c : Int, (had163Mat i k * c) * (had163Mat i k * c) = c * c := by
    intro k c
    rw [int_mul_assoc_af (had163Mat i k) c (had163Mat i k * c),
        ← int_mul_assoc_af c (had163Mat i k) c, int_mul_comm_af c (had163Mat i k),
        int_mul_assoc_af (had163Mat i k) c c, ← int_mul_assoc_af (had163Mat i k) (had163Mat i k) (c * c),
        had163_entry_sq_one i k, int_one_mul_af]
  rw [hsq k0 c0, hsq k1 c1, hsq k2 c2] at hcs
  exact hcs

theorem spikeVec_dot_zero_of_ne {k0 k1 : Nat} (hne : k0 ≠ k1) (c0 c1 : Int) :
    vecDot 16 (spikeVec k0 c0) (spikeVec k1 c1) = 0 := by
  unfold vecDot spikeVec
  have hc : sumN 16 (fun i => (if Nat.beq i k0 then c0 else 0) * (if Nat.beq i k1 then c1 else 0)) =
      sumN 16 (fun _ => 0) := by
    apply sumN_congr
    intro i _
    cases hb0 : Nat.beq i k0 with
    | false => exact int_zero_mul_af _
    | true =>
        have hi0 := nat_beq_true_eq_af hb0
        rw [hi0, nat_beq_false_of_ne_af hne]
        exact int_mul_zero_af c0
  rw [hc, sumN_const_zero]

theorem had163_3sparse_l2_sq {k0 k1 k2 : Nat}
    (hk0 : k0 < 16) (hk1 : k1 < 16) (hk2 : k2 < 16)
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h12 : k1 ≠ k2)
    (c0 c1 c2 : Int) :
    vecNormSq 16 (matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2)) =
    16 * (c0 * c0 + c1 * c1 + c2 * c2) := by
  rw [had163_parseval]
  apply congrArg (fun t => 16 * t)
  unfold vecNormSq spike3Vec
  have h10 : k1 ≠ k0 := fun h => h01 h.symm
  have h20 : k2 ≠ k0 := fun h => h02 h.symm
  have h21 : k2 ≠ k1 := fun h => h12 h.symm
  rw [vecDot_add_left, vecDot_add_left,
      vecDot_add_right, vecDot_add_right, vecDot_add_right,
      vecDot_add_right, vecDot_add_right, vecDot_add_right]
  rw [spikeVec_dot_zero_of_ne h01, spikeVec_dot_zero_of_ne h02,
      spikeVec_dot_zero_of_ne h10, spikeVec_dot_zero_of_ne h12,
      spikeVec_dot_zero_of_ne h20, spikeVec_dot_zero_of_ne h21]
  rw [int_add_zero_af, int_add_zero_af, int_zero_add_af, int_add_zero_af,
      int_zero_add_af, int_zero_add_af]
  exact congrArg (fun t => t + vecNormSq 16 (spikeVec k2 c2))
    (congrArg (fun u => u + vecNormSq 16 (spikeVec k1 c1)) (spikeVec_normSq hk0 c0)
      |>.trans (congrArg (fun v => c0 * c0 + v) (spikeVec_normSq hk1 c1)))
    |>.trans (congrArg (fun w => c0 * c0 + c1 * c1 + w) (spikeVec_normSq hk2 c2))

theorem had163_3sparse_concentration_bound {k0 k1 k2 : Nat}
    (hk0 : k0 < 16) (hk1 : k1 < 16) (hk2 : k2 < 16)
    (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h12 : k1 ≠ k2)
    (c0 c1 c2 : Int) (i : Nat) :
    IntLe
      (16 * (matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2) i *
             matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2) i))
      (3 * vecNormSq 16 (matVec 16 had163Mat (spike3Vec k0 k1 k2 c0 c1 c2))) := by
  have hb := had163_3sparse_coord_sq_bound hk0 hk1 hk2 c0 c1 c2 i
  have h16 : IntLe 0 (16 : Int) := ⟨16, rfl⟩
  have hmul := intLe_mul_of_nonneg_left h16 hb
  rw [had163_3sparse_l2_sq hk0 hk1 hk2 h01 h02 h12 c0 c1 c2]
  have hcomm : 16 * (3 * (c0 * c0 + c1 * c1 + c2 * c2)) =
               3 * (16 * (c0 * c0 + c1 * c1 + c2 * c2)) := by
    rw [← int_mul_assoc_af 16 3, ← int_mul_assoc_af 3 16, int_mul_comm_af 16 3]
  rw [← hcomm]
  exact hmul

/-! ## Section 7: PC-WSC Dual-Gram (`G_dual = G_benign + lam * G_math`) PSD & Dominance -/

def gramQuadForm (d n : Nat) (X : Mat) (v : Vec) : Int :=
  sumN n (fun j => vecDot d (fun i => X i j) v * vecDot d (fun i => X i j) v)

def dualGramQuad (d nB nM : Nat) (Xb Xm : Mat) (lam : Int) (v : Vec) : Int :=
  gramQuadForm d nB Xb v + lam * gramQuadForm d nM Xm v

theorem gramQuadForm_nonneg (d n : Nat) (X : Mat) (v : Vec) :
    IntLe 0 (gramQuadForm d n X v) :=
  sumN_sq_nonneg n (fun j => vecDot d (fun i => X i j) v)

theorem dualGramQuad_nonneg (d nB nM : Nat) (Xb Xm : Mat) {lam : Int}
    (hlam : IntLe 0 lam) (v : Vec) :
    IntLe 0 (dualGramQuad d nB nM Xb Xm lam v) := by
  unfold dualGramQuad
  have h1 := gramQuadForm_nonneg d nB Xb v
  have h2 := intLe_mul_nonneg hlam (gramQuadForm_nonneg d nM Xm v)
  have h3 := intLe_add h1 h2
  rw [int_add_zero_af] at h3
  exact h3

theorem dualGramQuad_ge_benign (d nB nM : Nat) (Xb Xm : Mat) {lam : Int}
    (hlam : IntLe 0 lam) (v : Vec) :
    IntLe (gramQuadForm d nB Xb v) (dualGramQuad d nB nM Xb Xm lam v) := by
  unfold dualGramQuad
  have h2 := intLe_mul_nonneg hlam (gramQuadForm_nonneg d nM Xm v)
  have h3 := intLe_add (intLe_refl (gramQuadForm d nB Xb v)) h2
  rw [int_add_zero_af] at h3
  exact h3

theorem dualGramQuad_ge_lam_math (d nB nM : Nat) (Xb Xm : Mat) (lam : Int) (v : Vec) :
    IntLe (lam * gramQuadForm d nM Xm v) (dualGramQuad d nB nM Xb Xm lam v) := by
  unfold dualGramQuad
  have h1 := gramQuadForm_nonneg d nB Xb v
  have h3 := intLe_add h1 (intLe_refl (lam * gramQuadForm d nM Xm v))
  rw [int_zero_add_af] at h3
  exact h3

theorem dualGramQuad_monotone_lam (d nB nM : Nat) (Xb Xm : Mat) {lam1 lam2 : Int}
    (hle : IntLe lam1 lam2) (v : Vec) :
    IntLe (dualGramQuad d nB nM Xb Xm lam1 v) (dualGramQuad d nB nM Xb Xm lam2 v) := by
  unfold dualGramQuad
  have hgm := gramQuadForm_nonneg d nM Xm v
  have hmul : IntLe (lam1 * gramQuadForm d nM Xm v) (lam2 * gramQuadForm d nM Xm v) := by
    rw [int_mul_comm_af lam1, int_mul_comm_af lam2]
    exact intLe_mul_of_nonneg_left hgm hle
  exact intLe_add (intLe_refl _) hmul

theorem gramQuadForm_scaled_orth_invariance {d n : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (X : Mat) (v : Vec) :
    gramQuadForm d n (matMul d Q X) (matVec d Q v) = (s * s) * gramQuadForm d n X v := by
  unfold gramQuadForm
  rw [← sumN_scale_left]
  apply sumN_congr
  intro j _
  have hcol : vecDot d (fun i => matMul d Q X i j) (matVec d Q v) =
      s * vecDot d (fun i => X i j) v :=
    scaled_orth_preserves_dot hQ (fun i => X i j) v
  rw [hcol, int_mul_assoc_af s _ (s * _), ← int_mul_assoc_af _ s _,
      int_mul_comm_af (vecDot d (fun i => X i j) v) s,
      int_mul_assoc_af s (vecDot d (fun i => X i j) v),
      ← int_mul_assoc_af s s]

theorem dualGramQuad_scaled_orth_invariance {d nB nM : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (Xb Xm : Mat) (lam : Int) (v : Vec) :
    dualGramQuad d nB nM (matMul d Q Xb) (matMul d Q Xm) lam (matVec d Q v) =
    (s * s) * dualGramQuad d nB nM Xb Xm lam v := by
  unfold dualGramQuad
  rw [gramQuadForm_scaled_orth_invariance hQ Xb v,
      gramQuadForm_scaled_orth_invariance hQ Xm v,
      ← int_mul_assoc_af lam (s * s), int_mul_comm_af lam (s * s),
      int_mul_assoc_af (s * s) lam, ← int_mul_add_af]

theorem dualGramQuad_had163_invariance (nB nM : Nat) (Xb Xm : Mat) (lam : Int) (v : Vec) :
    dualGramQuad 16 nB nM (matMul 16 had163Mat Xb) (matMul 16 had163Mat Xm) lam
      (matVec 16 had163Mat v) =
    256 * dualGramQuad 16 nB nM Xb Xm lam v :=
  dualGramQuad_scaled_orth_invariance had163_is_scaled_orth Xb Xm lam v

theorem gramQuadForm_core_annihilates_nuis (r nuis n : Nat) {X : Mat}
    (hX : ∀ k j, r ≤ k → X k j = 0) (v : Vec) :
    gramQuadForm (r + nuis) n X v = gramQuadForm r n X v := by
  unfold gramQuadForm
  apply sumN_congr
  intro j _
  have hd : vecDot (r + nuis) (fun i => X i j) v = vecDot r (fun i => X i j) v := by
    unfold vecDot
    rw [sumN_split r nuis]
    have hz : sumN nuis (fun t => X (r + t) j * v (r + t)) = 0 := by
      have hc : sumN nuis (fun t => X (r + t) j * v (r + t)) = sumN nuis (fun _ => 0) :=
        sumN_congr (fun t _ => by rw [hX (r + t) j (Nat.le_add_right r t), int_zero_mul_af])
      rw [hc, sumN_const_zero]
    rw [hz, int_add_zero_af]
  rw [hd]

end PlatonicGaugeBridge

