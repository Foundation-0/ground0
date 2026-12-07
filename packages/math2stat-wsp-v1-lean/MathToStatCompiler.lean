/-
SPDX-License-Identifier: Apache-2.0
Exact Mathematical-Operator <-> Neural Statistical-Parameter Compiler
Pure-Init Lean 4.36.0 Formalization (Foundation-0 / ground0 ready).

Proves three non-vacuous theorem families from scratch over arbitrary dimensions
(VecT / IVec n / Mat m n) and exact rationals (RatPair, zero Quotient):
  1. Gauge-Aligned Nullspace Weight Compilation, Benign Invariance,
     Non-Conflicting Operator Preservation, Gauge Equivariance, and
     Exact Spectral Overlap Pareto Obstruction (general + constructive witness);
  2. Closed-Form Verifier-Covariance Global Optimality (Delta W* = A^(-1) B),
     exact square completion J(W* + E) = J(W*) + <E, A E>, uniqueness,
     strict monotonic verifier-margin gain, 1-step GD dominance,
     Ledoit-Wolf shrinkage PD preservation, and exact-Q RatPair lifting;
  3. Constructive Fraction-Free Statistical-Rank Identifiability Obstruction
     (for ALL m < n and ALL integer H : Mat m n, constructive nonzero kernel
     vector giving 0 calibration residual and arbitrary unseen error),
     plus Full-Rank Left-Inverse Exact Recovery (error = 0).

Zero Mathlib, packages = [], zero sorry/admit/axiom/unsafe/opaque/simp/dsimp,
zero set_option/open, 100% literal [] axioms on every public theorem,
leanchecker --fresh RC=0.
-/

namespace MathToStatCompiler

/-! ## Section 1: Axiom-Free Constructive Nat & Int Ring, Order, and Integral Domain -/

def diffNat (p n : Nat) : Int := Int.subNatNat p n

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

theorem nat_mul_eq_zero_af {a b : Nat} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | zero => exact Or.inl rfl
  | succ a =>
      cases b with
      | zero => exact Or.inr rfl
      | succ b =>
          rw [Nat.mul_succ, Nat.add_succ] at h
          cases h

theorem diffNat_pos (p : Nat) : diffNat p 0 = Int.ofNat p := by
  unfold diffNat Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem diffNat_succ_succ (p n : Nat) : diffNat (p + 1) (n + 1) = diffNat p n := by
  unfold diffNat Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub]
  cases n - p with
  | zero => rw [Nat.succ_sub_succ_eq_sub]
  | succ _ => rfl

theorem diffNat_add_add (p n k : Nat) : diffNat (p + k) (n + k) = diffNat p n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ p k, Nat.add_succ n k, diffNat_succ_succ, ih]

theorem diffNat_pos_shift (k n : Nat) : diffNat (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := diffNat_add_add k 0 n
  rw [Nat.zero_add] at h
  rw [h, diffNat_pos]

theorem diffNat_neg_shift (p k : Nat) : diffNat p (p + (k + 1)) = Int.negSucc k := by
  have h := diffNat_add_add 0 (k + 1) p
  rw [Nat.zero_add, Nat.add_comm (k + 1) p] at h
  rw [h]
  rfl

theorem diffNat_self_zero (p : Nat) : diffNat p p = 0 := by
  have h := diffNat_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

theorem diffNat_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ diffNat p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ diffNat p n = Int.negSucc k) := by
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
          exact diffNat_neg_shift p k
  | inr hle =>
      have hsub : n + (p - n) = p := nat_add_sub_of_le_af hle
      have hdk : diffNat p n = Int.ofNat (p - n) := by
        have h := diffNat_pos_shift (p - n) n
        rw [hsub] at h
        exact h
      exact Or.inl ⟨p - n, hsub.symm, hdk⟩

theorem diffNat_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : diffNat a b = diffNat c d := by
  have h1 : diffNat (a + d) (b + d) = diffNat a b := diffNat_add_add a b d
  have h2 : diffNat (c + b) (d + b) = diffNat c d := diffNat_add_add c d b
  rw [← h1, h, Nat.add_comm b d, h2]

theorem diffNat_add (a b c d : Nat) : diffNat a b + diffNat c d = diffNat (a + c) (b + d) := by
  cases diffNat_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases diffNat_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl]
          have hsum : Int.ofNat k + Int.ofNat l = diffNat (k + l) 0 := by
            rw [diffNat_pos]
            rfl
          rw [hsum]
          apply diffNat_eq_of_cross
          rw [hk, hl, Nat.add_zero, nat_add_four_swap b k d l, Nat.add_comm (k + l) (b + d)]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl]
          have hsum : Int.ofNat k + Int.negSucc l = diffNat k (l + 1) := rfl
          rw [hsum]
          apply diffNat_eq_of_cross
          rw [hk, hl]
          calc
            k + (b + (c + (l + 1))) = (b + k) + (c + (l + 1)) := by
              rw [← Nat.add_assoc k b (c + (l + 1)), Nat.add_comm k b]
            _ = (b + k + c) + (l + 1) := by
              rw [← Nat.add_assoc (b + k) c (l + 1)]
  | inr h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases diffNat_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl]
          have hsum : Int.negSucc k + Int.ofNat l = diffNat l (k + 1) := rfl
          rw [hsum]
          apply diffNat_eq_of_cross
          rw [hk, hl]
          calc
            l + (a + (k + 1) + d) = (a + (k + 1) + d) + l := Nat.add_comm _ _
            _ = (a + d + (k + 1)) + l := by
              rw [Nat.add_assoc a (k + 1) d, Nat.add_comm (k + 1) d, ← Nat.add_assoc a d (k + 1)]
            _ = (a + d + l) + (k + 1) := by
              rw [Nat.add_assoc (a + d) (k + 1) l, Nat.add_comm (k + 1) l, ← Nat.add_assoc (a + d) l (k + 1)]
            _ = a + (d + l) + (k + 1) := by
              rw [Nat.add_assoc a d l]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl]
          have hsum : Int.negSucc k + Int.negSucc l = diffNat 0 ((k + 1) + (l + 1)) := by
            have hstep : (k + 1) + (l + 1) = (k + l + 1) + 1 := by
              rw [Nat.add_assoc k 1 (l + 1), Nat.add_comm 1 (l + 1),
                  ← Nat.add_assoc k (l + 1) 1, ← Nat.add_assoc k l 1]
            rw [hstep]
            rfl
          rw [hsum]
          apply diffNat_eq_of_cross
          rw [hk, hl, Nat.zero_add, nat_add_four_swap a (k + 1) c (l + 1)]

theorem diffNat_neg (a b : Nat) : -(diffNat a b) = diffNat b a := by
  cases diffNat_decomp a b with
  | inl h =>
      rcases h with ⟨k, hk, hdk⟩
      rw [hdk]
      cases k with
      | zero =>
          rw [Nat.add_zero] at hk
          rw [hk, diffNat_self_zero]
          rfl
      | succ k =>
          rw [hk, diffNat_neg_shift b k]
          rfl
  | inr h =>
      rcases h with ⟨k, hk, hdk⟩
      rw [hdk]
      rw [hk, diffNat_pos_shift (k + 1) a]
      rfl

theorem diffNat_mul_ofNat_negSucc (k l : Nat) :
    Int.ofNat k * Int.negSucc l = diffNat 0 (k * (l + 1)) := by
  cases h : k * (l + 1) with
  | zero =>
      have h0 : Int.ofNat k * Int.negSucc l = Int.negOfNat (k * Nat.succ l) := rfl
      rw [h0, h]
      rfl
  | succ m =>
      have h0 : Int.ofNat k * Int.negSucc l = Int.negOfNat (k * Nat.succ l) := rfl
      rw [h0, h]
      rfl

theorem diffNat_mul_negSucc_ofNat (k l : Nat) :
    Int.negSucc k * Int.ofNat l = diffNat 0 ((k + 1) * l) := by
  cases h : (k + 1) * l with
  | zero =>
      have h0 : Int.negSucc k * Int.ofNat l = Int.negOfNat (Nat.succ k * l) := rfl
      rw [h0, h]
      rfl
  | succ m =>
      have h0 : Int.negSucc k * Int.ofNat l = Int.negOfNat (Nat.succ k * l) := rfl
      rw [h0, h]
      rfl

theorem diffNat_mul (a b c d : Nat) :
    diffNat a b * diffNat c d = diffNat (a * c + b * d) (a * d + b * c) := by
  cases diffNat_decomp a b with
  | inl h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases diffNat_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl]
          have hm : Int.ofNat k * Int.ofNat l = diffNat (k * l) 0 := by
            rw [diffNat_pos]
            rfl
          rw [hm]
          apply diffNat_eq_of_cross
          rw [hk, hl, Nat.add_zero]
          have h1 : (b + k) * (d + l) = (b * d + b * l) + (k * d + k * l) := by
            rw [nat_add_mul_af, Nat.mul_add b d l, Nat.mul_add k d l]
          have h2 : (b + k) * d = b * d + k * d := nat_add_mul_af b k d
          have h3 : b * (d + l) = b * d + b * l := Nat.mul_add b d l
          rw [h1, h2, h3]
          calc
            k * l + (b * d + k * d + (b * d + b * l))
                = (b * d + k * d + (b * d + b * l)) + k * l := Nat.add_comm _ _
            _ = ((b * d + b * d) + (k * d + b * l)) + k * l := by
              rw [nat_add_four_swap (b * d) (k * d) (b * d) (b * l)]
            _ = (b * d + b * d) + ((k * d + b * l) + k * l) := Nat.add_assoc _ _ _
            _ = (b * d + b * d) + ((b * l + k * d) + k * l) := by rw [Nat.add_comm (k * d) (b * l)]
            _ = (b * d + b * d) + (b * l + (k * d + k * l)) := by rw [Nat.add_assoc (b * l) (k * d) (k * l)]
            _ = (b * d + b * l) + (b * d + (k * d + k * l)) := by
              rw [nat_add_four_swap (b * d) (b * d) (b * l) (k * d + k * l)]
            _ = (b * d + b * l) + ((k * d + k * l) + b * d) := by
              rw [Nat.add_comm (b * d) (k * d + k * l)]
            _ = (b * d + b * l + (k * d + k * l)) + b * d := (Nat.add_assoc _ _ _).symm
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, diffNat_mul_ofNat_negSucc]
          apply diffNat_eq_of_cross
          rw [hk, hl, Nat.zero_add]
          have h1 : (b + k) * (c + (l + 1)) = (b * c + b * (l + 1)) + (k * c + k * (l + 1)) := by
            rw [nat_add_mul_af, Nat.mul_add b c (l + 1), Nat.mul_add k c (l + 1)]
          have h2 : (b + k) * c = b * c + k * c := nat_add_mul_af b k c
          have h3 : b * (c + (l + 1)) = b * c + b * (l + 1) := Nat.mul_add b c (l + 1)
          rw [h1, h2, h3]
          calc
            (b * c + b * (l + 1) + (k * c + k * (l + 1))) + b * c
                = ((b * c + k * c) + (b * (l + 1) + k * (l + 1))) + b * c := by
              rw [nat_add_four_swap (b * c) (b * (l + 1)) (k * c) (k * (l + 1))]
            _ = (b * c + k * c) + ((b * (l + 1) + k * (l + 1)) + b * c) := Nat.add_assoc _ _ _
            _ = (b * c + k * c) + (b * c + (b * (l + 1) + k * (l + 1))) := by
              rw [Nat.add_comm (b * (l + 1) + k * (l + 1)) (b * c)]
            _ = (b * c + k * c) + ((b * c + b * (l + 1)) + k * (l + 1)) := by
              rw [← Nat.add_assoc (b * c) (b * (l + 1)) (k * (l + 1))]
            _ = ((b * c + k * c) + (b * c + b * (l + 1))) + k * (l + 1) := (Nat.add_assoc _ _ _).symm
  | inr h1 =>
      rcases h1 with ⟨k, hk, hdk⟩
      cases diffNat_decomp c d with
      | inl h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl, diffNat_mul_negSucc_ofNat]
          apply diffNat_eq_of_cross
          rw [hk, hl, Nat.zero_add]
          have h1 : a * (d + l) = a * d + a * l := Nat.mul_add a d l
          have h2 : (a + (k + 1)) * d = a * d + (k + 1) * d := nat_add_mul_af a (k + 1) d
          have h3 : (a + (k + 1)) * (d + l) = (a * d + (k + 1) * d) + (a * l + (k + 1) * l) := by
            rw [Nat.mul_add (a + (k + 1)) d l, nat_add_mul_af a (k + 1) d, nat_add_mul_af a (k + 1) l]
          rw [h1, h2, h3]
          calc
            a * d + ((a * d + (k + 1) * d) + (a * l + (k + 1) * l))
                = (a * d + (a * d + (k + 1) * d)) + (a * l + (k + 1) * l) := (Nat.add_assoc _ _ _).symm
            _ = ((a * d + (a * d + (k + 1) * d)) + a * l) + (k + 1) * l := (Nat.add_assoc _ _ _).symm
            _ = ((a * d + a * l) + (a * d + (k + 1) * d)) + (k + 1) * l := by
              rw [Nat.add_assoc (a * d) (a * d + (k + 1) * d) (a * l),
                  Nat.add_comm (a * d + (k + 1) * d) (a * l),
                  ← Nat.add_assoc (a * d) (a * l) (a * d + (k + 1) * d)]
      | inr h2 =>
          rcases h2 with ⟨l, hl, hdl⟩
          rw [hdk, hdl]
          have hm : Int.negSucc k * Int.negSucc l = diffNat ((k + 1) * (l + 1)) 0 := by
            rw [diffNat_pos]
            rfl
          rw [hm]
          apply diffNat_eq_of_cross
          rw [hk, hl, Nat.add_zero]
          have h1 : a * (c + (l + 1)) = a * c + a * (l + 1) := Nat.mul_add a c (l + 1)
          have h2 : (a + (k + 1)) * c = a * c + (k + 1) * c := nat_add_mul_af a (k + 1) c
          have h3 : (a + (k + 1)) * (c + (l + 1)) =
                    (a * c + a * (l + 1)) + ((k + 1) * c + (k + 1) * (l + 1)) := by
            rw [nat_add_mul_af, Nat.mul_add a c (l + 1), Nat.mul_add (k + 1) c (l + 1)]
          rw [h1, h2, h3]
          calc
            (k + 1) * (l + 1) + (a * c + a * (l + 1) + (a * c + (k + 1) * c))
                = (a * c + a * (l + 1) + (a * c + (k + 1) * c)) + (k + 1) * (l + 1) := Nat.add_comm _ _
            _ = (a * c + a * (l + 1)) + ((a * c + (k + 1) * c) + (k + 1) * (l + 1)) := Nat.add_assoc _ _ _
            _ = (a * c + a * (l + 1)) + (a * c + ((k + 1) * c + (k + 1) * (l + 1))) := by
              rw [Nat.add_assoc (a * c) ((k + 1) * c) ((k + 1) * (l + 1))]
            _ = a * c + ((a * c + a * (l + 1)) + ((k + 1) * c + (k + 1) * (l + 1))) := by
              rw [nat_add_mid_swap (a * c + a * (l + 1)) (a * c) ((k + 1) * c + (k + 1) * (l + 1))]

theorem int_eq_diffNat (x : Int) : ∃ p n : Nat, x = diffNat p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (diffNat_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem int_add_comm_af (x y : Int) : x + y = y + x := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rw [diffNat_add, diffNat_add, Nat.add_comm a c, Nat.add_comm b d]

theorem int_add_assoc_af (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rcases int_eq_diffNat z with ⟨e, f, rfl⟩
  rw [diffNat_add, diffNat_add, diffNat_add, diffNat_add,
      Nat.add_assoc a c e, Nat.add_assoc b d f]

theorem int_add_zero_af (x : Int) : x + 0 = x := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = diffNat 0 0 := (diffNat_pos 0).symm
  rw [h0, diffNat_add, Nat.add_zero, Nat.add_zero]

theorem int_zero_add_af (x : Int) : 0 + x = x := by
  rw [int_add_comm_af, int_add_zero_af]

theorem int_add_neg_af (x : Int) : x + (-x) = 0 := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rw [diffNat_neg, diffNat_add, Nat.add_comm b a, diffNat_self_zero]

theorem int_neg_add_af (x : Int) : (-x) + x = 0 := by
  rw [int_add_comm_af, int_add_neg_af]

theorem int_neg_neg_af (x : Int) : -(-x) = x := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rw [diffNat_neg, diffNat_neg]

theorem int_neg_zero_af : -(0 : Int) = 0 := rfl

theorem int_neg_add_distrib (x y : Int) : -(x + y) = (-x) + (-y) := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rw [diffNat_add, diffNat_neg, diffNat_neg, diffNat_neg, diffNat_add]

theorem int_sub_eq_add_neg_af (x y : Int) : x - y = x + (-y) := rfl

theorem int_sub_self_af (x : Int) : x - x = 0 := int_add_neg_af x

theorem int_add_sub_cancel_af (x y : Int) : (x + y) - y = x := by
  rw [int_sub_eq_add_neg_af, int_add_assoc_af, int_add_neg_af, int_add_zero_af]

theorem int_sub_add_cancel_af (x y : Int) : (x - y) + y = x := by
  rw [int_sub_eq_add_neg_af, int_add_assoc_af, int_neg_add_af, int_add_zero_af]

theorem int_mul_comm_af (x y : Int) : x * y = y * x := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rw [diffNat_mul, diffNat_mul, Nat.mul_comm a c, Nat.mul_comm b d,
      Nat.mul_comm a d, Nat.mul_comm b c, Nat.add_comm (d * a) (c * b)]

theorem int_mul_zero_af (x : Int) : x * 0 = 0 := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = diffNat 0 0 := (diffNat_pos 0).symm
  rw [h0, diffNat_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem int_zero_mul_af (x : Int) : 0 * x = 0 := by
  rw [int_mul_comm_af, int_mul_zero_af]

theorem int_mul_one_af (x : Int) : x * 1 = x := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = diffNat 1 0 := (diffNat_pos 1).symm
  rw [h1, diffNat_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero, Nat.zero_add]

theorem int_one_mul_af (x : Int) : 1 * x = x := by
  rw [int_mul_comm_af, int_mul_one_af]

theorem int_mul_add_af (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rcases int_eq_diffNat z with ⟨e, f, rfl⟩
  rw [diffNat_add, diffNat_mul, diffNat_mul, diffNat_mul, diffNat_add]
  rw [Nat.mul_add a c e, Nat.mul_add b d f, Nat.mul_add a d f, Nat.mul_add b c e]
  rw [nat_add_four_swap (a * c) (a * e) (b * d) (b * f),
      nat_add_four_swap (a * d) (a * f) (b * c) (b * e)]

theorem int_add_mul_af (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [int_mul_comm_af (x + y) z, int_mul_add_af z x y, int_mul_comm_af z x, int_mul_comm_af z y]

theorem int_mul_neg_af (x y : Int) : x * (-y) = -(x * y) := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rw [diffNat_neg, diffNat_mul, diffNat_mul, diffNat_neg,
      Nat.add_comm (a * d) (b * c), Nat.add_comm (a * c) (b * d)]

theorem int_neg_mul_af (x y : Int) : (-x) * y = -(x * y) := by
  rw [int_mul_comm_af (-x) y, int_mul_neg_af y x, int_mul_comm_af y x]

theorem int_mul_sub_af (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [int_sub_eq_add_neg_af, int_mul_add_af, int_mul_neg_af, ← int_sub_eq_add_neg_af]

theorem int_sub_mul_af (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [int_sub_eq_add_neg_af, int_add_mul_af, int_neg_mul_af, ← int_sub_eq_add_neg_af]

theorem int_mul_assoc_af (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_eq_diffNat x with ⟨a, b, rfl⟩
  rcases int_eq_diffNat y with ⟨c, d, rfl⟩
  rcases int_eq_diffNat z with ⟨e, f, rfl⟩
  rw [diffNat_mul, diffNat_mul, diffNat_mul, diffNat_mul]
  rw [nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af,
      Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af,
      nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  apply diffNat_eq_of_cross
  have hL : (a * (c * e) + b * (d * e)) + (a * (d * f) + b * (c * f)) =
            (a * (c * e) + a * (d * f)) + (b * (d * e) + b * (c * f)) :=
    nat_add_four_swap (a * (c * e)) (b * (d * e)) (a * (d * f)) (b * (c * f))
  have hR : (a * (c * f) + b * (d * f)) + (a * (d * e) + b * (c * e)) =
            (a * (c * f) + a * (d * e)) + (b * (d * f) + b * (c * e)) :=
    nat_add_four_swap (a * (c * f)) (b * (d * f)) (a * (d * e)) (b * (c * e))
  rw [hL, hR, Nat.add_comm (b * (d * e)) (b * (c * f)),
      Nat.add_comm (b * (d * f)) (b * (c * e))]

theorem int_eq_of_add_left_af {k x y : Int} (h : k + x = k + y) : x = y := by
  have h1 : (-k) + (k + x) = (-k) + (k + y) := congrArg (fun t => (-k) + t) h
  rw [← int_add_assoc_af, ← int_add_assoc_af, int_neg_add_af,
      int_zero_add_af, int_zero_add_af] at h1
  exact h1

theorem int_eq_of_sub_eq_zero {x y : Int} (h : x - y = 0) : x = y := by
  have h1 : (x - y) + y = 0 + y := congrArg (fun t => t + y) h
  rw [int_sub_add_cancel_af, int_zero_add_af] at h1
  exact h1

theorem int_mul_eq_zero_af {x y : Int} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  cases x with
  | ofNat a =>
      cases y with
      | ofNat b =>
          have hab : Int.ofNat (a * b) = Int.ofNat 0 := h
          cases nat_mul_eq_zero_af (Int.ofNat.inj hab) with
          | inl ha => rw [ha]; exact Or.inl rfl
          | inr hb => rw [hb]; exact Or.inr rfl
      | negSucc b =>
          have h0 : Int.negOfNat (a * Nat.succ b) = 0 := h
          cases hprod : a * Nat.succ b with
          | zero =>
              cases nat_mul_eq_zero_af hprod with
              | inl ha => rw [ha]; exact Or.inl rfl
              | inr hb => cases hb
          | succ m =>
              rw [hprod] at h0
              cases h0
  | negSucc a =>
      cases y with
      | ofNat b =>
          have h0 : Int.negOfNat (Nat.succ a * b) = 0 := h
          cases hprod : Nat.succ a * b with
          | zero =>
              cases nat_mul_eq_zero_af hprod with
              | inl ha => cases ha
              | inr hb => rw [hb]; exact Or.inr rfl
          | succ m =>
              rw [hprod] at h0
              cases h0
      | negSucc b =>
          have hab : Int.ofNat (Nat.succ a * Nat.succ b) = Int.ofNat 0 := h
          cases nat_mul_eq_zero_af (Int.ofNat.inj hab) with
          | inl ha => cases ha
          | inr hb => cases hb

theorem int_mul_ne_zero_af {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  cases int_mul_eq_zero_af h with
  | inl h1 => exact hx h1
  | inr h2 => exact hy h2

theorem int_nonneg_ofNat_af (k : Nat) : (0 : Int) ≤ Int.ofNat k := by
  have h : Int.ofNat k - 0 = Int.ofNat k := by
    rw [int_sub_eq_add_neg_af, int_neg_zero_af, int_add_zero_af]
  exact h.symm ▸ Int.NonNeg.mk k

theorem int_le_of_nonneg_sub {a b : Int} (h : Int.NonNeg (b - a)) : a ≤ b := h

theorem int_nonneg_iff_exists_ofNat {x : Int} (h : (0 : Int) ≤ x) : ∃ k : Nat, x = Int.ofNat k := by
  have h1 : x - 0 = x := by
    rw [int_sub_eq_add_neg_af, int_neg_zero_af, int_add_zero_af]
  have hn : Int.NonNeg x := h1 ▸ h
  cases hn with
  | mk k => exact ⟨k, rfl⟩

theorem int_le_iff_exists_ofNat {a b : Int} (h : a ≤ b) : ∃ k : Nat, b = a + Int.ofNat k := by
  have hn : Int.NonNeg (b - a) := h
  generalize hd : b - a = d at hn
  cases hn with
  | mk k =>
      refine ⟨k, ?_⟩
      have h1 : (b - a) + a = Int.ofNat k + a := congrArg (fun t => t + a) hd
      rw [int_sub_add_cancel_af, int_add_comm_af] at h1
      exact h1

theorem int_le_of_exists_ofNat {a b : Int} {k : Nat} (h : b = a + Int.ofNat k) : a ≤ b := by
  have hs : b - a = Int.ofNat k := by
    rw [h, int_add_comm_af a (Int.ofNat k), int_add_sub_cancel_af]
  show Int.NonNeg (b - a)
  rw [hs]
  exact Int.NonNeg.mk k

theorem int_le_refl_af (a : Int) : a ≤ a :=
  int_le_of_exists_ofNat (k := 0) (int_add_zero_af a).symm

theorem int_le_trans_af {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases int_le_iff_exists_ofNat h1 with ⟨k, rfl⟩
  rcases int_le_iff_exists_ofNat h2 with ⟨l, rfl⟩
  have hsum : Int.ofNat k + Int.ofNat l = Int.ofNat (k + l) := rfl
  refine int_le_of_exists_ofNat (k := k + l) ?_
  rw [int_add_assoc_af, hsum]

theorem int_nonneg_add_af {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a + b := by
  rcases int_nonneg_iff_exists_ofNat ha with ⟨k, rfl⟩
  rcases int_nonneg_iff_exists_ofNat hb with ⟨l, rfl⟩
  exact int_nonneg_ofNat_af (k + l)

theorem int_nonneg_mul_af {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a * b := by
  rcases int_nonneg_iff_exists_ofNat ha with ⟨k, rfl⟩
  rcases int_nonneg_iff_exists_ofNat hb with ⟨l, rfl⟩
  exact int_nonneg_ofNat_af (k * l)

theorem int_sq_nonneg_af (a : Int) : (0 : Int) ≤ a * a := by
  cases a with
  | ofNat k => exact int_nonneg_ofNat_af (k * k)
  | negSucc k => exact int_nonneg_ofNat_af (Nat.succ k * Nat.succ k)

theorem int_lt_of_exists_succ {a b : Int} {k : Nat} (h : b = a + Int.ofNat (k + 1)) : a < b := by
  have h1 : b = (a + 1) + Int.ofNat k := by
    have hs : Int.ofNat (k + 1) = (1 : Int) + Int.ofNat k := by
      have hc : k + 1 = 1 + k := Nat.add_comm k 1
      rw [hc]
      rfl
    rw [h, hs, ← int_add_assoc_af]
  exact int_le_of_exists_ofNat h1

theorem int_lt_iff_exists_succ {a b : Int} (h : a < b) : ∃ k : Nat, b = a + Int.ofNat (k + 1) := by
  rcases int_le_iff_exists_ofNat h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hs : (1 : Int) + Int.ofNat k = Int.ofNat (k + 1) := by
    have hc : 1 + k = k + 1 := Nat.add_comm 1 k
    rw [← hc]
    rfl
  rw [hk, int_add_assoc_af, hs]

theorem int_le_of_lt_af {a b : Int} (h : a < b) : a ≤ b := by
  rcases int_lt_iff_exists_succ h with ⟨k, hk⟩
  exact int_le_of_exists_ofNat hk

theorem int_lt_of_le_of_lt_af {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases int_le_iff_exists_ofNat h1 with ⟨k, rfl⟩
  rcases int_lt_iff_exists_succ h2 with ⟨l, rfl⟩
  have hs : Int.ofNat k + Int.ofNat (l + 1) = Int.ofNat ((k + l) + 1) := by
    have hnat : k + (l + 1) = (k + l) + 1 := (Nat.add_assoc k l 1).symm
    rw [← hnat]
    rfl
  refine int_lt_of_exists_succ (k := k + l) ?_
  rw [int_add_assoc_af, hs]

theorem int_lt_of_lt_of_le_af {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases int_lt_iff_exists_succ h1 with ⟨k, rfl⟩
  rcases int_le_iff_exists_ofNat h2 with ⟨l, rfl⟩
  have hs : Int.ofNat (k + 1) + Int.ofNat l = Int.ofNat ((k + l) + 1) := by
    have hc : (k + 1) + l = (k + l) + 1 := by
      rw [Nat.add_assoc k 1 l, Nat.add_comm 1 l, ← Nat.add_assoc k l 1]
    rw [← hc]
    rfl
  refine int_lt_of_exists_succ (k := k + l) ?_
  rw [int_add_assoc_af, hs]

theorem int_add_le_add_right_af {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  rcases int_le_iff_exists_ofNat h with ⟨k, rfl⟩
  refine int_le_of_exists_ofNat (k := k) ?_
  rw [int_add_assoc_af, int_add_comm_af (Int.ofNat k) c, ← int_add_assoc_af]

theorem int_add_le_add_left_af {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b := by
  rw [int_add_comm_af c a, int_add_comm_af c b]
  exact int_add_le_add_right_af h c

theorem int_add_le_add_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  int_le_trans_af (int_add_le_add_right_af h1 c) (int_add_le_add_left_af h2 b)

theorem int_add_lt_add_right_af {a b : Int} (h : a < b) (c : Int) : a + c < b + c := by
  rcases int_lt_iff_exists_succ h with ⟨k, rfl⟩
  refine int_lt_of_exists_succ (k := k) ?_
  rw [int_add_assoc_af, int_add_comm_af (Int.ofNat (k + 1)) c, ← int_add_assoc_af]

theorem int_add_lt_add_left_af {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  rw [int_add_comm_af c a, int_add_comm_af c b]
  exact int_add_lt_add_right_af h c

theorem int_mul_le_mul_of_nonneg_left_af {c a b : Int} (hc : (0 : Int) ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  rcases int_nonneg_iff_exists_ofNat hc with ⟨m, rfl⟩
  rcases int_le_iff_exists_ofNat hab with ⟨k, rfl⟩
  refine int_le_of_exists_ofNat (k := m * k) ?_
  rw [int_mul_add_af]
  rfl

theorem int_mul_pos_of_pos_af {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Int) < a * b := by
  rcases int_lt_iff_exists_succ ha with ⟨k, hk⟩
  rcases int_lt_iff_exists_succ hb with ⟨l, hl⟩
  rw [int_zero_add_af] at hk hl
  rw [hk, hl]
  have hm : Int.ofNat (k + 1) * Int.ofNat (l + 1) = Int.ofNat ((k * (l + 1) + l) + 1) := by
    have hnat : (k + 1) * (l + 1) = (k * (l + 1) + l) + 1 := by
      rw [nat_add_mul_af, Nat.one_mul, ← Nat.add_assoc]
    rw [← hnat]
    rfl
  refine int_lt_of_exists_succ (k := k * (l + 1) + l) ?_
  rw [int_zero_add_af, hm]

theorem int_sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : (0 : Int) < a * a := by
  cases a with
  | ofNat k =>
      cases k with
      | zero => exact False.elim (ha rfl)
      | succ k =>
          have hpos : (0 : Int) < Int.ofNat (k + 1) :=
            int_lt_of_exists_succ (k := k) (int_zero_add_af _).symm
          exact int_mul_pos_of_pos_af hpos hpos
  | negSucc k =>
      have hpos : (0 : Int) < Int.ofNat (k + 1) :=
        int_lt_of_exists_succ (k := k) (int_zero_add_af _).symm
      show (0 : Int) < Int.ofNat (k + 1) * Int.ofNat (k + 1)
      exact int_mul_pos_of_pos_af hpos hpos

theorem int_eq_zero_of_sq_eq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases int_mul_eq_zero_af h with
  | inl h1 => exact h1
  | inr h2 => exact h2

theorem int_sum_nonneg_eq_zero_left {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b)
    (h : a + b = 0) : a = 0 := by
  rcases int_nonneg_iff_exists_ofNat ha with ⟨k, rfl⟩
  rcases int_nonneg_iff_exists_ofNat hb with ⟨l, rfl⟩
  have hkl : k + l = 0 := Int.ofNat.inj h
  cases k with
  | zero => rfl
  | succ k =>
      rw [Nat.succ_add] at hkl
      cases hkl

theorem int_sum_nonneg_eq_zero_right {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b)
    (h : a + b = 0) : b = 0 := by
  rw [int_add_comm_af] at h
  exact int_sum_nonneg_eq_zero_left hb ha h

theorem int_add_mid_swap (x y z : Int) : x + (y + z) = y + (x + z) := by
  rw [← int_add_assoc_af x y z, int_add_comm_af x y, int_add_assoc_af y x z]

theorem int_add_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [int_add_assoc_af a b (c + d), int_add_mid_swap b c d, ← int_add_assoc_af a c (b + d)]

theorem int_two_mul_eq_add (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, int_add_mul_af, int_one_mul_af]

theorem int_sq_add_af (x y : Int) : (x + y) * (x + y) = (x * x + y * y) + 2 * (x * y) := by
  rw [int_add_mul_af, int_mul_add_af, int_mul_add_af, int_mul_comm_af y x, int_two_mul_eq_add]
  calc
    x * x + x * y + (x * y + y * y)
        = (x * x + x * y) + (y * y + x * y) := by rw [int_add_comm_af (x * y) (y * y)]
    _ = (x * x + y * y) + (x * y + x * y) := int_add_four_swap (x * x) (x * y) (y * y) (x * y)

theorem int_sq_sub_af (x y : Int) : (x - y) * (x - y) = (x * x + y * y) - 2 * (x * y) := by
  rw [int_sub_eq_add_neg_af, int_sq_add_af, int_neg_mul_af, int_mul_neg_af,
      int_neg_neg_af, int_mul_neg_af, int_mul_neg_af, ← int_sub_eq_add_neg_af]

theorem int_parallelogram_af (x y : Int) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
  rw [int_sq_add_af, int_sq_sub_af, int_sub_eq_add_neg_af]
  rw [int_add_four_swap (x * x + y * y) (2 * (x * y)) (x * x + y * y) (-(2 * (x * y)))]
  rw [int_add_neg_af, int_add_zero_af, ← int_two_mul_eq_add]

theorem int_two_mul_sq_pareto (a b : Int) :
    b * b ≤ 2 * (a * a + (a - b) * (a - b)) := by
  have hb : a - (a - b) = b := by
    rw [int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_neg_add_distrib,
        int_neg_neg_af, ← int_add_assoc_af, int_add_neg_af, int_zero_add_af]
  have hp := int_parallelogram_af a (a - b)
  rw [hb] at hp
  rw [← hp, int_add_comm_af]
  have hnn : (0 : Int) ≤ (a + (a - b)) * (a + (a - b)) := int_sq_nonneg_af (a + (a - b))
  have hle := int_add_le_add_left_af hnn (b * b)
  rw [int_add_zero_af] at hle
  exact hle

theorem int_neg_mul_neg_af (x y : Int) : (-x) * (-y) = x * y := by
  rw [int_neg_mul_af, int_mul_neg_af, int_neg_neg_af]

theorem int_sub_neg_eq_add (x y : Int) : x - (-y) = x + y := by
  rw [int_sub_eq_add_neg_af, int_neg_neg_af]

theorem int_add_le_of_nonneg_right {a d : Int} (hd : (0 : Int) ≤ d) : a ≤ a + d := by
  have h := int_add_le_add_left_af hd a
  rw [int_add_zero_af] at h
  exact h

theorem int_add_lt_of_pos_right {a d : Int} (hd : (0 : Int) < d) : a < a + d := by
  have h := int_add_lt_add_left_af hd a
  rw [int_add_zero_af] at h
  exact h

theorem int_mul_lt_mul_of_pos_left_af {c a b : Int} (hc : (0 : Int) < c) (hab : a < b) :
    c * a < c * b := by
  rcases int_lt_iff_exists_succ hab with ⟨k, rfl⟩
  have hpos : (0 : Int) < Int.ofNat (k + 1) :=
    int_lt_of_exists_succ (k := k) (int_zero_add_af _).symm
  have hmul : (0 : Int) < c * Int.ofNat (k + 1) := int_mul_pos_of_pos_af hc hpos
  rw [int_mul_add_af]
  exact int_add_lt_of_pos_right hmul

theorem int_mul_le_mul_of_nonneg_right_af {c a b : Int} (hc : (0 : Int) ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [int_mul_comm_af a c, int_mul_comm_af b c]
  exact int_mul_le_mul_of_nonneg_left_af hc hab

theorem int_mul_lt_mul_of_pos_right_af {c a b : Int} (hc : (0 : Int) < c) (hab : a < b) :
    a * c < b * c := by
  rw [int_mul_comm_af a c, int_mul_comm_af b c]
  exact int_mul_lt_mul_of_pos_left_af hc hab

theorem int_eq_of_mul_left_ne_zero {a x y : Int} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by
    rw [int_mul_sub_af, h, int_sub_self_af]
  cases int_mul_eq_zero_af hsub with
  | inl ha0 => exact False.elim (ha ha0)
  | inr hxy => exact int_eq_of_sub_eq_zero hxy

theorem int_ne_zero_of_pos {a : Int} (ha : (0 : Int) < a) : a ≠ 0 := by
  intro h0
  rw [h0] at ha
  rcases int_lt_iff_exists_succ ha with ⟨k, hk⟩
  rw [int_zero_add_af] at hk
  cases hk

theorem int_zero_lt_one_af : (0 : Int) < 1 :=
  int_lt_of_exists_succ (k := 0) (int_zero_add_af 1).symm

theorem int_zero_lt_two_af : (0 : Int) < 2 :=
  int_lt_of_exists_succ (k := 1) (int_zero_add_af 2).symm

theorem int_le_neg_sub {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  rcases int_le_iff_exists_ofNat h with ⟨k, rfl⟩
  rw [int_add_comm_af, int_add_sub_cancel_af]
  exact int_nonneg_ofNat_af k

theorem int_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  rcases int_nonneg_iff_exists_ofNat h with ⟨k, hk⟩
  have h1 : (b - a) + a = Int.ofNat k + a := congrArg (fun t => t + a) hk
  rw [int_sub_add_cancel_af, int_add_comm_af] at h1
  exact int_le_of_exists_ofNat h1

/-! ## Section 2: Exact-Q Rational Pairs (Zero Quotient, Literal [] Axioms) -/

structure RatPair where
  num : Int
  den : Int
  den_pos : (0 : Int) < den

def ratEq (a b : RatPair) : Prop := a.num * b.den = b.num * a.den

def ratLe (a b : RatPair) : Prop := a.num * b.den ≤ b.num * a.den

def ratLt (a b : RatPair) : Prop := a.num * b.den < b.num * a.den

def ratZero : RatPair := ⟨0, 1, int_zero_lt_one_af⟩

def ratOne : RatPair := ⟨1, 1, int_zero_lt_one_af⟩

def ratOfInt (z : Int) : RatPair := ⟨z, 1, int_zero_lt_one_af⟩

def ratNeg (a : RatPair) : RatPair := ⟨-a.num, a.den, a.den_pos⟩

def ratAdd (a b : RatPair) : RatPair :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, int_mul_pos_of_pos_af a.den_pos b.den_pos⟩

def ratSub (a b : RatPair) : RatPair := ratAdd a (ratNeg b)

def ratMul (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, int_mul_pos_of_pos_af a.den_pos b.den_pos⟩

def ratSq (a : RatPair) : RatPair := ratMul a a

def ratScaleInt (c : Int) (a : RatPair) : RatPair := ⟨c * a.num, a.den, a.den_pos⟩

theorem ratEq_refl (a : RatPair) : ratEq a a := rfl

theorem ratEq_symm {a b : RatPair} (h : ratEq a b) : ratEq b a := h.symm

theorem ratEq_trans {a b c : RatPair} (h1 : ratEq a b) (h2 : ratEq b c) : ratEq a c := by
  have hbne : b.den ≠ 0 := int_ne_zero_of_pos b.den_pos
  apply int_eq_of_mul_left_ne_zero hbne
  calc
    b.den * (a.num * c.den) = (a.num * b.den) * c.den := by
      rw [int_mul_comm_af b.den (a.num * c.den), int_mul_assoc_af,
          int_mul_comm_af c.den b.den, ← int_mul_assoc_af]
    _ = (b.num * a.den) * c.den := by rw [h1]
    _ = (b.num * c.den) * a.den := by
      rw [int_mul_assoc_af, int_mul_comm_af a.den c.den, ← int_mul_assoc_af]
    _ = (c.num * b.den) * a.den := by rw [h2]
    _ = b.den * (c.num * a.den) := by
      rw [int_mul_assoc_af, int_mul_comm_af b.den a.den, ← int_mul_assoc_af,
          int_mul_comm_af (c.num * a.den) b.den]

theorem ratAdd_comm (a b : RatPair) : ratEq (ratAdd a b) (ratAdd b a) := by
  show (a.num * b.den + b.num * a.den) * (b.den * a.den) =
       (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [int_add_comm_af (a.num * b.den) (b.num * a.den), int_mul_comm_af b.den a.den]

theorem ratAdd_zero (a : RatPair) : ratEq (ratAdd a ratZero) a := by
  show (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  rw [int_mul_one_af, int_zero_mul_af, int_add_zero_af, int_mul_one_af]

theorem ratAdd_neg (a : RatPair) : ratEq (ratAdd a (ratNeg a)) ratZero := by
  show (a.num * a.den + (-a.num) * a.den) * 1 = 0 * (a.den * a.den)
  rw [int_mul_one_af, int_zero_mul_af, int_neg_mul_af, int_add_neg_af]

theorem ratMul_comm (a b : RatPair) : ratEq (ratMul a b) (ratMul b a) := by
  show (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [int_mul_comm_af a.num b.num, int_mul_comm_af b.den a.den]

theorem ratMul_one (a : RatPair) : ratEq (ratMul a ratOne) a := by
  show (a.num * 1) * a.den = a.num * (a.den * 1)
  rw [int_mul_one_af, int_mul_one_af]

theorem ratMul_assoc (a b c : RatPair) : ratEq (ratMul (ratMul a b) c) (ratMul a (ratMul b c)) := by
  show ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
       (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  rw [int_mul_assoc_af a.num b.num c.num, int_mul_assoc_af a.den b.den c.den]

theorem ratLe_refl (a : RatPair) : ratLe a a := int_le_refl_af _

theorem ratLe_trans {a b c : RatPair} (h1 : ratLe a b) (h2 : ratLe b c) : ratLe a c := by
  have h1' : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den :=
    int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af c.den_pos) h1
  have h2' : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den :=
    int_mul_le_mul_of_nonneg_right_af (int_le_of_lt_af a.den_pos) h2
  have hmid : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [int_mul_assoc_af, int_mul_comm_af a.den c.den, ← int_mul_assoc_af]
  rw [hmid] at h1'
  have hchain : (a.num * b.den) * c.den ≤ (c.num * b.den) * a.den := int_le_trans_af h1' h2'
  have hL : (a.num * b.den) * c.den = b.den * (a.num * c.den) := by
    rw [int_mul_assoc_af, int_mul_comm_af b.den c.den, ← int_mul_assoc_af,
        int_mul_comm_af (a.num * c.den) b.den]
  have hR : (c.num * b.den) * a.den = b.den * (c.num * a.den) := by
    rw [int_mul_assoc_af, int_mul_comm_af b.den a.den, ← int_mul_assoc_af,
        int_mul_comm_af (c.num * a.den) b.den]
  rw [hL, hR] at hchain
  have hsub : (0 : Int) ≤ b.den * (c.num * a.den - a.num * c.den) := by
    rw [int_mul_sub_af]
    exact int_le_neg_sub hchain
  rcases int_nonneg_iff_exists_ofNat hsub with ⟨k, hk⟩
  cases hdiff : c.num * a.den - a.num * c.den with
  | ofNat m =>
      apply int_le_of_sub_nonneg
      rw [hdiff]
      exact int_nonneg_ofNat_af m
  | negSucc m =>
      rw [hdiff] at hk
      rcases int_lt_iff_exists_succ b.den_pos with ⟨p, hp⟩
      rw [int_zero_add_af] at hp
      rw [hp] at hk
      have hneg : Int.ofNat (p + 1) * Int.negSucc m = Int.negOfNat ((p + 1) * Nat.succ m) := rfl
      rw [hneg] at hk
      have hprod : (p + 1) * Nat.succ m = (p * Nat.succ m + m) + 1 := by
        rw [nat_add_mul_af, Nat.one_mul]
        rfl
      rw [hprod] at hk
      cases hk

theorem ratSq_nonneg (a : RatPair) : ratLe ratZero (ratSq a) := by
  show 0 * (a.den * a.den) ≤ (a.num * a.num) * 1
  rw [int_zero_mul_af, int_mul_one_af]
  exact int_sq_nonneg_af a.num

theorem ratSq_pos_of_num_ne_zero {a : RatPair} (ha : a.num ≠ 0) : ratLt ratZero (ratSq a) := by
  show 0 * (a.den * a.den) < (a.num * a.num) * 1
  rw [int_zero_mul_af, int_mul_one_af]
  exact int_sq_pos_of_ne_zero ha

theorem ratLe_add_nonneg_right {a d : RatPair} (hd : ratLe ratZero d) :
    ratLe a (ratAdd a d) := by
  show a.num * (a.den * d.den) ≤ (a.num * d.den + d.num * a.den) * a.den
  have hd0 : (0 : Int) ≤ d.num := by
    have hd' : 0 * d.den ≤ d.num * 1 := hd
    rw [int_zero_mul_af, int_mul_one_af] at hd'
    exact hd'
  have hterm : (0 : Int) ≤ (d.num * a.den) * a.den :=
    int_nonneg_mul_af (int_nonneg_mul_af hd0 (int_le_of_lt_af a.den_pos)) (int_le_of_lt_af a.den_pos)
  rw [int_add_mul_af, int_mul_comm_af a.den d.den, ← int_mul_assoc_af a.num d.den a.den]
  exact int_add_le_of_nonneg_right hterm

theorem ratLt_add_pos_right {a d : RatPair} (hd : ratLt ratZero d) :
    ratLt a (ratAdd a d) := by
  show a.num * (a.den * d.den) < (a.num * d.den + d.num * a.den) * a.den
  have hd0 : (0 : Int) < d.num := by
    have hd' : 0 * d.den < d.num * 1 := hd
    rw [int_zero_mul_af, int_mul_one_af] at hd'
    exact hd'
  have hterm : (0 : Int) < (d.num * a.den) * a.den :=
    int_mul_pos_of_pos_af (int_mul_pos_of_pos_af hd0 a.den_pos) a.den_pos
  rw [int_add_mul_af, int_mul_comm_af a.den d.den, ← int_mul_assoc_af a.num d.den a.den]
  exact int_add_lt_of_pos_right hterm

theorem int_mul_sq_comm (x y : Int) : (x * y) * (x * y) = (x * x) * (y * y) := by
  rw [int_mul_assoc_af x y (x * y), ← int_mul_assoc_af y x y,
      int_mul_comm_af y x, int_mul_assoc_af x y y, ← int_mul_assoc_af x x (y * y)]

theorem rat_pareto_overlap_bound (a b : RatPair) :
    ratLe (ratSq b) (ratScaleInt 2 (ratAdd (ratSq a) (ratSq (ratSub a b)))) := by
  show (b.num * b.num) * ((a.den * a.den) * ((a.den * b.den) * (a.den * b.den))) ≤
       (2 * ((a.num * a.num) * ((a.den * b.den) * (a.den * b.den)) +
             ((a.num * b.den + (-b.num) * a.den) * (a.num * b.den + (-b.num) * a.den)) *
             (a.den * a.den))) * (b.den * b.den)
  have hsub : a.num * b.den + (-b.num) * a.den = a.num * b.den - b.num * a.den := by
    rw [int_neg_mul_af, ← int_sub_eq_add_neg_af]
  rw [hsub]
  have hK : (0 : Int) ≤ (a.den * a.den) * (b.den * b.den) :=
    int_nonneg_mul_af (int_sq_nonneg_af a.den) (int_sq_nonneg_af b.den)
  have hbase := int_mul_le_mul_of_nonneg_right_af hK
    (int_two_mul_sq_pareto (a.num * b.den) (b.num * a.den))
  have hL : (b.num * b.num) * ((a.den * a.den) * ((a.den * b.den) * (a.den * b.den))) =
            ((b.num * a.den) * (b.num * a.den)) * ((a.den * a.den) * (b.den * b.den)) := by
    rw [int_mul_sq_comm a.den b.den, int_mul_sq_comm b.num a.den,
        ← int_mul_assoc_af (b.num * b.num) (a.den * a.den) ((a.den * a.den) * (b.den * b.den))]
  have hR : (2 * ((a.num * a.num) * ((a.den * b.den) * (a.den * b.den)) +
                  ((a.num * b.den - b.num * a.den) * (a.num * b.den - b.num * a.den)) *
                  (a.den * a.den))) * (b.den * b.den) =
            (2 * ((a.num * b.den) * (a.num * b.den) +
                  (a.num * b.den - b.num * a.den) * (a.num * b.den - b.num * a.den))) *
            ((a.den * a.den) * (b.den * b.den)) := by
    rw [int_mul_sq_comm a.den b.den, int_mul_sq_comm a.num b.den]
    rw [int_mul_assoc_af 2 _ (b.den * b.den), int_mul_assoc_af 2 _ ((a.den * a.den) * (b.den * b.den))]
    rw [int_add_mul_af, int_add_mul_af]
    have ht1 : ((a.num * a.num) * ((a.den * a.den) * (b.den * b.den))) * (b.den * b.den) =
               ((a.num * a.num) * (b.den * b.den)) * ((a.den * a.den) * (b.den * b.den)) := by
      rw [int_mul_assoc_af (a.num * a.num) ((a.den * a.den) * (b.den * b.den)) (b.den * b.den),
          int_mul_assoc_af (a.num * a.num) (b.den * b.den) ((a.den * a.den) * (b.den * b.den)),
          int_mul_comm_af ((a.den * a.den) * (b.den * b.den)) (b.den * b.den)]
    have ht2 : (((a.num * b.den - b.num * a.den) * (a.num * b.den - b.num * a.den)) *
                (a.den * a.den)) * (b.den * b.den) =
               ((a.num * b.den - b.num * a.den) * (a.num * b.den - b.num * a.den)) *
               ((a.den * a.den) * (b.den * b.den)) :=
      int_mul_assoc_af _ (a.den * a.den) (b.den * b.den)
    rw [ht1, ht2]
  rw [hL, hR]
  exact hbase


/-! ## Section 3: Arbitrary-Dimension Recursive-Tuple Vectors (IVec n) & Euclidean Geometry -/

abbrev VecT (α : Type) : Nat → Type
  | 0 => Unit
  | n + 1 => Prod α (VecT α n)

abbrev IVec (n : Nat) : Type := VecT Int n

def vzero : (n : Nat) → IVec n
  | 0 => ()
  | n + 1 => (0, vzero n)

def vadd : {n : Nat} → IVec n → IVec n → IVec n
  | 0, _, _ => ()
  | _ + 1, (x, xs), (y, ys) => (x + y, vadd xs ys)

def vneg : {n : Nat} → IVec n → IVec n
  | 0, _ => ()
  | _ + 1, (x, xs) => (-x, vneg xs)

def vsub {n : Nat} (u v : IVec n) : IVec n := vadd u (vneg v)

def vscale : {n : Nat} → Int → IVec n → IVec n
  | 0, _, _ => ()
  | _ + 1, c, (x, xs) => (c * x, vscale c xs)

def vdot : {n : Nat} → IVec n → IVec n → Int
  | 0, _, _ => 0
  | _ + 1, (x, xs), (y, ys) => x * y + vdot xs ys

def vnormSq {n : Nat} (v : IVec n) : Int := vdot v v

theorem vzero_succ (n : Nat) : vzero (n + 1) = (0, vzero n) := rfl

theorem vadd_cons {n : Nat} (x y : Int) (xs ys : IVec n) :
    vadd (n := n + 1) (x, xs) (y, ys) = (x + y, vadd xs ys) := rfl

theorem vneg_cons {n : Nat} (x : Int) (xs : IVec n) :
    vneg (n := n + 1) (x, xs) = (-x, vneg xs) := rfl

theorem vsub_cons {n : Nat} (x y : Int) (xs ys : IVec n) :
    vsub (n := n + 1) (x, xs) (y, ys) = (x - y, vsub xs ys) := rfl

theorem vscale_cons {n : Nat} (c x : Int) (xs : IVec n) :
    vscale (n := n + 1) c (x, xs) = (c * x, vscale c xs) := rfl

theorem vdot_cons {n : Nat} (x y : Int) (xs ys : IVec n) :
    vdot (n := n + 1) (x, xs) (y, ys) = x * y + vdot xs ys := rfl

theorem vnormSq_cons {n : Nat} (x : Int) (xs : IVec n) :
    vnormSq (n := n + 1) (x, xs) = x * x + vnormSq xs := rfl

theorem vadd_comm {n : Nat} (u v : IVec n) : vadd u v = vadd v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rw [vadd_cons, vadd_cons, int_add_comm_af x y, ih xs ys]

theorem vadd_assoc {n : Nat} (u v w : IVec n) : vadd (vadd u v) w = vadd u (vadd v w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rcases w with ⟨z, zs⟩
      rw [vadd_cons, vadd_cons, vadd_cons, vadd_cons, int_add_assoc_af x y z, ih xs ys zs]

theorem vadd_zero {n : Nat} (u : IVec n) : vadd u (vzero n) = u := by
  induction n with
  | zero =>
      cases u
      rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vzero_succ, vadd_cons, int_add_zero_af x, ih xs]

theorem vzero_add {n : Nat} (u : IVec n) : vadd (vzero n) u = u := by
  rw [vadd_comm, vadd_zero]

theorem vadd_neg {n : Nat} (u : IVec n) : vadd u (vneg u) = vzero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vneg_cons, vadd_cons, vzero_succ, int_add_neg_af x, ih xs]

theorem vsub_self {n : Nat} (u : IVec n) : vsub u u = vzero n := vadd_neg u

theorem vneg_vzero (n : Nat) : vneg (vzero n) = vzero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [vzero_succ, vneg_cons, int_neg_zero_af, ih]

theorem vsub_add_cancel {n : Nat} (u v : IVec n) : vadd (vsub u v) v = u := by
  unfold vsub
  rw [vadd_assoc, vadd_comm (vneg v) v, vadd_neg, vadd_zero]

theorem veq_of_vsub_eq_zero {n : Nat} {u v : IVec n} (h : vsub u v = vzero n) : u = v := by
  have h1 : vadd (vsub u v) v = vadd (vzero n) v := congrArg (fun t => vadd t v) h
  rw [vsub_add_cancel, vzero_add] at h1
  exact h1

theorem vscale_zero {n : Nat} (u : IVec n) : vscale 0 u = vzero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vscale_cons, vzero_succ, int_zero_mul_af x, ih xs]

theorem vscale_one {n : Nat} (u : IVec n) : vscale 1 u = u := by
  induction n with
  | zero =>
      cases u
      rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vscale_cons, int_one_mul_af x, ih xs]

theorem vscale_vzero (c : Int) (n : Nat) : vscale c (vzero n) = vzero n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [vzero_succ, vscale_cons, int_mul_zero_af c, ih]

theorem vscale_add {n : Nat} (c : Int) (u v : IVec n) :
    vscale c (vadd u v) = vadd (vscale c u) (vscale c v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rw [vadd_cons, vscale_cons, vscale_cons, vscale_cons, vadd_cons,
          int_mul_add_af c x y, ih xs ys]

theorem vscale_mul {n : Nat} (a b : Int) (u : IVec n) :
    vscale (a * b) u = vscale a (vscale b u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vscale_cons, vscale_cons, vscale_cons, int_mul_assoc_af a b x, ih xs]

theorem vscale_neg {n : Nat} (c : Int) (u : IVec n) : vscale c (vneg u) = vneg (vscale c u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vneg_cons, vscale_cons, vscale_cons, vneg_cons, int_mul_neg_af c x, ih xs]

theorem vscale_eq_zero_imp {n : Nat} {c : Int} {u : IVec n} (hc : c ≠ 0)
    (h : vscale c u = vzero n) : u = vzero n := by
  induction n with
  | zero =>
      cases u
      rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rw [vscale_cons, vzero_succ] at h
      rcases Prod.mk.inj h with ⟨hx, hxs⟩
      cases int_mul_eq_zero_af hx with
      | inl hc0 => exact False.elim (hc hc0)
      | inr hx0 =>
          rw [vzero_succ, hx0, ih hxs]

theorem vdot_comm {n : Nat} (u v : IVec n) : vdot u v = vdot v u := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rw [vdot_cons, vdot_cons, int_mul_comm_af x y, ih xs ys]

theorem vdot_zero_left {n : Nat} (v : IVec n) : vdot (vzero n) v = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases v with ⟨y, ys⟩
      rw [vzero_succ, vdot_cons, int_zero_mul_af y, int_zero_add_af, ih ys]

theorem vdot_zero_right {n : Nat} (u : IVec n) : vdot u (vzero n) = 0 := by
  rw [vdot_comm, vdot_zero_left]

theorem vdot_add_left {n : Nat} (u v w : IVec n) : vdot (vadd u v) w = vdot u w + vdot v w := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rcases w with ⟨z, zs⟩
      rw [vadd_cons, vdot_cons, vdot_cons, vdot_cons, int_add_mul_af x y z, ih xs ys zs,
          int_add_four_swap (x * z) (y * z) (vdot xs zs) (vdot ys zs)]

theorem vdot_add_right {n : Nat} (u v w : IVec n) : vdot u (vadd v w) = vdot u v + vdot u w := by
  rw [vdot_comm u (vadd v w), vdot_add_left, vdot_comm v u, vdot_comm w u]

theorem vdot_neg_left {n : Nat} (u v : IVec n) : vdot (vneg u) v = -(vdot u v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rw [vneg_cons, vdot_cons, vdot_cons, int_neg_mul_af x y, ih xs ys, ← int_neg_add_distrib]

theorem vdot_neg_right {n : Nat} (u v : IVec n) : vdot u (vneg v) = -(vdot u v) := by
  rw [vdot_comm, vdot_neg_left, vdot_comm]

theorem vdot_sub_left {n : Nat} (u v w : IVec n) : vdot (vsub u v) w = vdot u w - vdot v w := by
  unfold vsub
  rw [vdot_add_left, vdot_neg_left, ← int_sub_eq_add_neg_af]

theorem vdot_sub_right {n : Nat} (u v w : IVec n) : vdot u (vsub v w) = vdot u v - vdot u w := by
  rw [vdot_comm, vdot_sub_left, vdot_comm v u, vdot_comm w u]

theorem vdot_scale_left {n : Nat} (c : Int) (u v : IVec n) :
    vdot (vscale c u) v = c * vdot u v := by
  induction n with
  | zero => exact (int_mul_zero_af c).symm
  | succ n ih =>
      rcases u with ⟨x, xs⟩
      rcases v with ⟨y, ys⟩
      rw [vscale_cons, vdot_cons, vdot_cons, int_mul_assoc_af c x y, ih xs ys, ← int_mul_add_af]

theorem vdot_scale_right {n : Nat} (c : Int) (u v : IVec n) :
    vdot u (vscale c v) = c * vdot u v := by
  rw [vdot_comm, vdot_scale_left, vdot_comm]

theorem vnormSq_vzero (n : Nat) : vnormSq (vzero n) = 0 := vdot_zero_left (vzero n)

theorem vnormSq_nonneg {n : Nat} (v : IVec n) : (0 : Int) ≤ vnormSq v := by
  induction n with
  | zero => exact int_le_refl_af 0
  | succ n ih =>
      rcases v with ⟨x, xs⟩
      rw [vnormSq_cons]
      exact int_nonneg_add_af (int_sq_nonneg_af x) (ih xs)

theorem vnormSq_eq_zero_imp {n : Nat} {v : IVec n} (h : vnormSq v = 0) : v = vzero n := by
  induction n with
  | zero =>
      cases v
      rfl
  | succ n ih =>
      rcases v with ⟨x, xs⟩
      rw [vnormSq_cons] at h
      have hx0 : x * x = 0 := int_sum_nonneg_eq_zero_left (int_sq_nonneg_af x) (vnormSq_nonneg xs) h
      have hxs0 : vnormSq xs = 0 :=
        int_sum_nonneg_eq_zero_right (int_sq_nonneg_af x) (vnormSq_nonneg xs) h
      rw [vzero_succ, int_eq_zero_of_sq_eq_zero hx0, ih hxs0]

theorem vnormSq_pos_of_ne_zero {n : Nat} {v : IVec n} (hv : v ≠ vzero n) : (0 : Int) < vnormSq v := by
  rcases int_nonneg_iff_exists_ofNat (vnormSq_nonneg v) with ⟨k, hk⟩
  cases k with
  | zero => exact False.elim (hv (vnormSq_eq_zero_imp hk))
  | succ m =>
      rw [hk]
      exact int_lt_of_exists_succ (k := m) (int_zero_add_af _).symm

theorem vnormSq_scale {n : Nat} (c : Int) (v : IVec n) :
    vnormSq (vscale c v) = (c * c) * vnormSq v := by
  unfold vnormSq
  rw [vdot_scale_left, vdot_scale_right, ← int_mul_assoc_af]

theorem vnormSq_add {n : Nat} (u v : IVec n) :
    vnormSq (vadd u v) = (vnormSq u + vnormSq v) + 2 * vdot u v := by
  unfold vnormSq
  rw [vdot_add_left, vdot_add_right, vdot_add_right, vdot_comm v u, int_two_mul_eq_add]
  calc
    vdot u u + vdot u v + (vdot u v + vdot v v)
        = (vdot u u + vdot u v) + (vdot v v + vdot u v) := by
          rw [int_add_comm_af (vdot u v) (vdot v v)]
    _ = (vdot u u + vdot v v) + (vdot u v + vdot u v) :=
          int_add_four_swap (vdot u u) (vdot u v) (vdot v v) (vdot u v)

theorem vnormSq_sub {n : Nat} (u v : IVec n) :
    vnormSq (vsub u v) = (vnormSq u + vnormSq v) - 2 * vdot u v := by
  unfold vsub
  rw [vnormSq_add, vdot_neg_right, int_mul_neg_af, ← int_sub_eq_add_neg_af]
  have hvn : vnormSq (vneg v) = vnormSq v := by
    unfold vnormSq
    rw [vdot_neg_left, vdot_neg_right, int_neg_neg_af]
  rw [hvn]

theorem vnormSq_pythagorean {n : Nat} {u v : IVec n} (horth : vdot u v = 0) :
    vnormSq (vadd u v) = vnormSq u + vnormSq v := by
  rw [vnormSq_add, horth, int_mul_zero_af, int_add_zero_af]

theorem vnormSq_parallelogram {n : Nat} (u v : IVec n) :
    vnormSq (vadd u v) + vnormSq (vsub u v) = 2 * (vnormSq u + vnormSq v) := by
  rw [vnormSq_add, vnormSq_sub, int_sub_eq_add_neg_af]
  rw [int_add_four_swap (vnormSq u + vnormSq v) (2 * vdot u v)
      (vnormSq u + vnormSq v) (-(2 * vdot u v))]
  rw [int_add_neg_af, int_add_zero_af, ← int_two_mul_eq_add]

theorem vnormSq_pareto_lower_bound {n : Nat} (w y : IVec n) :
    vnormSq y ≤ 2 * (vnormSq w + vnormSq (vsub w y)) := by
  have hy : vsub w (vsub w y) = y := by
    induction n with
    | zero =>
        cases y
        rfl
    | succ n ih =>
        rcases w with ⟨a, ws⟩
        rcases y with ⟨b, ys⟩
        rw [vsub_cons, vsub_cons]
        have hab : a - (a - b) = b := by
          rw [int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_neg_add_distrib,
              int_neg_neg_af, ← int_add_assoc_af, int_add_neg_af, int_zero_add_af]
        rw [hab, ih ws ys]
  have hp := vnormSq_parallelogram w (vsub w y)
  rw [hy] at hp
  rw [← hp, int_add_comm_af]
  exact int_add_le_of_nonneg_right (vnormSq_nonneg (vadd w (vsub w y)))

theorem cauchy_schwarz_vec {n : Nat} (u v : IVec n) :
    vdot u v * vdot u v ≤ vnormSq u * vnormSq v := by
  induction n with
  | zero => exact int_le_refl_af 0
  | succ n ih =>
      rcases u with ⟨a, us⟩
      rcases v with ⟨b, vs⟩
      have hih := ih us vs
      have hlag : vnormSq (vsub (vscale b us) (vscale a vs)) =
          ((b * b) * vnormSq us + (a * a) * vnormSq vs) - 2 * ((a * b) * vdot us vs) := by
        rw [vnormSq_sub, vnormSq_scale, vnormSq_scale, vdot_scale_left, vdot_scale_right]
        have h1 : b * (a * vdot us vs) = (a * b) * vdot us vs := by
          rw [← int_mul_assoc_af, int_mul_comm_af b a]
        rw [h1]
      have hnn : (0 : Int) ≤ vnormSq (vsub (vscale b us) (vscale a vs)) := vnormSq_nonneg _
      rw [hlag] at hnn
      have hcross : 2 * ((a * b) * vdot us vs) ≤ (b * b) * vnormSq us + (a * a) * vnormSq vs :=
        int_le_of_sub_nonneg hnn
      rw [vdot_cons, vnormSq_cons, vnormSq_cons]
      rw [int_sq_add_af (a * b) (vdot us vs), int_add_mul_af, int_mul_add_af, int_mul_add_af]
      have hab2 : (a * b) * (a * b) = (a * a) * (b * b) := int_mul_sq_comm a b
      have hsw : ((a * a) * (b * b) + (a * a) * vnormSq vs) +
                 (vnormSq us * (b * b) + vnormSq us * vnormSq vs) =
                 ((a * a) * (b * b) + vnormSq us * vnormSq vs) +
                 ((b * b) * vnormSq us + (a * a) * vnormSq vs) := by
        rw [int_mul_comm_af (vnormSq us) (b * b)]
        calc
          ((a * a) * (b * b) + (a * a) * vnormSq vs) +
              ((b * b) * vnormSq us + vnormSq us * vnormSq vs)
              = ((a * a) * (b * b) + (a * a) * vnormSq vs) +
                (vnormSq us * vnormSq vs + (b * b) * vnormSq us) := by
                  rw [int_add_comm_af ((b * b) * vnormSq us) (vnormSq us * vnormSq vs)]
          _ = ((a * a) * (b * b) + vnormSq us * vnormSq vs) +
              ((a * a) * vnormSq vs + (b * b) * vnormSq us) :=
                int_add_four_swap _ _ _ _
          _ = ((a * a) * (b * b) + vnormSq us * vnormSq vs) +
              ((b * b) * vnormSq us + (a * a) * vnormSq vs) := by
                rw [int_add_comm_af ((a * a) * vnormSq vs) ((b * b) * vnormSq us)]
      have htarget : ((a * b) * (a * b) + vdot us vs * vdot us vs) + 2 * (a * b * vdot us vs) ≤
                     ((a * a) * (b * b) + vnormSq us * vnormSq vs) +
                     ((b * b) * vnormSq us + (a * a) * vnormSq vs) := by
        rw [hab2]
        exact int_add_le_add_af (int_add_le_add_left_af hih ((a * a) * (b * b))) hcross
      rw [← hsw] at htarget
      exact htarget

/-! ## Section 4: Arbitrary-Dimension Matrix Algebra (Mat m n), Gram PSD & Generalized Ridge PD -/

abbrev Mat (m n : Nat) : Type := VecT (IVec n) m

def mzero : (m n : Nat) → Mat m n
  | 0, _ => ()
  | m + 1, n => (vzero n, mzero m n)

def madd : {m n : Nat} → Mat m n → Mat m n → Mat m n
  | 0, _, _, _ => ()
  | _ + 1, _, (r1, rs1), (r2, rs2) => (vadd r1 r2, madd rs1 rs2)

def mneg : {m n : Nat} → Mat m n → Mat m n
  | 0, _, _ => ()
  | _ + 1, _, (r, rs) => (vneg r, mneg rs)

def msub {m n : Nat} (A B : Mat m n) : Mat m n := madd A (mneg B)

def mscale : {m n : Nat} → Int → Mat m n → Mat m n
  | 0, _, _, _ => ()
  | _ + 1, _, c, (r, rs) => (vscale c r, mscale c rs)

def mvMul : {m n : Nat} → Mat m n → IVec n → IVec m
  | 0, _, _, _ => ()
  | _ + 1, _, (r, rs), v => (vdot r v, mvMul rs v)

def mheadCol : {m n : Nat} → Mat m (n + 1) → IVec m
  | 0, _, _ => ()
  | _ + 1, _, ((x, _), rs) => (x, mheadCol rs)

def mtailCols : {m n : Nat} → Mat m (n + 1) → Mat m n
  | 0, _, _ => ()
  | _ + 1, _, ((_, xs), rs) => (xs, mtailCols rs)

def mtranspose : {m n : Nat} → Mat m n → Mat n m
  | _, 0, _ => ()
  | _, _ + 1, A => (mheadCol A, mtranspose (mtailCols A))

def mmMul : {m k n : Nat} → Mat m k → Mat k n → Mat m n
  | 0, _, _, _, _ => ()
  | _ + 1, _, _, (r, rs), B => (mvMul (mtranspose B) r, mmMul rs B)

def mfrobDot : {m n : Nat} → Mat m n → Mat m n → Int
  | 0, _, _, _ => 0
  | _ + 1, _, (r1, rs1), (r2, rs2) => vdot r1 r2 + mfrobDot rs1 rs2

def mfrobSq {m n : Nat} (A : Mat m n) : Int := mfrobDot A A

def outerProd : {m n : Nat} → IVec m → IVec n → Mat m n
  | 0, _, _, _ => ()
  | _ + 1, _, (x, xs), v => (vscale x v, outerProd xs v)

def gramMat {k n : Nat} (X : Mat k n) : Mat n n := mmMul (mtranspose X) X

def vbasis (n : Nat) : IVec (n + 1) := (1, vzero n)

def mprependZeroCol : {m n : Nat} → Mat m n → Mat m (n + 1)
  | 0, _, _ => ()
  | _ + 1, _, (r, rs) => ((0, r), mprependZeroCol rs)

def mId : (n : Nat) → Mat n n
  | 0 => ()
  | n + 1 => (vbasis n, mprependZeroCol (mId n))

def ridgeMat {n : Nat} (G_b G_f : Mat n n) (lam alp : Int) : Mat n n :=
  madd (madd G_b (mscale lam G_f)) (mscale alp (mId n))

def matQuad {n k : Nat} (A : Mat n n) (W : Mat n k) : Int :=
  mfrobDot W (mmMul A W)

theorem mzero_succ (m n : Nat) : mzero (m + 1) n = (vzero n, mzero m n) := rfl

theorem madd_cons {m n : Nat} (r1 r2 : IVec n) (rs1 rs2 : Mat m n) :
    madd (m := m + 1) (r1, rs1) (r2, rs2) = (vadd r1 r2, madd rs1 rs2) := rfl

theorem mneg_cons {m n : Nat} (r : IVec n) (rs : Mat m n) :
    mneg (m := m + 1) (r, rs) = (vneg r, mneg rs) := rfl

theorem mscale_cons {m n : Nat} (c : Int) (r : IVec n) (rs : Mat m n) :
    mscale (m := m + 1) c (r, rs) = (vscale c r, mscale c rs) := rfl

theorem mvMul_cons {m n : Nat} (r : IVec n) (rs : Mat m n) (v : IVec n) :
    mvMul (m := m + 1) (r, rs) v = (vdot r v, mvMul rs v) := rfl

theorem mheadCol_cons {m n : Nat} (x : Int) (xs : IVec n) (rs : Mat m (n + 1)) :
    mheadCol (m := m + 1) (n := n) ((x, xs), rs) = (x, mheadCol rs) := rfl

theorem mtailCols_cons {m n : Nat} (x : Int) (xs : IVec n) (rs : Mat m (n + 1)) :
    mtailCols (m := m + 1) (n := n) ((x, xs), rs) = (xs, mtailCols rs) := rfl

theorem mtranspose_succ {m n : Nat} (A : Mat m (n + 1)) :
    mtranspose A = (mheadCol A, mtranspose (mtailCols A)) := rfl

theorem mmMul_cons {m k n : Nat} (r : IVec k) (rs : Mat m k) (B : Mat k n) :
    mmMul (m := m + 1) (r, rs) B = (mvMul (mtranspose B) r, mmMul rs B) := rfl

theorem mfrobDot_cons {m n : Nat} (r1 r2 : IVec n) (rs1 rs2 : Mat m n) :
    mfrobDot (m := m + 1) (r1, rs1) (r2, rs2) = vdot r1 r2 + mfrobDot rs1 rs2 := rfl

theorem outerProd_cons {m n : Nat} (x : Int) (xs : IVec m) (v : IVec n) :
    outerProd (m := m + 1) (x, xs) v = (vscale x v, outerProd xs v) := rfl

theorem madd_comm {m n : Nat} (A B : Mat m n) : madd A B = madd B A := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [madd_cons, madd_cons, vadd_comm r1 r2, ih rs1 rs2]

theorem madd_assoc {m n : Nat} (A B C : Mat m n) : madd (madd A B) C = madd A (madd B C) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rcases C with ⟨r3, rs3⟩
      rw [madd_cons, madd_cons, madd_cons, madd_cons, vadd_assoc r1 r2 r3, ih rs1 rs2 rs3]

theorem madd_zero {m n : Nat} (A : Mat m n) : madd A (mzero m n) = A := by
  induction m with
  | zero =>
      cases A
      rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mzero_succ, madd_cons, vadd_zero r, ih rs]

theorem mzero_add {m n : Nat} (A : Mat m n) : madd (mzero m n) A = A := by
  rw [madd_comm, madd_zero]

theorem madd_neg {m n : Nat} (A : Mat m n) : madd A (mneg A) = mzero m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mneg_cons, madd_cons, mzero_succ, vadd_neg r, ih rs]

theorem msub_add_cancel {m n : Nat} (A B : Mat m n) : madd (msub A B) B = A := by
  unfold msub
  rw [madd_assoc, madd_comm (mneg B) B, madd_neg, madd_zero]

theorem meq_of_msub_eq_zero {m n : Nat} {A B : Mat m n} (h : msub A B = mzero m n) : A = B := by
  have h1 : madd (msub A B) B = madd (mzero m n) B := congrArg (fun t => madd t B) h
  rw [msub_add_cancel, mzero_add] at h1
  exact h1

theorem mscale_zero {m n : Nat} (A : Mat m n) : mscale 0 A = mzero m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mscale_cons, mzero_succ, vscale_zero r, ih rs]

theorem mscale_one {m n : Nat} (A : Mat m n) : mscale 1 A = A := by
  induction m with
  | zero =>
      cases A
      rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mscale_cons, vscale_one r, ih rs]

theorem mscale_add {m n : Nat} (c : Int) (A B : Mat m n) :
    mscale c (madd A B) = madd (mscale c A) (mscale c B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [madd_cons, mscale_cons, mscale_cons, mscale_cons, madd_cons,
          vscale_add c r1 r2, ih rs1 rs2]

theorem mscale_mul {m n : Nat} (a b : Int) (A : Mat m n) :
    mscale (a * b) A = mscale a (mscale b A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mscale_cons, mscale_cons, mscale_cons, vscale_mul a b r, ih rs]

theorem mvMul_zero {m n : Nat} (A : Mat m n) : mvMul A (vzero n) = vzero m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mvMul_cons, vzero_succ, vdot_zero_right r, ih rs]

theorem mvMul_add {m n : Nat} (A : Mat m n) (u v : IVec n) :
    mvMul A (vadd u v) = vadd (mvMul A u) (mvMul A v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mvMul_cons, mvMul_cons, mvMul_cons, vadd_cons, vdot_add_right r u v, ih rs]

theorem mvMul_neg {m n : Nat} (A : Mat m n) (v : IVec n) :
    mvMul A (vneg v) = vneg (mvMul A v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mvMul_cons, mvMul_cons, vneg_cons, vdot_neg_right r v, ih rs]

theorem mvMul_sub {m n : Nat} (A : Mat m n) (u v : IVec n) :
    mvMul A (vsub u v) = vsub (mvMul A u) (mvMul A v) := by
  unfold vsub
  rw [mvMul_add, mvMul_neg]

theorem mvMul_scale {m n : Nat} (A : Mat m n) (c : Int) (v : IVec n) :
    mvMul A (vscale c v) = vscale c (mvMul A v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mvMul_cons, mvMul_cons, vscale_cons, vdot_scale_right c r v, ih rs]

theorem mzero_mvMul {m n : Nat} (v : IVec n) : mvMul (mzero m n) v = vzero m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [mzero_succ, mvMul_cons, vzero_succ, vdot_zero_left v, ih]

theorem madd_mvMul {m n : Nat} (A B : Mat m n) (v : IVec n) :
    mvMul (madd A B) v = vadd (mvMul A v) (mvMul B v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [madd_cons, mvMul_cons, mvMul_cons, mvMul_cons, vadd_cons,
          vdot_add_left r1 r2 v, ih rs1 rs2]

theorem mscale_mvMul {m n : Nat} (c : Int) (A : Mat m n) (v : IVec n) :
    mvMul (mscale c A) v = vscale c (mvMul A v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mscale_cons, mvMul_cons, mvMul_cons, vscale_cons, vdot_scale_left c r v, ih rs]

theorem mvMul_prependZeroCol {m n : Nat} (A : Mat m n) (x : Int) (xs : IVec n) :
    mvMul (mprependZeroCol A) (x, xs) = mvMul A xs := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      show (0 * x + vdot r xs, mvMul (mprependZeroCol rs) (x, xs)) = (vdot r xs, mvMul rs xs)
      rw [int_zero_mul_af x, int_zero_add_af, ih rs]

theorem mId_mvMul {n : Nat} (v : IVec n) : mvMul (mId n) v = v := by
  induction n with
  | zero =>
      cases v
      rfl
  | succ n ih =>
      rcases v with ⟨x, xs⟩
      show (1 * x + vdot (vzero n) xs, mvMul (mprependZeroCol (mId n)) (x, xs)) = (x, xs)
      rw [int_one_mul_af x, vdot_zero_left xs, int_add_zero_af, mvMul_prependZeroCol, ih xs]

theorem mvMul_split_col {m n : Nat} (A : Mat m (n + 1)) (x : Int) (xs : IVec n) :
    mvMul A (x, xs) = vadd (vscale x (mheadCol A)) (mvMul (mtailCols A) xs) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨⟨a, as⟩, rs⟩
      rw [mvMul_cons, vdot_cons, mheadCol_cons, mtailCols_cons,
          vscale_cons, mvMul_cons, vadd_cons, int_mul_comm_af a x, ih rs]

theorem mvMul_vnil_eq_vzero {m : Nat} (A : Mat m 0) (v : IVec 0) : mvMul A v = vzero m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mvMul_cons, vzero_succ, ih rs]
      rfl

theorem vdot_mvMul_transpose {m n : Nat} (A : Mat m n) (u : IVec m) (v : IVec n) :
    vdot u (mvMul A v) = vdot (mvMul (mtranspose A) u) v := by
  induction n with
  | zero =>
      rw [mvMul_vnil_eq_vzero, vdot_zero_right]
      rfl
  | succ n ih =>
      rcases v with ⟨x, xs⟩
      rw [mvMul_split_col, vdot_add_right, vdot_scale_right, ih (mtailCols A) xs]
      rw [mtranspose_succ, mvMul_cons, vdot_cons, vdot_comm (mheadCol A) u,
          int_mul_comm_af (vdot u (mheadCol A)) x]

theorem mvMul_mmMul {m k n : Nat} (A : Mat m k) (B : Mat k n) (v : IVec n) :
    mvMul (mmMul A B) v = mvMul A (mvMul B v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mvMul_cons, mvMul_cons, ih rs, ← vdot_mvMul_transpose B r v]

theorem mheadCol_mmMul {m k n : Nat} (A : Mat m k) (B : Mat k (n + 1)) :
    mheadCol (mmMul A B) = mvMul A (mheadCol B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mtranspose_succ, mvMul_cons, mheadCol_cons, mvMul_cons,
          vdot_comm (mheadCol B) r, ih rs]

theorem mtailCols_mmMul {m k n : Nat} (A : Mat m k) (B : Mat k (n + 1)) :
    mtailCols (mmMul A B) = mmMul A (mtailCols B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mtranspose_succ, mvMul_cons, mtailCols_cons, mmMul_cons, ih rs]

theorem mheadCol_mtranspose {m n : Nat} (r : IVec n) (rs : Mat m n) :
    mheadCol (mtranspose (m := m + 1) (r, rs)) = r := by
  induction n with
  | zero =>
      cases r
      rfl
  | succ n ih =>
      rcases r with ⟨x, xs⟩
      rw [mtranspose_succ, mheadCol_cons, mtailCols_cons, mheadCol_cons, ih xs (mtailCols rs)]

theorem mtailCols_mtranspose {m n : Nat} (r : IVec n) (rs : Mat m n) :
    mtailCols (mtranspose (m := m + 1) (r, rs)) = mtranspose rs := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rcases r with ⟨x, xs⟩
      rw [mtranspose_succ, mheadCol_cons, mtailCols_cons, mtailCols_cons, mtranspose_succ,
          ih xs (mtailCols rs)]

theorem mtranspose_mtranspose {m n : Nat} (A : Mat m n) : mtranspose (mtranspose A) = A := by
  induction m with
  | zero =>
      cases A
      rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mtranspose_succ, mheadCol_mtranspose, mtailCols_mtranspose, ih rs]

theorem mtranspose_mmMul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    mtranspose (mmMul A B) = mmMul (mtranspose B) (mtranspose A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [mtranspose_succ, mheadCol_mmMul, mtailCols_mmMul, mtranspose_succ, mmMul_cons,
          mtranspose_mtranspose, ih (mtailCols B)]

theorem mmMul_assoc {m k p n : Nat} (A : Mat m k) (B : Mat k p) (C : Mat p n) :
    mmMul (mmMul A B) C = mmMul A (mmMul B C) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mmMul_cons, mmMul_cons, mtranspose_mmMul, mvMul_mmMul, ih rs]

theorem mmMul_zero_left {m k n : Nat} (B : Mat k n) : mmMul (mzero m k) B = mzero m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [mzero_succ, mmMul_cons, mzero_succ, mvMul_zero, ih]

theorem mheadCol_mzero (m n : Nat) : mheadCol (mzero m (n + 1)) = vzero m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [mzero_succ, vzero_succ, mheadCol_cons, vzero_succ, ih]

theorem mtailCols_mzero (m n : Nat) : mtailCols (mzero m (n + 1)) = mzero m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [mzero_succ, vzero_succ, mtailCols_cons, mzero_succ, ih]

theorem mtranspose_mzero (m n : Nat) : mtranspose (mzero m n) = mzero n m := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [mtranspose_succ, mzero_succ, mheadCol_mzero, mtailCols_mzero, ih]

theorem mmMul_zero_right {m k n : Nat} (A : Mat m k) : mmMul A (mzero k n) = mzero m n := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mzero_succ, mtranspose_mzero, mzero_mvMul, ih rs]

theorem mmMul_add_left {m k n : Nat} (A B : Mat m k) (C : Mat k n) :
    mmMul (madd A B) C = madd (mmMul A C) (mmMul B C) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [madd_cons, mmMul_cons, mmMul_cons, mmMul_cons, madd_cons,
          mvMul_add, ih rs1 rs2]

theorem mheadCol_madd {m n : Nat} (A B : Mat m (n + 1)) :
    mheadCol (madd A B) = vadd (mheadCol A) (mheadCol B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨⟨x, xs⟩, rs1⟩
      rcases B with ⟨⟨y, ys⟩, rs2⟩
      rw [madd_cons, vadd_cons, mheadCol_cons, mheadCol_cons, mheadCol_cons,
          vadd_cons, ih rs1 rs2]

theorem mtailCols_madd {m n : Nat} (A B : Mat m (n + 1)) :
    mtailCols (madd A B) = madd (mtailCols A) (mtailCols B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨⟨x, xs⟩, rs1⟩
      rcases B with ⟨⟨y, ys⟩, rs2⟩
      rw [madd_cons, vadd_cons, mtailCols_cons, mtailCols_cons, mtailCols_cons,
          madd_cons, ih rs1 rs2]

theorem mtranspose_madd {m n : Nat} (A B : Mat m n) :
    mtranspose (madd A B) = madd (mtranspose A) (mtranspose B) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [mtranspose_succ, mtranspose_succ, mtranspose_succ, madd_cons,
          mheadCol_madd, mtailCols_madd, ih (mtailCols A) (mtailCols B)]

theorem mmMul_add_right {m k n : Nat} (A : Mat m k) (B C : Mat k n) :
    mmMul A (madd B C) = madd (mmMul A B) (mmMul A C) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mmMul_cons, mmMul_cons, madd_cons, mtranspose_madd, madd_mvMul, ih rs]

theorem mheadCol_mscale {m n : Nat} (c : Int) (A : Mat m (n + 1)) :
    mheadCol (mscale c A) = vscale c (mheadCol A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨⟨x, xs⟩, rs⟩
      rw [mscale_cons, vscale_cons, mheadCol_cons, mheadCol_cons, vscale_cons, ih rs]

theorem mtailCols_mscale {m n : Nat} (c : Int) (A : Mat m (n + 1)) :
    mtailCols (mscale c A) = mscale c (mtailCols A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨⟨x, xs⟩, rs⟩
      rw [mscale_cons, vscale_cons, mtailCols_cons, mtailCols_cons, mscale_cons, ih rs]

theorem mtranspose_mscale {m n : Nat} (c : Int) (A : Mat m n) :
    mtranspose (mscale c A) = mscale c (mtranspose A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [mtranspose_succ, mtranspose_succ, mscale_cons,
          mheadCol_mscale, mtailCols_mscale, ih (mtailCols A)]

theorem mmMul_scale_left {m k n : Nat} (c : Int) (A : Mat m k) (B : Mat k n) :
    mmMul (mscale c A) B = mscale c (mmMul A B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mscale_cons, mmMul_cons, mmMul_cons, mscale_cons, mvMul_scale, ih rs]

theorem mmMul_scale_right {m k n : Nat} (c : Int) (A : Mat m k) (B : Mat k n) :
    mmMul A (mscale c B) = mscale c (mmMul A B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mmMul_cons, mscale_cons, mtranspose_mscale, mscale_mvMul, ih rs]

theorem mheadCol_mId (n : Nat) : mheadCol (mId (n + 1)) = vbasis n := by
  show (1, mheadCol (mprependZeroCol (mId n))) = (1, vzero n)
  have h0 : ∀ {p q : Nat} (M : Mat p q), mheadCol (mprependZeroCol M) = vzero p := by
    intro p q M
    induction p with
    | zero => rfl
    | succ p ih =>
        rcases M with ⟨r, rs⟩
        show (0, mheadCol (mprependZeroCol rs)) = (0, vzero p)
        rw [ih rs]
  rw [h0]

theorem mtailCols_mId (n : Nat) : mtailCols (mId (n + 1)) = (vzero n, mId n) := by
  show (vzero n, mtailCols (mprependZeroCol (mId n))) = (vzero n, mId n)
  have h1 : ∀ {p q : Nat} (M : Mat p q), mtailCols (mprependZeroCol M) = M := by
    intro p q M
    induction p with
    | zero =>
        cases M
        rfl
    | succ p ih =>
        rcases M with ⟨r, rs⟩
        show (r, mtailCols (mprependZeroCol rs)) = (r, rs)
        rw [ih rs]
  rw [h1]

theorem mtranspose_mId (n : Nat) : mtranspose (mId n) = mId n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [mtranspose_succ, mheadCol_mId, mtailCols_mId]
      have hp : ∀ {p q : Nat} (M : Mat p q),
          mtranspose (m := p + 1) (vzero q, M) = mprependZeroCol (mtranspose M) := by
        intro p q M
        induction q with
        | zero => rfl
        | succ q ihq =>
            rw [mtranspose_succ, mtranspose_succ, vzero_succ, mheadCol_cons, mtailCols_cons]
            show ((0, mheadCol M), mtranspose (m := p + 1) (vzero q, mtailCols M)) =
                 ((0, mheadCol M), mprependZeroCol (mtranspose (mtailCols M)))
            rw [ihq (mtailCols M)]
      rw [hp, ih]
      rfl

theorem mmMul_mId_right {m n : Nat} (A : Mat m n) : mmMul A (mId n) = A := by
  induction m with
  | zero =>
      cases A
      rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      rw [mmMul_cons, mtranspose_mId, mId_mvMul, ih rs]

theorem mfrobDot_comm {m n : Nat} (A B : Mat m n) : mfrobDot A B = mfrobDot B A := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [mfrobDot_cons, mfrobDot_cons, vdot_comm r1 r2, ih rs1 rs2]

theorem mfrobDot_zero_left {m n : Nat} (B : Mat m n) : mfrobDot (mzero m n) B = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases B with ⟨r, rs⟩
      rw [mzero_succ, mfrobDot_cons, vdot_zero_left r, int_zero_add_af, ih rs]

theorem mfrobDot_zero_right {m n : Nat} (A : Mat m n) : mfrobDot A (mzero m n) = 0 := by
  rw [mfrobDot_comm, mfrobDot_zero_left]

theorem mfrobDot_add_left {m n : Nat} (A B C : Mat m n) :
    mfrobDot (madd A B) C = mfrobDot A C + mfrobDot B C := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rcases C with ⟨r3, rs3⟩
      rw [madd_cons, mfrobDot_cons, mfrobDot_cons, mfrobDot_cons,
          vdot_add_left r1 r2 r3, ih rs1 rs2 rs3,
          int_add_four_swap (vdot r1 r3) (vdot r2 r3) (mfrobDot rs1 rs3) (mfrobDot rs2 rs3)]

theorem mfrobDot_add_right {m n : Nat} (A B C : Mat m n) :
    mfrobDot A (madd B C) = mfrobDot A B + mfrobDot A C := by
  rw [mfrobDot_comm A (madd B C), mfrobDot_add_left, mfrobDot_comm B A, mfrobDot_comm C A]

theorem mfrobDot_scale_left {m n : Nat} (c : Int) (A B : Mat m n) :
    mfrobDot (mscale c A) B = c * mfrobDot A B := by
  induction m with
  | zero => exact (int_mul_zero_af c).symm
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [mscale_cons, mfrobDot_cons, mfrobDot_cons, vdot_scale_left c r1 r2, ih rs1 rs2,
          ← int_mul_add_af]

theorem mfrobDot_scale_right {m n : Nat} (c : Int) (A B : Mat m n) :
    mfrobDot A (mscale c B) = c * mfrobDot A B := by
  rw [mfrobDot_comm, mfrobDot_scale_left, mfrobDot_comm]

theorem mfrobSq_nonneg {m n : Nat} (A : Mat m n) : (0 : Int) ≤ mfrobSq A := by
  induction m with
  | zero => exact int_le_refl_af 0
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      show (0 : Int) ≤ vnormSq r + mfrobSq rs
      exact int_nonneg_add_af (vnormSq_nonneg r) (ih rs)

theorem mfrobSq_eq_zero_imp {m n : Nat} {A : Mat m n} (h : mfrobSq A = 0) : A = mzero m n := by
  induction m with
  | zero =>
      cases A
      rfl
  | succ m ih =>
      rcases A with ⟨r, rs⟩
      have hr : vnormSq r + mfrobSq rs = 0 := h
      have hr0 : vnormSq r = 0 := int_sum_nonneg_eq_zero_left (vnormSq_nonneg r) (mfrobSq_nonneg rs) hr
      have hrs0 : mfrobSq rs = 0 :=
        int_sum_nonneg_eq_zero_right (vnormSq_nonneg r) (mfrobSq_nonneg rs) hr
      rw [mzero_succ, vnormSq_eq_zero_imp hr0, ih hrs0]

theorem mfrobSq_pos_of_ne_zero {m n : Nat} {A : Mat m n} (hA : A ≠ mzero m n) :
    (0 : Int) < mfrobSq A := by
  rcases int_nonneg_iff_exists_ofNat (mfrobSq_nonneg A) with ⟨k, hk⟩
  cases k with
  | zero => exact False.elim (hA (mfrobSq_eq_zero_imp hk))
  | succ p =>
      rw [hk]
      exact int_lt_of_exists_succ (k := p) (int_zero_add_af _).symm

theorem mfrobDot_split_col {m n : Nat} (A B : Mat m (n + 1)) :
    mfrobDot A B = vdot (mheadCol A) (mheadCol B) + mfrobDot (mtailCols A) (mtailCols B) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨⟨x, xs⟩, rs1⟩
      rcases B with ⟨⟨y, ys⟩, rs2⟩
      rw [mfrobDot_cons, vdot_cons, mheadCol_cons, mheadCol_cons,
          mtailCols_cons, mtailCols_cons, vdot_cons, mfrobDot_cons, ih rs1 rs2,
          int_add_four_swap (x * y) (vdot xs ys) (vdot (mheadCol rs1) (mheadCol rs2))
              (mfrobDot (mtailCols rs1) (mtailCols rs2))]

theorem mfrobDot_zero_cols {m : Nat} (A B : Mat m 0) : mfrobDot A B = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases A with ⟨r1, rs1⟩
      rcases B with ⟨r2, rs2⟩
      rw [mfrobDot_cons, ih rs1 rs2]
      rfl

theorem mfrobDot_mmMul_adj {m k n : Nat} (A : Mat m k) (W : Mat m n) (E : Mat k n) :
    mfrobDot W (mmMul A E) = mfrobDot (mmMul (mtranspose A) W) E := by
  induction n with
  | zero => rw [mfrobDot_zero_cols, mfrobDot_zero_cols]
  | succ n ih =>
      rw [mfrobDot_split_col W (mmMul A E), mfrobDot_split_col (mmMul (mtranspose A) W) E]
      rw [mheadCol_mmMul, mtailCols_mmMul, mheadCol_mmMul, mtailCols_mmMul]
      rw [vdot_mvMul_transpose A (mheadCol W) (mheadCol E), ih (mtailCols W) (mtailCols E)]

theorem mfrobDot_mmMul_symm {n k : Nat} {A : Mat n n} (hsym : mtranspose A = A)
    (W E : Mat n k) : mfrobDot W (mmMul A E) = mfrobDot E (mmMul A W) := by
  rw [mfrobDot_mmMul_adj A W E, hsym, mfrobDot_comm]

theorem gramMat_quad_eq_normSq {k n : Nat} (X : Mat k n) (v : IVec n) :
    vdot v (mvMul (gramMat X) v) = vnormSq (mvMul X v) := by
  unfold gramMat
  rw [mvMul_mmMul, vdot_mvMul_transpose (mtranspose X) v (mvMul X v), mtranspose_mtranspose]
  rfl

theorem gramMat_psd {k n : Nat} (X : Mat k n) (v : IVec n) :
    (0 : Int) ≤ vdot v (mvMul (gramMat X) v) := by
  rw [gramMat_quad_eq_normSq]
  exact vnormSq_nonneg (mvMul X v)

theorem gramMat_kernel_imp_data_kernel {k n : Nat} (X : Mat k n) {v : IVec n}
    (h : mvMul (gramMat X) v = vzero n) : mvMul X v = vzero k := by
  have h0 : vnormSq (mvMul X v) = 0 := by
    rw [← gramMat_quad_eq_normSq X v, h, vdot_zero_right]
  exact vnormSq_eq_zero_imp h0

theorem gramMat_symm {k n : Nat} (X : Mat k n) : mtranspose (gramMat X) = gramMat X := by
  unfold gramMat
  rw [mtranspose_mmMul, mtranspose_mtranspose]

theorem ridgeMat_symm {k1 k2 n : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n) (lam alp : Int) :
    mtranspose (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) =
    ridgeMat (gramMat X_b) (gramMat X_f) lam alp := by
  unfold ridgeMat
  rw [mtranspose_madd, mtranspose_madd, mtranspose_mscale, mtranspose_mscale,
      gramMat_symm X_b, gramMat_symm X_f, mtranspose_mId]

theorem ridgeMat_quad_lower_bound {k1 k2 n : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (v : IVec n) :
    alp * vnormSq v ≤ vdot v (mvMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) v) := by
  unfold ridgeMat
  rw [madd_mvMul, madd_mvMul, mscale_mvMul, mscale_mvMul, mId_mvMul,
      vdot_add_right, vdot_add_right, vdot_scale_right, vdot_scale_right]
  have hb : (0 : Int) ≤ vdot v (mvMul (gramMat X_b) v) := gramMat_psd X_b v
  have hf : (0 : Int) ≤ lam * vdot v (mvMul (gramMat X_f) v) :=
    int_nonneg_mul_af hlam (gramMat_psd X_f v)
  have hsum : (0 : Int) ≤ vdot v (mvMul (gramMat X_b) v) + lam * vdot v (mvMul (gramMat X_f) v) :=
    int_nonneg_add_af hb hf
  rw [int_add_comm_af (vdot v (mvMul (gramMat X_b) v) + lam * vdot v (mvMul (gramMat X_f) v))
      (alp * vdot v v)]
  exact int_add_le_of_nonneg_right hsum

theorem matQuad_split_col {n k : Nat} (A : Mat n n) (W : Mat n (k + 1)) :
    matQuad A W = vdot (mheadCol W) (mvMul A (mheadCol W)) + matQuad A (mtailCols W) := by
  unfold matQuad
  rw [mfrobDot_split_col W (mmMul A W), mheadCol_mmMul, mtailCols_mmMul]

theorem matQuad_ridge_lower_bound {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (W : Mat n k) :
    alp * mfrobSq W ≤ matQuad (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) W := by
  induction k with
  | zero =>
      unfold matQuad mfrobSq
      rw [mfrobDot_zero_cols, mfrobDot_zero_cols, int_mul_zero_af]
      exact int_le_refl_af 0
  | succ k ih =>
      rw [matQuad_split_col]
      have hsq : mfrobSq W = vnormSq (mheadCol W) + mfrobSq (mtailCols W) :=
        mfrobDot_split_col W W
      rw [hsq, int_mul_add_af]
      exact int_add_le_add_af (ridgeMat_quad_lower_bound X_b X_f hlam (mheadCol W))
        (ih (mtailCols W))

theorem matQuad_ridge_nonneg {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) ≤ alp) (W : Mat n k) :
    (0 : Int) ≤ matQuad (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) W :=
  int_le_trans_af (int_nonneg_mul_af halp (mfrobSq_nonneg W))
    (matQuad_ridge_lower_bound X_b X_f hlam W)

theorem matQuad_ridge_pos {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {W : Mat n k} (hW : W ≠ mzero n k) :
    (0 : Int) < matQuad (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) W :=
  int_lt_of_lt_of_le_af (int_mul_pos_of_pos_af halp (mfrobSq_pos_of_ne_zero hW))
    (matQuad_ridge_lower_bound X_b X_f hlam W)

def ledoitWolfMat {n : Nat} (G_b : Mat n n) (s t mu : Int) : Mat n n :=
  madd (mscale (s - t) G_b) (mscale (t * mu) (mId n))

theorem ledoitWolf_quad_pos {k n : Nat} (X_b : Mat k n) {s t mu : Int}
    (hts : t ≤ s) (ht : (0 : Int) < t) (hmu : (0 : Int) < mu)
    {v : IVec n} (hv : v ≠ vzero n) :
    (0 : Int) < vdot v (mvMul (ledoitWolfMat (gramMat X_b) s t mu) v) := by
  unfold ledoitWolfMat
  rw [madd_mvMul, mscale_mvMul, mscale_mvMul, mId_mvMul,
      vdot_add_right, vdot_scale_right, vdot_scale_right]
  have h1 : (0 : Int) ≤ (s - t) * vdot v (mvMul (gramMat X_b) v) :=
    int_nonneg_mul_af (int_le_neg_sub hts) (gramMat_psd X_b v)
  have h2 : (0 : Int) < (t * mu) * vnormSq v :=
    int_mul_pos_of_pos_af (int_mul_pos_of_pos_af ht hmu) (vnormSq_pos_of_ne_zero hv)
  have h3 : (t * mu) * vnormSq v ≤
            (s - t) * vdot v (mvMul (gramMat X_b) v) + (t * mu) * vnormSq v := by
    rw [int_add_comm_af]
    exact int_add_le_of_nonneg_right h1
  exact int_lt_of_lt_of_le_af h2 h3

/-! ## Section 5 (Family 1): Gauge-Aligned Nullspace Compilation & Spectral Overlap Obstruction -/

def compiledWeight {d_out d_in : Nat} (dW_raw : Mat d_out d_in) (P_null : Mat d_in d_in) :
    Mat d_out d_in :=
  mmMul dW_raw P_null

def gaugeRawUpdate {d_out d_in k_out k_in : Nat}
    (Phi_out : Mat d_out k_out) (T_math : Mat k_out k_in) (Phi_in_pinv : Mat k_in d_in) :
    Mat d_out d_in :=
  mmMul (mmMul Phi_out T_math) Phi_in_pinv

theorem compiled_benign_gram_zero {d_out d_in : Nat}
    (dW_raw : Mat d_out d_in) (P_null G_b : Mat d_in d_in)
    (hnull : mmMul P_null G_b = mzero d_in d_in) :
    mmMul (compiledWeight dW_raw P_null) G_b = mzero d_out d_in := by
  unfold compiledWeight
  rw [mmMul_assoc, hnull, mmMul_zero_right]

theorem compiled_benign_vec_zero {d_out d_in : Nat}
    (dW_raw : Mat d_out d_in) (P_null : Mat d_in d_in) (x_b : IVec d_in)
    (hnull : mvMul P_null x_b = vzero d_in) :
    mvMul (compiledWeight dW_raw P_null) x_b = vzero d_out := by
  unfold compiledWeight
  rw [mvMul_mmMul, hnull, mvMul_zero]

theorem compiled_benign_drift_sq_zero {d_out d_in : Nat}
    (dW_raw : Mat d_out d_in) (P_null : Mat d_in d_in) (x_b : IVec d_in)
    (hnull : mvMul P_null x_b = vzero d_in) :
    vnormSq (mvMul (compiledWeight dW_raw P_null) x_b) = 0 := by
  rw [compiled_benign_vec_zero dW_raw P_null x_b hnull, vnormSq_vzero]

theorem compiled_math_exact_recovery {d_out d_in k_out k_in : Nat}
    (Phi_out : Mat d_out k_out) (T_math : Mat k_out k_in)
    (Phi_in_pinv : Mat k_in d_in) (Phi_in : Mat d_in k_in)
    (P_null : Mat d_in d_in) (s t : Int)
    (hdisjoint : mmMul P_null Phi_in = mscale s Phi_in)
    (hpinv : mmMul Phi_in_pinv Phi_in = mscale t (mId k_in)) :
    mmMul (compiledWeight (gaugeRawUpdate Phi_out T_math Phi_in_pinv) P_null) Phi_in =
    mscale (s * t) (mmMul Phi_out T_math) := by
  unfold compiledWeight gaugeRawUpdate
  rw [mmMul_assoc (mmMul (mmMul Phi_out T_math) Phi_in_pinv) P_null Phi_in, hdisjoint]
  rw [mmMul_scale_right, mmMul_assoc (mmMul Phi_out T_math) Phi_in_pinv Phi_in, hpinv]
  rw [mmMul_scale_right, mmMul_mId_right, ← mscale_mul]

theorem compiled_math_vec_exact {d_out d_in k_out k_in : Nat}
    (Phi_out : Mat d_out k_out) (T_math : Mat k_out k_in)
    (Phi_in_pinv : Mat k_in d_in) (Phi_in : Mat d_in k_in)
    (P_null : Mat d_in d_in) (s t : Int)
    (hdisjoint : mmMul P_null Phi_in = mscale s Phi_in)
    (hpinv : mmMul Phi_in_pinv Phi_in = mscale t (mId k_in))
    (u : IVec k_in) :
    mvMul (compiledWeight (gaugeRawUpdate Phi_out T_math Phi_in_pinv) P_null) (mvMul Phi_in u) =
    vscale (s * t) (mvMul Phi_out (mvMul T_math u)) := by
  rw [← mvMul_mmMul,
      compiled_math_exact_recovery Phi_out T_math Phi_in_pinv Phi_in P_null s t hdisjoint hpinv,
      mscale_mvMul, mvMul_mmMul]

theorem compiled_gauge_equivariance {d_out d_in k_out k_in : Nat}
    (Phi_out : Mat d_out k_out) (T_math : Mat k_out k_in)
    (Phi_in_pinv : Mat k_in d_in) (Q Q_inv : Mat k_in k_in)
    (P_null : Mat d_in d_in) (s : Int)
    (hQ : mmMul Q Q_inv = mscale s (mId k_in)) :
    compiledWeight (gaugeRawUpdate Phi_out (mmMul T_math Q) (mmMul Q_inv Phi_in_pinv)) P_null =
    mscale s (compiledWeight (gaugeRawUpdate Phi_out T_math Phi_in_pinv) P_null) := by
  unfold compiledWeight gaugeRawUpdate
  rw [← mmMul_assoc Phi_out T_math Q]
  rw [mmMul_assoc (mmMul Phi_out T_math) Q (mmMul Q_inv Phi_in_pinv)]
  rw [← mmMul_assoc Q Q_inv Phi_in_pinv, hQ, mmMul_scale_left]
  have hidL : ∀ {p q : Nat} (M : Mat p q), mmMul (mId p) M = M := by
    intro p q M
    have ht : mtranspose (mmMul (mId p) M) = mtranspose M := by
      rw [mtranspose_mmMul, mtranspose_mId, mmMul_mId_right]
    have ht2 := congrArg mtranspose ht
    rw [mtranspose_mtranspose, mtranspose_mtranspose] at ht2
    exact ht2
  rw [hidL, mmMul_scale_right, mmMul_scale_left]

theorem compiled_simultaneous_zero_benign_and_exact_math {d_out d_in k_out k_in : Nat}
    (Phi_out : Mat d_out k_out) (T_math : Mat k_out k_in)
    (Phi_in_pinv : Mat k_in d_in) (Phi_in : Mat d_in k_in)
    (P_null G_b : Mat d_in d_in) (s t : Int)
    (hnull : mmMul P_null G_b = mzero d_in d_in)
    (hdisjoint : mmMul P_null Phi_in = mscale s Phi_in)
    (hpinv : mmMul Phi_in_pinv Phi_in = mscale t (mId k_in)) :
    mmMul (compiledWeight (gaugeRawUpdate Phi_out T_math Phi_in_pinv) P_null) G_b = mzero d_out d_in ∧
    mmMul (compiledWeight (gaugeRawUpdate Phi_out T_math Phi_in_pinv) P_null) Phi_in =
      mscale (s * t) (mmMul Phi_out T_math) :=
  ⟨compiled_benign_gram_zero _ P_null G_b hnull,
   compiled_math_exact_recovery Phi_out T_math Phi_in_pinv Phi_in P_null s t hdisjoint hpinv⟩

theorem benign_invariant_vanishes_on_range {d_out d_in : Nat}
    (dW : Mat d_out d_in) (G_b : Mat d_in d_in) (z : IVec d_in)
    (hinv : mmMul dW G_b = mzero d_out d_in) :
    mvMul dW (mvMul G_b z) = vzero d_out := by
  rw [← mvMul_mmMul, hinv, mzero_mvMul]

theorem spectral_overlap_irreducible_error {d_out d_in : Nat}
    (dW : Mat d_out d_in) (G_b : Mat d_in d_in) (z : IVec d_in) (y_target : IVec d_out)
    (hinv : mmMul dW G_b = mzero d_out d_in) :
    vnormSq (vsub (mvMul dW (mvMul G_b z)) y_target) = vnormSq y_target := by
  rw [benign_invariant_vanishes_on_range dW G_b z hinv]
  unfold vsub
  rw [vzero_add]
  unfold vnormSq
  rw [vdot_neg_left, vdot_neg_right, int_neg_neg_af]

theorem spectral_overlap_irreducible_error_pos {d_out d_in : Nat}
    (dW : Mat d_out d_in) (G_b : Mat d_in d_in) (z : IVec d_in) (y_target : IVec d_out)
    (hinv : mmMul dW G_b = mzero d_out d_in) (hy : y_target ≠ vzero d_out) :
    (0 : Int) < vnormSq (vsub (mvMul dW (mvMul G_b z)) y_target) := by
  rw [spectral_overlap_irreducible_error dW G_b z y_target hinv]
  exact vnormSq_pos_of_ne_zero hy

theorem spectral_overlap_pareto_tradeoff {d_out d_in : Nat}
    (dW : Mat d_out d_in) (v_par : IVec d_in) (y_target : IVec d_out) :
    vnormSq y_target ≤
    2 * (vnormSq (mvMul dW v_par) + vnormSq (vsub (mvMul dW v_par) y_target)) :=
  vnormSq_pareto_lower_bound (mvMul dW v_par) y_target

theorem spectral_overlap_strict_pareto_pos {d_out d_in : Nat}
    (dW : Mat d_out d_in) (v_par : IVec d_in) (y_target : IVec d_out)
    (hy : y_target ≠ vzero d_out) :
    (0 : Int) < vnormSq (mvMul dW v_par) + vnormSq (vsub (mvMul dW v_par) y_target) := by
  have hpos : (0 : Int) < vnormSq y_target := vnormSq_pos_of_ne_zero hy
  have hle : vnormSq y_target ≤
      2 * (vnormSq (mvMul dW v_par) + vnormSq (vsub (mvMul dW v_par) y_target)) :=
    spectral_overlap_pareto_tradeoff dW v_par y_target
  have h2pos : (0 : Int) <
      2 * (vnormSq (mvMul dW v_par) + vnormSq (vsub (mvMul dW v_par) y_target)) :=
    int_lt_of_lt_of_le_af hpos hle
  have hnn : (0 : Int) ≤ vnormSq (mvMul dW v_par) + vnormSq (vsub (mvMul dW v_par) y_target) :=
    int_nonneg_add_af (vnormSq_nonneg _) (vnormSq_nonneg _)
  rcases int_nonneg_iff_exists_ofNat hnn with ⟨k, hk⟩
  cases k with
  | zero =>
      rw [hk] at h2pos
      change (0 : Int) < 0 at h2pos
      rcases int_lt_iff_exists_succ h2pos with ⟨m, hm⟩
      rw [int_zero_add_af] at hm
      cases hm
  | succ p =>
      rw [hk]
      exact int_lt_of_exists_succ (k := p) (int_zero_add_af _).symm

def e2_0 : IVec 2 := (1, (0, ()))
def e2_1 : IVec 2 := (0, (1, ()))
def G_benign_2x2 : Mat 2 2 := (e2_0, (vzero 2, ()))
def P_null_2x2 : Mat 2 2 := (vzero 2, (e2_1, ()))

theorem overlap_obstruction_constructive_witness :
    (∀ dW : Mat 2 2, mmMul dW G_benign_2x2 = mzero 2 2 →
      vnormSq (vsub (mvMul dW e2_0) e2_0) = 1) ∧
    (∀ dW : Mat 2 2,
      (1 : Int) ≤ 2 * (vnormSq (mvMul dW e2_0) + vnormSq (vsub (mvMul dW e2_0) e2_0))) := by
  have he0 : mvMul G_benign_2x2 e2_0 = e2_0 := rfl
  constructor
  · intro dW hinv
    have h1 := spectral_overlap_irreducible_error dW G_benign_2x2 e2_0 e2_0 hinv
    rw [he0] at h1
    exact h1
  · intro dW
    exact spectral_overlap_pareto_tradeoff dW e2_0 e2_0

theorem disjoint_gauge_constructive_witness :
    mmMul P_null_2x2 G_benign_2x2 = mzero 2 2 ∧
    mvMul (compiledWeight (mId 2) P_null_2x2) e2_0 = vzero 2 ∧
    mvMul (compiledWeight (mId 2) P_null_2x2) e2_1 = e2_1 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Section 6 (Family 2): Closed-Form Verifier-Covariance Optimality (Delta W*) -/

def verifierContrast {n k : Nat} (C_pos C_neg : Mat n k) (gamma : Int) : Mat n k :=
  msub C_pos (mscale gamma C_neg)

def verifierObj {n k : Nat} (A : Mat n n) (B W : Mat n k) : Int :=
  matQuad A W - 2 * mfrobDot W B

def verifierMargin {n k : Nat} (B W : Mat n k) : Int :=
  mfrobDot W B

theorem verifierObj_zero {n k : Nat} (A : Mat n n) (B : Mat n k) :
    verifierObj A B (mzero n k) = 0 := by
  unfold verifierObj matQuad
  rw [mfrobDot_zero_left, mfrobDot_zero_left, int_mul_zero_af, int_sub_self_af]

theorem matQuad_add_symm {n k : Nat} {A : Mat n n} (hsym : mtranspose A = A)
    (W E : Mat n k) :
    matQuad A (madd W E) = matQuad A W + 2 * mfrobDot E (mmMul A W) + matQuad A E := by
  unfold matQuad
  rw [mmMul_add_right, mfrobDot_add_left, mfrobDot_add_right, mfrobDot_add_right]
  rw [mfrobDot_mmMul_symm hsym W E, int_two_mul_eq_add]
  calc
    (mfrobDot W (mmMul A W) + mfrobDot E (mmMul A W)) +
        (mfrobDot E (mmMul A W) + mfrobDot E (mmMul A E))
        = mfrobDot W (mmMul A W) +
          (mfrobDot E (mmMul A W) + (mfrobDot E (mmMul A W) + mfrobDot E (mmMul A E))) :=
          int_add_assoc_af _ _ _
    _ = mfrobDot W (mmMul A W) +
          ((mfrobDot E (mmMul A W) + mfrobDot E (mmMul A W)) + mfrobDot E (mmMul A E)) := by
          rw [← int_add_assoc_af (mfrobDot E (mmMul A W)) (mfrobDot E (mmMul A W))
              (mfrobDot E (mmMul A E))]
    _ = (mfrobDot W (mmMul A W) + (mfrobDot E (mmMul A W) + mfrobDot E (mmMul A W))) +
          mfrobDot E (mmMul A E) := (int_add_assoc_af _ _ _).symm

theorem verifierObj_square_completion {n k : Nat} {A : Mat n n} {B Wstar : Mat n k}
    (hsym : mtranspose A = A) (hnorm : mmMul A Wstar = B) (E : Mat n k) :
    verifierObj A B (madd Wstar E) = verifierObj A B Wstar + matQuad A E := by
  unfold verifierObj
  rw [matQuad_add_symm hsym Wstar E, hnorm, mfrobDot_add_left, int_mul_add_af]
  rw [int_sub_eq_add_neg_af, int_sub_eq_add_neg_af, int_neg_add_distrib]
  calc
    ((matQuad A Wstar + 2 * mfrobDot E B) + matQuad A E) +
        (-(2 * mfrobDot Wstar B) + -(2 * mfrobDot E B))
        = ((matQuad A Wstar + matQuad A E) + 2 * mfrobDot E B) +
          (-(2 * mfrobDot Wstar B) + -(2 * mfrobDot E B)) := by
          rw [int_add_assoc_af (matQuad A Wstar) (2 * mfrobDot E B) (matQuad A E),
              int_add_comm_af (2 * mfrobDot E B) (matQuad A E),
              ← int_add_assoc_af (matQuad A Wstar) (matQuad A E) (2 * mfrobDot E B)]
    _ = ((matQuad A Wstar + matQuad A E) + -(2 * mfrobDot Wstar B)) +
          (2 * mfrobDot E B + -(2 * mfrobDot E B)) :=
          int_add_four_swap _ _ _ _
    _ = (matQuad A Wstar + matQuad A E) + -(2 * mfrobDot Wstar B) := by
          rw [int_add_neg_af, int_add_zero_af]
    _ = (matQuad A Wstar + -(2 * mfrobDot Wstar B)) + matQuad A E := by
          rw [int_add_assoc_af (matQuad A Wstar) (matQuad A E) (-(2 * mfrobDot Wstar B)),
              int_add_comm_af (matQuad A E) (-(2 * mfrobDot Wstar B)),
              ← int_add_assoc_af (matQuad A Wstar) (-(2 * mfrobDot Wstar B)) (matQuad A E)]

theorem verifierObj_global_min_shift {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) ≤ alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    (E : Mat n k) :
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar ≤
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B (madd Wstar E) := by
  rw [verifierObj_square_completion (ridgeMat_symm X_b X_f lam alp) hnorm E]
  exact int_add_le_of_nonneg_right (matQuad_ridge_nonneg X_b X_f hlam halp E)

theorem verifierObj_global_min_all {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) ≤ alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    (W : Mat n k) :
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar ≤
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B W := by
  have hW : madd Wstar (msub W Wstar) = W := by
    rw [madd_comm, msub_add_cancel]
  rw [← hW]
  exact verifierObj_global_min_shift X_b X_f hlam halp hnorm (msub W Wstar)

theorem verifierObj_strict_min_all {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    {W : Mat n k} (hne : W ≠ Wstar) :
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar <
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B W := by
  have hW : madd Wstar (msub W Wstar) = W := by
    rw [madd_comm, msub_add_cancel]
  have hEne : msub W Wstar ≠ mzero n k := by
    intro h0
    exact hne (meq_of_msub_eq_zero h0)
  rw [← hW, verifierObj_square_completion (ridgeMat_symm X_b X_f lam alp) hnorm (msub W Wstar)]
  exact int_add_lt_of_pos_right (matQuad_ridge_pos X_b X_f hlam halp hEne)

theorem verifierObj_unique_minimizer {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {B W1 W2 : Mat n k}
    (h1 : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) W1 = B)
    (h2 : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) W2 = B) :
    W1 = W2 := by
  have hsub : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) (msub W1 W2) = mzero n k := by
    unfold msub
    rw [mmMul_add_right, h1]
    have hm1 : ∀ {p q : Nat} (M : Mat p q), mneg M = mscale (-1) M := by
      intro p q M
      induction p with
      | zero => rfl
      | succ p ih =>
          rcases M with ⟨r, rs⟩
          rw [mneg_cons, mscale_cons, ih rs]
          have hv : ∀ {d : Nat} (v : IVec d), vneg v = vscale (-1) v := by
            intro d v
            induction d with
            | zero => rfl
            | succ d ihv =>
                rcases v with ⟨x, xs⟩
                rw [vneg_cons, vscale_cons, int_neg_mul_af, int_one_mul_af, ihv xs]
          rw [hv]
    rw [hm1 W2, mmMul_scale_right, ← hm1, h2, madd_neg]
  have hq0 : matQuad (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) (msub W1 W2) = 0 := by
    unfold matQuad
    rw [hsub, mfrobDot_zero_right]
  have hle := matQuad_ridge_lower_bound (alp := alp) X_b X_f hlam (msub W1 W2)
  rw [hq0] at hle
  rcases int_nonneg_iff_exists_ofNat (mfrobSq_nonneg (msub W1 W2)) with ⟨m, hm⟩
  cases m with
  | zero => exact meq_of_msub_eq_zero (mfrobSq_eq_zero_imp hm)
  | succ p =>
      have hpos : (0 : Int) < alp * mfrobSq (msub W1 W2) := by
        rw [hm]
        exact int_mul_pos_of_pos_af halp (int_lt_of_exists_succ (k := p) (int_zero_add_af _).symm)
      have hlt0 : (0 : Int) < 0 := int_lt_of_lt_of_le_af hpos hle
      rcases int_lt_iff_exists_succ hlt0 with ⟨q, hq⟩
      rw [int_zero_add_af] at hq
      cases hq

theorem verifierMargin_at_opt_eq_quad {n k : Nat} {A : Mat n n} {B Wstar : Mat n k}
    (hnorm : mmMul A Wstar = B) :
    verifierMargin B Wstar = matQuad A Wstar := by
  unfold verifierMargin matQuad
  rw [hnorm]

theorem verifierObj_at_opt_eq_neg_quad {n k : Nat} {A : Mat n n} {B Wstar : Mat n k}
    (hnorm : mmMul A Wstar = B) :
    verifierObj A B Wstar = -(matQuad A Wstar) := by
  unfold verifierObj matQuad
  rw [hnorm, int_two_mul_eq_add, int_sub_eq_add_neg_af, int_neg_add_distrib,
      ← int_add_assoc_af, int_add_neg_af, int_zero_add_af]

theorem verifierOpt_ne_zero_of_contrast_ne_zero {n k : Nat} {A : Mat n n} {B Wstar : Mat n k}
    (hnorm : mmMul A Wstar = B) (hB : B ≠ mzero n k) :
    Wstar ≠ mzero n k := by
  intro h0
  rw [h0, mmMul_zero_right] at hnorm
  exact hB hnorm.symm

theorem verifierMargin_strict_gain {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    (hB : B ≠ mzero n k) :
    (0 : Int) < verifierMargin B Wstar := by
  rw [verifierMargin_at_opt_eq_quad hnorm]
  exact matQuad_ridge_pos X_b X_f hlam halp (verifierOpt_ne_zero_of_contrast_ne_zero hnorm hB)

theorem verifierMargin_alpha_lower_bound {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B) :
    alp * mfrobSq Wstar ≤ verifierMargin B Wstar := by
  rw [verifierMargin_at_opt_eq_quad hnorm]
  exact matQuad_ridge_lower_bound X_b X_f hlam Wstar

theorem verifierObj_strictly_improves_base {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    (hB : B ≠ mzero n k) :
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar <
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B (mzero n k) :=
  verifierObj_strict_min_all X_b X_f hlam halp hnorm
    (fun h => verifierOpt_ne_zero_of_contrast_ne_zero hnorm hB h.symm)

theorem verifierObj_dominates_one_step_gd {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) ≤ alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    (eta : Int) :
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar ≤
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B (mscale eta B) :=
  verifierObj_global_min_all X_b X_f hlam halp hnorm (mscale eta B)

theorem verifierObj_strictly_dominates_mismatched_gd {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    (eta : Int)
    (hmis : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) (mscale eta B) ≠ B) :
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar <
    verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B (mscale eta B) := by
  apply verifierObj_strict_min_all X_b X_f hlam halp hnorm
  intro heq
  rw [heq] at hmis
  exact hmis hnorm

def verifierObjRat {n k : Nat} (A : Mat n n) (B W : Mat n k) (s : Int) (hs : (0 : Int) < s) :
    RatPair :=
  ⟨verifierObj A B W, 2 * s, int_mul_pos_of_pos_af int_zero_lt_two_af hs⟩

theorem verifierObjRat_strict_min {k1 k2 n k : Nat} (X_b : Mat k1 n) (X_f : Mat k2 n)
    {lam alp : Int} (hlam : (0 : Int) ≤ lam) (halp : (0 : Int) < alp)
    {B Wstar : Mat n k}
    (hnorm : mmMul (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) Wstar = B)
    {W : Mat n k} (hne : W ≠ Wstar)
    (s : Int) (hs : (0 : Int) < s) :
    ratLt (verifierObjRat (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar s hs)
          (verifierObjRat (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B W s hs) := by
  show verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B Wstar * (2 * s) <
       verifierObj (ridgeMat (gramMat X_b) (gramMat X_f) lam alp) B W * (2 * s)
  exact int_mul_lt_mul_of_pos_right_af (int_mul_pos_of_pos_af int_zero_lt_two_af hs)
    (verifierObj_strict_min_all X_b X_f hlam halp hnorm hne)

def Xb_w2 : Mat 1 2 := ((1, (0, ())), ())
def Xf_w2 : Mat 1 2 := ((0, (1, ())), ())
def B_w2 : Mat 2 1 := ((2, ()), ((6, ()), ()))
def Wstar_w2 : Mat 2 1 := ((1, ()), ((2, ()), ()))

theorem verifier_closed_form_witness_2x2 :
    mmMul (ridgeMat (gramMat Xb_w2) (gramMat Xf_w2) 2 1) Wstar_w2 = B_w2 ∧
    verifierMargin B_w2 Wstar_w2 = 14 ∧
    (∀ W : Mat 2 1, W ≠ Wstar_w2 →
      verifierObj (ridgeMat (gramMat Xb_w2) (gramMat Xf_w2) 2 1) B_w2 Wstar_w2 <
      verifierObj (ridgeMat (gramMat Xb_w2) (gramMat Xf_w2) 2 1) B_w2 W) := by
  have hnorm : mmMul (ridgeMat (gramMat Xb_w2) (gramMat Xf_w2) 2 1) Wstar_w2 = B_w2 := rfl
  refine ⟨hnorm, rfl, ?_⟩
  intro W hne
  exact verifierObj_strict_min_all Xb_w2 Xf_w2 (int_le_of_lt_af int_zero_lt_two_af)
    int_zero_lt_one_af hnorm hne

/-! ## Section 7 (Family 3): Constructive Fraction-Free N_cal < r Rank Obstruction & Exact Recovery -/

theorem outerProd_mvMul {m n : Nat} (u : IVec m) (v x : IVec n) :
    mvMul (outerProd u v) x = vscale (vdot v x) u := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases u with ⟨a, as⟩
      rw [outerProd_cons, mvMul_cons, vscale_cons, vdot_scale_left,
          int_mul_comm_af a (vdot v x), ih as]

theorem outerProd_mmMul_transpose {d_out m n : Nat} (u : IVec d_out) (v : IVec n) (H : Mat m n)
    (hker : mvMul H v = vzero m) :
    mmMul (outerProd u v) (mtranspose H) = mzero d_out m := by
  induction d_out with
  | zero => rfl
  | succ d_out ih =>
      rcases u with ⟨a, as⟩
      rw [outerProd_cons, mmMul_cons, mzero_succ, mtranspose_mtranspose,
          mvMul_scale, hker, vscale_vzero, ih as]

theorem kernel_zero_calibration_residual {d_out m n : Nat}
    (W : Mat d_out n) (H : Mat m n) (u : IVec d_out) (v : IVec n) (c : Int)
    (hker : mvMul H v = vzero m) :
    mmMul (madd W (outerProd u (vscale c v))) (mtranspose H) = mmMul W (mtranspose H) := by
  have hker_c : mvMul H (vscale c v) = vzero m := by
    rw [mvMul_scale, hker, vscale_vzero]
  rw [mmMul_add_left, outerProd_mmMul_transpose u (vscale c v) H hker_c, madd_zero]

theorem kernel_unseen_error_exact {d_out n : Nat}
    (W : Mat d_out n) (u : IVec d_out) (v : IVec n) (c : Int) :
    vnormSq (vsub (mvMul (madd W (outerProd u (vscale c v))) v) (mvMul W v)) =
    ((c * vnormSq v) * (c * vnormSq v)) * vnormSq u := by
  rw [madd_mvMul, outerProd_mvMul, vdot_scale_left]
  have hsub : vsub (vadd (mvMul W v) (vscale (c * vdot v v) u)) (mvMul W v) =
              vscale (c * vdot v v) u := by
    unfold vsub
    rw [vadd_comm (mvMul W v) (vscale (c * vdot v v) u), vadd_assoc, vadd_neg, vadd_zero]
  rw [hsub]
  exact vnormSq_scale (c * vdot v v) u

def elimFirstCol : {m n : Nat} → Int → IVec n → Mat m (n + 1) → Mat m n
  | 0, _, _, _, _ => ()
  | _ + 1, _, a, as, ((b, bs), rs) =>
      (vsub (vscale a bs) (vscale b as), elimFirstCol a as rs)

theorem elimFirstCol_cons {m n : Nat} (a b : Int) (as bs : IVec n) (rs : Mat m (n + 1)) :
    elimFirstCol (m := m + 1) a as ((b, bs), rs) =
    (vsub (vscale a bs) (vscale b as), elimFirstCol a as rs) := rfl

theorem elimFirstCol_lift_kernel {m n : Nat} (a : Int) (as : IVec n)
    (rest : Mat m (n + 1)) (w : IVec n)
    (hw : mvMul (elimFirstCol a as rest) w = vzero m) :
    mvMul rest (-(vdot as w), vscale a w) = vzero m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rcases rest with ⟨⟨b, bs⟩, rs⟩
      rw [elimFirstCol_cons, mvMul_cons, vzero_succ] at hw
      rcases Prod.mk.inj hw with ⟨hhead, htail⟩
      rw [mvMul_cons, vzero_succ, ih rs htail]
      have hrow : vdot (n := n + 1) (b, bs) (-(vdot as w), vscale a w) = 0 := by
        rw [vdot_cons, int_mul_neg_af, vdot_scale_right]
        have hrel : vdot (vsub (vscale a bs) (vscale b as)) w =
                    a * vdot bs w - b * vdot as w := by
          rw [vdot_sub_left, vdot_scale_left, vdot_scale_left]
        rw [hrel] at hhead
        rw [int_add_comm_af (-(b * vdot as w)) (a * vdot bs w), ← int_sub_eq_add_neg_af, hhead]
      rw [hrow]

theorem split_first_col_pivot :
    ∀ {k n : Nat} (M : Mat (k + 1) (n + 1)),
      mheadCol M = vzero (k + 1) ∨
      ∃ (a : Int) (as : IVec n) (rest : Mat k (n + 1)),
        a ≠ 0 ∧
        ∀ (v : IVec (n + 1)),
          vdot (n := n + 1) (a, as) v = 0 →
          mvMul rest v = vzero k →
          mvMul M v = vzero (k + 1)
  | 0, n, ((a, as), _) =>
      match a with
      | Int.ofNat 0 => Or.inl rfl
      | Int.ofNat (p + 1) =>
          Or.inr ⟨Int.ofNat (p + 1), as, (), (fun h => by cases h),
            (fun v hv _ => by rw [mvMul_cons, hv]; rfl)⟩
      | Int.negSucc p =>
          Or.inr ⟨Int.negSucc p, as, (), (fun h => by cases h),
            (fun v hv _ => by rw [mvMul_cons, hv]; rfl)⟩
  | k + 1, n, ((a, as), rs) =>
      match a with
      | Int.ofNat (p + 1) =>
          Or.inr ⟨Int.ofNat (p + 1), as, rs, (fun h => by cases h),
            (fun v hv hrest => by rw [mvMul_cons, hv, hrest]; rfl)⟩
      | Int.negSucc p =>
          Or.inr ⟨Int.negSucc p, as, rs, (fun h => by cases h),
            (fun v hv hrest => by rw [mvMul_cons, hv, hrest]; rfl)⟩
      | Int.ofNat 0 =>
          match split_first_col_pivot rs with
          | Or.inl hzero =>
              Or.inl (by rw [mheadCol_cons, hzero]; rfl)
          | Or.inr ⟨p, ps, rest', hpne, hlift⟩ =>
              Or.inr ⟨p, ps, ((Int.ofNat 0, as), rest'), hpne,
                (fun v hv hrest => by
                  rw [mvMul_cons, vzero_succ] at hrest
                  rcases Prod.mk.inj hrest with ⟨hhead, htail⟩
                  rw [mvMul_cons, vzero_succ, hhead, hlift v hv htail])⟩

theorem vbasis_ne_vzero (n : Nat) : vbasis n ≠ vzero (n + 1) := by
  intro h
  unfold vbasis at h
  rw [vzero_succ] at h
  rcases Prod.mk.inj h with ⟨h10, _⟩
  cases h10

theorem underdetermined_kernel_exists :
    ∀ (m n : Nat), m < n → ∀ (H : Mat m n),
      ∃ v : IVec n, v ≠ vzero n ∧ mvMul H v = vzero m
  | 0, 0, hlt, _ => False.elim (Nat.lt_irrefl 0 hlt)
  | 0, n' + 1, _, _ =>
      ⟨vbasis n', vbasis_ne_vzero n', rfl⟩
  | m + 1, 0, hlt, _ => False.elim (Nat.not_lt_zero (m + 1) hlt)
  | m + 1, n' + 1, hlt, H =>
      match split_first_col_pivot H with
      | Or.inl hcol0 =>
          ⟨vbasis n', vbasis_ne_vzero n', by
            unfold vbasis
            rw [mvMul_split_col, hcol0, vscale_vzero, mvMul_zero, vadd_zero]⟩
      | Or.inr ⟨a, as, rest, hane, hlift⟩ =>
          match underdetermined_kernel_exists m n' (Nat.lt_of_succ_lt_succ hlt)
              (elimFirstCol a as rest) with
          | ⟨w, hwne, hwker⟩ =>
              let v : IVec (n' + 1) := (-(vdot as w), vscale a w)
              ⟨v,
               (fun hv0 => by
                 rw [vzero_succ] at hv0
                 rcases Prod.mk.inj hv0 with ⟨_, htail⟩
                 exact hwne (vscale_eq_zero_imp hane htail)),
               hlift v
                 (by
                   rw [vdot_cons, int_mul_neg_af, vdot_scale_right, int_neg_add_af])
                 (elimFirstCol_lift_kernel a as rest w hwker)⟩

theorem rank_obstruction_arbitrary_oos_error {N_cal r d_out : Nat}
    (hlt : N_cal < r) (H_cal : Mat N_cal r) (T_true : Mat (d_out + 1) r) (M : Int) :
    ∃ (W_bad : Mat (d_out + 1) r) (v_test : IVec r),
      mmMul W_bad (mtranspose H_cal) = mmMul T_true (mtranspose H_cal) ∧
      M < vnormSq (vsub (mvMul W_bad v_test) (mvMul T_true v_test)) := by
  rcases underdetermined_kernel_exists N_cal r hlt H_cal with ⟨v, hvne, hvker⟩
  have hvp : (0 : Int) < vnormSq v := vnormSq_pos_of_ne_zero hvne
  let c : Int := match M with
    | Int.ofNat k => Int.ofNat (k + 1)
    | Int.negSucc _ => 1
  have hc_pos : (0 : Int) < c := by
    cases M with
    | ofNat k => exact int_lt_of_exists_succ (k := k) (int_zero_add_af _).symm
    | negSucc _ => exact int_zero_lt_one_af
  have hM_lt_c : M < c := by
    cases M with
    | ofNat k => exact int_lt_of_exists_succ (k := 0) rfl
    | negSucc k =>
        show Int.NonNeg (1 - (Int.negSucc k + 1))
        have hd : (1 : Int) - (Int.negSucc k + 1) = Int.ofNat (k + 1) := by
          have h1 : Int.negSucc k + 1 = diffNat 1 (k + 1) := rfl
          have h2 : (1 : Int) = diffNat 1 0 := (diffNat_pos 1).symm
          rw [h1, int_sub_eq_add_neg_af, diffNat_neg, h2, diffNat_add,
              Nat.zero_add, diffNat_pos_shift (k + 1) 1]
        rw [hd]
        exact Int.NonNeg.mk (k + 1)
  let u : IVec (d_out + 1) := vbasis d_out
  have hunorm : vnormSq u = 1 := by
    unfold u vbasis
    rw [vnormSq_cons, vnormSq_vzero, int_mul_one_af, int_add_zero_af]
  refine ⟨madd T_true (outerProd u (vscale c v)), v,
    kernel_zero_calibration_residual T_true H_cal u v c hvker, ?_⟩
  rw [kernel_unseen_error_exact T_true u v c, hunorm, int_mul_one_af]
  have hvge1 : (1 : Int) ≤ vnormSq v := by
    rcases int_lt_iff_exists_succ hvp with ⟨k, hk⟩
    rw [int_zero_add_af] at hk
    have h1 : Int.ofNat (k + 1) = (1 : Int) + Int.ofNat k := by
      rw [Nat.add_comm k 1]
      rfl
    rw [hk]
    exact int_le_of_exists_ofNat h1
  have hcv_ge_c : c ≤ c * vnormSq v := by
    have h1 := int_mul_le_mul_of_nonneg_left_af (int_le_of_lt_af hc_pos) hvge1
    rw [int_mul_one_af] at h1
    exact h1
  have hcv_ge_1 : (1 : Int) ≤ c * vnormSq v := by
    have hc1 : (1 : Int) ≤ c := by
      rcases int_lt_iff_exists_succ hc_pos with ⟨k, hk⟩
      rw [int_zero_add_af] at hk
      have h1 : Int.ofNat (k + 1) = (1 : Int) + Int.ofNat k := by
        rw [Nat.add_comm k 1]
        rfl
      rw [hk]
      exact int_le_of_exists_ofNat h1
    exact int_le_trans_af hc1 hcv_ge_c
  have hsq_ge_cv : c * vnormSq v ≤ (c * vnormSq v) * (c * vnormSq v) := by
    have hcv_nn : (0 : Int) ≤ c * vnormSq v :=
      int_le_trans_af (int_le_of_lt_af int_zero_lt_one_af) hcv_ge_1
    have h1 := int_mul_le_mul_of_nonneg_left_af hcv_nn hcv_ge_1
    rw [int_mul_one_af] at h1
    exact h1
  exact int_lt_of_lt_of_le_af hM_lt_c (int_le_trans_af hcv_ge_c hsq_ge_cv)

theorem full_rank_trivial_kernel_of_left_inv {N_cal r : Nat}
    (H_cal : Mat N_cal r) (L : Mat r N_cal) (s : Int) (hs : s ≠ 0)
    (hinv : mmMul L H_cal = mscale s (mId r))
    {v : IVec r} (hker : mvMul H_cal v = vzero N_cal) :
    v = vzero r := by
  have h1 : mvMul (mmMul L H_cal) v = vzero r := by
    rw [mvMul_mmMul, hker, mvMul_zero]
  rw [hinv, mscale_mvMul, mId_mvMul] at h1
  exact vscale_eq_zero_imp hs h1

theorem full_rank_exact_recovery {d_out N_cal r : Nat}
    (H_cal : Mat N_cal r) (L : Mat r N_cal) (s : Int) (hs : s ≠ 0)
    (hinv : mmMul L H_cal = mscale s (mId r))
    (W T_true : Mat d_out r)
    (hres : mmMul W (mtranspose H_cal) = mmMul T_true (mtranspose H_cal)) :
    W = T_true := by
  have hdiff : mmMul (msub W T_true) (mtranspose H_cal) = mzero d_out N_cal := by
    unfold msub
    rw [mmMul_add_left, hres]
    have hneg : ∀ {p q t : Nat} (A : Mat p q) (B : Mat q t),
        mmMul (mneg A) B = mneg (mmMul A B) := by
      intro p q t A B
      induction p with
      | zero => rfl
      | succ p ih =>
          rcases A with ⟨row, rows⟩
          rw [mneg_cons, mmMul_cons, mmMul_cons, mneg_cons, mvMul_neg, ih rows]
    rw [hneg, madd_neg]
  have hrow0 : ∀ {p : Nat} (D : Mat p r),
      mmMul D (mtranspose H_cal) = mzero p N_cal → D = mzero p r := by
    intro p D hD
    induction p with
    | zero =>
        cases D
        rfl
    | succ p ih =>
        rcases D with ⟨row, rows⟩
        rw [mmMul_cons, mzero_succ, mtranspose_mtranspose] at hD
        rcases Prod.mk.inj hD with ⟨hhead, htail⟩
        rw [mzero_succ, full_rank_trivial_kernel_of_left_inv H_cal L s hs hinv hhead, ih rows htail]
  exact meq_of_msub_eq_zero (hrow0 (msub W T_true) hdiff)

theorem full_rank_zero_oos_error {d_out N_cal r : Nat}
    (H_cal : Mat N_cal r) (L : Mat r N_cal) (s : Int) (hs : s ≠ 0)
    (hinv : mmMul L H_cal = mscale s (mId r))
    (W T_true : Mat d_out r)
    (hres : mmMul W (mtranspose H_cal) = mmMul T_true (mtranspose H_cal))
    (x_test : IVec r) :
    vnormSq (vsub (mvMul W x_test) (mvMul T_true x_test)) = 0 := by
  rw [full_rank_exact_recovery H_cal L s hs hinv W T_true hres, vsub_self, vnormSq_vzero]

def H_cal_under_2x3 : Mat 2 3 :=
  ((1, (0, (1, ()))), ((0, (1, (1, ()))), ()))

def v_ker_2x3 : IVec 3 := (1, (1, (-1, ())))

theorem rank_obstruction_concrete_witness_2x3 :
    v_ker_2x3 ≠ vzero 3 ∧
    mvMul H_cal_under_2x3 v_ker_2x3 = vzero 2 ∧
    vnormSq v_ker_2x3 = 3 := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  unfold v_ker_2x3 at h
  rw [vzero_succ] at h
  rcases Prod.mk.inj h with ⟨h10, _⟩
  cases h10

theorem full_rank_concrete_witness_3x3 (W T_true : Mat 2 3)
    (hres : mmMul W (mtranspose (mId 3)) = mmMul T_true (mtranspose (mId 3))) :
    W = T_true :=
  full_rank_exact_recovery (mId 3) (mId 3) 1 (fun h => by cases h) rfl W T_true hres

end MathToStatCompiler
