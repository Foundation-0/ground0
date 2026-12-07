/-
SPDX-License-Identifier: Apache-2.0
Proof-Carrying Weight-Space Compiler v1
Pure-Init Lean 4.36.0 Compositional Certificate Library.
Zero Mathlib, zero sorry/admit/axiom, literal [] axioms on every public theorem,
verified by `leanchecker --fresh` (RC=0) and `aletheia audit-check --lean-audit`.
-/

namespace PCWSCCompositionCert

/-! ## Section 0: Axiom-Free Constructive Nat, Int, Bool Reflection, and Matrix/Q Algebra -/

def D (p n : Nat) : Int := Int.subNatNat p n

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

theorem nat_mul_le_mul_both {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  Nat.le_trans (Nat.mul_le_mul_right c h1) (Nat.mul_le_mul_left b h2)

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

theorem nat_ne_of_beq_false {a b : Nat} (hb : Nat.beq a b = false) (ha : Nat.beq a a = true) : a ≠ b := by
  intro h
  rw [h] at hb
  rw [h] at ha
  have htf : true = false := ha.symm.trans hb
  cases htf

def allPow2 (k lo : Nat) (p : Nat → Bool) : Bool :=
  match k with
  | 0 => p lo
  | k' + 1 => allPow2 k' lo p && allPow2 k' (lo + 2 ^ k') p

theorem allPow2_sound (k : Nat) :
    ∀ (lo : Nat) (p : Nat → Bool), allPow2 k lo p = true →
    ∀ x : Nat, lo ≤ x → x < lo + 2 ^ k → p x = true := by
  induction k with
  | zero =>
      intro lo p h x h1 h2
      have heq : x = lo := Nat.le_antisymm (Nat.le_of_lt_succ h2) h1
      rw [heq]
      exact h
  | succ k ih =>
      intro lo p h x h1 h2
      have hL : allPow2 k lo p = true := by
        cases h0 : allPow2 k lo p with
        | true => rfl
        | false => unfold allPow2 at h; rw [h0] at h; cases h
      have hR : allPow2 k (lo + 2 ^ k) p = true := by
        cases h0 : allPow2 k lo p with
        | true => unfold allPow2 at h; rw [h0] at h; exact h
        | false => unfold allPow2 at h; rw [h0] at h; cases h
      cases nat_lt_or_ge_af x (lo + 2 ^ k) with
      | inl hlt => exact ih lo p hL x h1 hlt
      | inr hge =>
          have h2' : x < (lo + 2 ^ k) + 2 ^ k := by
            have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
              rw [Nat.pow_succ, Nat.mul_two]
            rw [hp, ← Nat.add_assoc] at h2
            exact h2
          exact ih (lo + 2 ^ k) p hR x hge h2'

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

def allFin {n : Nat} (p : Fin n → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => p ⟨0, Nat.zero_lt_succ m⟩ && allFin (fun k : Fin m => p k.succ)

theorem allFin_true {n : Nat} {p : Fin n → Bool} (h : allFin p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
      intro i
      exact Fin.elim0 i
  | succ m ih =>
      intro i
      cases i with
      | mk val hlt =>
          cases val with
          | zero =>
              cases hp0 : p ⟨0, Nat.zero_lt_succ m⟩ with
              | false =>
                  unfold allFin at h
                  rw [hp0] at h
                  cases h
              | true => rfl
          | succ v =>
              have htail : allFin (fun k : Fin m => p k.succ) = true := by
                cases hp0 : p ⟨0, Nat.zero_lt_succ m⟩ with
                | false =>
                    unfold allFin at h
                    rw [hp0] at h
                    cases h
                | true =>
                    unfold allFin at h
                    rw [hp0] at h
                    exact h
              exact ih htail ⟨v, Nat.lt_of_succ_lt_succ hlt⟩

theorem d_pos (p : Nat) : D p 0 = Int.ofNat p := by
  unfold D Int.subNatNat
  rw [Nat.zero_sub]
  rfl

theorem d_succ_succ (p n : Nat) : D (p + 1) (n + 1) = D p n := by
  unfold D Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem d_add_add (p n k : Nat) : D (p + k) (n + k) = D p n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ p k, Nat.add_succ n k, d_succ_succ, ih]

theorem d_pos_shift (a c : Nat) : D (a + c) c = Int.ofNat a := by
  have h := d_add_add a 0 c
  rw [Nat.zero_add c] at h
  exact h.trans (d_pos a)

theorem d_neg_ofNat (n : Nat) : Int.negOfNat n = D 0 n := by
  cases n with
  | zero => rfl
  | succ _ => rfl

theorem d_neg_shift (a c : Nat) : D c (a + c) = Int.negOfNat a := by
  have h := d_add_add 0 a c
  rw [Nat.zero_add c] at h
  exact h.trans (d_neg_ofNat a).symm

theorem d_self_zero (p : Nat) : D p p = 0 := by
  have h := d_pos_shift 0 p
  rw [Nat.zero_add p] at h
  exact h

theorem pos_add_neg_d (a b : Nat) : Int.ofNat a + Int.negOfNat b = D a b := by
  cases b with
  | zero => exact (d_pos a).symm
  | succ _ => rfl

theorem neg_add_pos_d (a b : Nat) : Int.negOfNat a + Int.ofNat b = D b a := by
  cases a with
  | zero =>
      calc Int.negOfNat 0 + Int.ofNat b = Int.ofNat (0 + b) := rfl
        _ = Int.ofNat b := congrArg Int.ofNat (Nat.zero_add b)
        _ = D b 0 := (d_pos b).symm
  | succ _ => rfl

theorem neg_add_neg_d (a b : Nat) : Int.negOfNat a + Int.negOfNat b = D 0 (a + b) := by
  calc Int.negOfNat a + Int.negOfNat b = Int.negOfNat (a + b) := Int.negOfNat_add a b
    _ = D 0 (a + b) := d_neg_ofNat (a + b)

theorem d_decomp (p n : Nat) :
    (∃ a k, p = a + k ∧ n = k) ∨ (∃ b k, p = k ∧ n = b + k) := by
  induction p generalizing n with
  | zero => exact Or.inr ⟨n, 0, rfl, rfl⟩
  | succ p ih =>
      cases n with
      | zero => exact Or.inl ⟨p + 1, 0, rfl, rfl⟩
      | succ n =>
          cases ih n with
          | inl hp =>
              rcases hp with ⟨a, k, h1, h2⟩
              exact Or.inl ⟨a, k + 1, congrArg Nat.succ h1, congrArg Nat.succ h2⟩
          | inr hn =>
              rcases hn with ⟨b, k, h1, h2⟩
              exact Or.inr ⟨b, k + 1, congrArg Nat.succ h1, congrArg Nat.succ h2⟩

theorem d_add (p n r s : Nat) : D p n + D r s = D (p + r) (n + s) := by
  cases d_decomp p n with
  | inl hp =>
      rcases hp with ⟨a, k, hpk, hnk⟩
      cases d_decomp r s with
      | inl hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_pos_shift a k, d_pos_shift b l]
          symm
          calc D ((a + k) + (b + l)) (k + l)
              = D ((a + b) + (k + l)) (k + l) := by rw [nat_add_four_swap a k b l]
            _ = Int.ofNat (a + b) := d_pos_shift (a + b) (k + l)
            _ = Int.ofNat a + Int.ofNat b := rfl
      | inr hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_pos_shift a k, d_neg_shift b l, pos_add_neg_d a b]
          symm
          calc D ((a + k) + l) (k + (b + l))
              = D (a + (k + l)) (b + (k + l)) := by
                  rw [Nat.add_assoc a k l, nat_add_mid_swap k b l]
            _ = D a b := d_add_add a b (k + l)
  | inr hp =>
      rcases hp with ⟨a, k, hpk, hnk⟩
      cases d_decomp r s with
      | inl hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_neg_shift a k, d_pos_shift b l, neg_add_pos_d a b]
          symm
          calc D (k + (b + l)) ((a + k) + l)
              = D (b + (k + l)) (a + (k + l)) := by
                  rw [nat_add_mid_swap k b l, Nat.add_assoc a k l]
            _ = D b a := d_add_add b a (k + l)
      | inr hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_neg_shift a k, d_neg_shift b l, neg_add_neg_d a b]
          symm
          calc D (k + l) ((a + k) + (b + l))
              = D (k + l) ((a + b) + (k + l)) := by rw [nat_add_four_swap a k b l]
            _ = Int.negOfNat (a + b) := d_neg_shift (a + b) (k + l)
            _ = D 0 (a + b) := d_neg_ofNat (a + b)

theorem d_neg (p n : Nat) : -(D p n) = D n p := by
  cases d_decomp p n with
  | inl hp =>
      rcases hp with ⟨a, k, hpk, hnk⟩
      rw [hpk, hnk, d_pos_shift a k, d_neg_shift a k]
      rfl
  | inr hn =>
      rcases hn with ⟨b, k, hpk, hnk⟩
      rw [hpk, hnk, d_neg_shift b k, d_pos_shift b k]
      cases b with
      | zero => rfl
      | succ _ => rfl

theorem d_sub (p n r s : Nat) : D p n - D r s = D (p + s) (n + r) := by
  show D p n + -(D r s) = D (p + s) (n + r)
  rw [d_neg r s, d_add p n s r]

theorem d_eq_of_cross {p n r s : Nat} (h : p + s = r + n) : D p n = D r s := by
  have h1 : D (p + s) (n + s) = D (r + n) (n + s) := congrArg (fun x => D x (n + s)) h
  rw [d_add_add p n s] at h1
  rw [Nat.add_comm n s, d_add_add r s n] at h1
  exact h1

theorem pos_mul_neg_d (a b : Nat) : Int.ofNat a * Int.negOfNat b = D 0 (a * b) := by
  cases b with
  | zero =>
      rw [Nat.mul_zero]
      rfl
  | succ b =>
      cases a with
      | zero =>
          show Int.negOfNat (0 * (b + 1)) = D 0 (0 * (b + 1))
          rw [Nat.zero_mul]
          rfl
      | succ a =>
          show Int.negOfNat ((a + 1) * (b + 1)) = D 0 ((a + 1) * (b + 1))
          exact d_neg_ofNat ((a + 1) * (b + 1))

theorem neg_mul_pos_d (a b : Nat) : Int.negOfNat a * Int.ofNat b = D 0 (a * b) := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ b =>
          have h0 : Int.ofNat 0 * Int.ofNat (b + 1) = Int.ofNat (0 * (b + 1)) := rfl
          show Int.ofNat 0 * Int.ofNat (b + 1) = D 0 (0 * (b + 1))
          rw [h0, Nat.zero_mul]
          rfl
  | succ a =>
      cases b with
      | zero =>
          rw [Nat.mul_zero]
          rfl
      | succ b =>
          show Int.negOfNat ((a + 1) * (b + 1)) = D 0 ((a + 1) * (b + 1))
          exact d_neg_ofNat ((a + 1) * (b + 1))

theorem neg_mul_neg_d (a b : Nat) : Int.negOfNat a * Int.negOfNat b = D (a * b) 0 := by
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | succ b =>
          have h0 : Int.ofNat 0 * Int.negSucc b = Int.negOfNat (0 * (b + 1)) := rfl
          show Int.ofNat 0 * Int.negSucc b = D (0 * (b + 1)) 0
          rw [h0, Nat.zero_mul]
          rfl
  | succ a =>
      cases b with
      | zero =>
          rw [Nat.mul_zero]
          rfl
      | succ b =>
          show Int.ofNat ((a + 1) * (b + 1)) = D ((a + 1) * (b + 1)) 0
          exact (d_pos ((a + 1) * (b + 1))).symm

theorem d_mul (p n r s : Nat) : D p n * D r s = D (p * r + n * s) (p * s + n * r) := by
  cases d_decomp p n with
  | inl hp =>
      rcases hp with ⟨a, k, hpk, hnk⟩
      cases d_decomp r s with
      | inl hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_pos_shift a k, d_pos_shift b l]
          have hmul : Int.ofNat a * Int.ofNat b = D (a * b) 0 := (d_pos (a * b)).symm
          rw [hmul]
          apply d_eq_of_cross
          have hL : (a + k) * l + k * (b + l) = (a * l + k * b) + (k * l + k * l) := by
            rw [nat_add_mul_af a k l, Nat.mul_add k b l, nat_add_four_swap (a * l) (k * l) (k * b) (k * l)]
          have hR : (a + k) * (b + l) + k * l = a * b + ((a * l + k * b) + (k * l + k * l)) := by
            rw [nat_add_mul_af a k (b + l), Nat.mul_add a b l, Nat.mul_add k b l]
            rw [Nat.add_assoc (a * b) (a * l) (k * b + k * l)]
            rw [Nat.add_assoc (a * b) (a * l + (k * b + k * l)) (k * l)]
            rw [← Nat.add_assoc (a * l) (k * b) (k * l)]
            rw [Nat.add_assoc (a * l + k * b) (k * l) (k * l)]
          rw [hL, hR, Nat.add_zero]
      | inr hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_pos_shift a k, d_neg_shift b l, pos_mul_neg_d a b]
          apply d_eq_of_cross
          have hL : (a + k) * (b + l) + k * l = a * b + ((a * l + k * b) + (k * l + k * l)) := by
            rw [nat_add_mul_af a k (b + l), Nat.mul_add a b l, Nat.mul_add k b l]
            rw [Nat.add_assoc (a * b) (a * l) (k * b + k * l)]
            rw [Nat.add_assoc (a * b) (a * l + (k * b + k * l)) (k * l)]
            rw [← Nat.add_assoc (a * l) (k * b) (k * l)]
            rw [Nat.add_assoc (a * l + k * b) (k * l) (k * l)]
          have hR : (a + k) * l + k * (b + l) = (a * l + k * b) + (k * l + k * l) := by
            rw [nat_add_mul_af a k l, Nat.mul_add k b l, nat_add_four_swap (a * l) (k * l) (k * b) (k * l)]
          rw [Nat.zero_add, hL, hR, Nat.add_comm ((a * l + k * b) + (k * l + k * l)) (a * b)]
  | inr hp =>
      rcases hp with ⟨a, k, hpk, hnk⟩
      cases d_decomp r s with
      | inl hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_neg_shift a k, d_pos_shift b l, neg_mul_pos_d a b]
          apply d_eq_of_cross
          have hL : k * l + (a + k) * (b + l) = a * b + ((a * l + k * b) + (k * l + k * l)) := by
            rw [Nat.add_comm (k * l) ((a + k) * (b + l))]
            rw [nat_add_mul_af a k (b + l), Nat.mul_add a b l, Nat.mul_add k b l]
            rw [Nat.add_assoc (a * b) (a * l) (k * b + k * l)]
            rw [Nat.add_assoc (a * b) (a * l + (k * b + k * l)) (k * l)]
            rw [← Nat.add_assoc (a * l) (k * b) (k * l)]
            rw [Nat.add_assoc (a * l + k * b) (k * l) (k * l)]
          have hR : k * (b + l) + (a + k) * l = (a * l + k * b) + (k * l + k * l) := by
            rw [Nat.add_comm (k * (b + l)) ((a + k) * l)]
            rw [nat_add_mul_af a k l, Nat.mul_add k b l, nat_add_four_swap (a * l) (k * l) (k * b) (k * l)]
          rw [Nat.zero_add, hL, hR, Nat.add_comm ((a * l + k * b) + (k * l + k * l)) (a * b)]
      | inr hr =>
          rcases hr with ⟨b, l, hrl, hsl⟩
          rw [hpk, hnk, hrl, hsl, d_neg_shift a k, d_neg_shift b l, neg_mul_neg_d a b]
          apply d_eq_of_cross
          have hL : k * (b + l) + (a + k) * l = (a * l + k * b) + (k * l + k * l) := by
            rw [Nat.add_comm (k * (b + l)) ((a + k) * l)]
            rw [nat_add_mul_af a k l, Nat.mul_add k b l, nat_add_four_swap (a * l) (k * l) (k * b) (k * l)]
          have hR : k * l + (a + k) * (b + l) = a * b + ((a * l + k * b) + (k * l + k * l)) := by
            rw [Nat.add_comm (k * l) ((a + k) * (b + l))]
            rw [nat_add_mul_af a k (b + l), Nat.mul_add a b l, Nat.mul_add k b l]
            rw [Nat.add_assoc (a * b) (a * l) (k * b + k * l)]
            rw [Nat.add_assoc (a * b) (a * l + (k * b + k * l)) (k * l)]
            rw [← Nat.add_assoc (a * l) (k * b) (k * l)]
            rw [Nat.add_assoc (a * l + k * b) (k * l) (k * l)]
          rw [hL, hR, Nat.add_zero]

theorem int_eq_D (x : Int) : ∃ p n : Nat, x = D p n := by
  cases x with
  | ofNat a => exact ⟨a, 0, (d_pos a).symm⟩
  | negSucc a => exact ⟨0, a + 1, rfl⟩

theorem zadd_comm (x y : Int) : x + y = y + x := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rw [hx, hy, d_add, d_add, Nat.add_comm p r, Nat.add_comm n s]

theorem zadd_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rcases int_eq_D z with ⟨u, v, hz⟩
  rw [hx, hy, hz, d_add, d_add, d_add, d_add, Nat.add_assoc p r u, Nat.add_assoc n s v]

theorem zzero_add (x : Int) : 0 + x = x := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  have hz : (0 : Int) = D 0 0 := rfl
  rw [hx, hz, d_add, Nat.zero_add p, Nat.zero_add n]

theorem zadd_zero (x : Int) : x + 0 = x := by
  rw [zadd_comm x 0]
  exact zzero_add x

theorem zadd_neg_self (x : Int) : x + (-x) = 0 := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rw [hx, d_neg, d_add, Nat.add_comm n p, d_self_zero]

theorem zsub_eq_add_neg (x y : Int) : x - y = x + (-y) := rfl

theorem zsub_self (x : Int) : x - x = 0 := zadd_neg_self x

theorem zsub_zero (x : Int) : x - 0 = x := zadd_zero x

theorem zneg_neg (x : Int) : -(-x) = x := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rw [hx, d_neg, d_neg]

theorem zneg_add (x y : Int) : -(x + y) = -x + -y := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rw [hx, hy, d_add, d_neg, d_neg, d_neg, d_add]

theorem zadd_sub_cancel (x y : Int) : (x + y) - y = x := by
  rw [zsub_eq_add_neg, zadd_assoc, zadd_neg_self, zadd_zero]

theorem zsub_add_cancel (x y : Int) : (x - y) + y = x := by
  rw [zsub_eq_add_neg, zadd_assoc, zadd_comm (-y) y, zadd_neg_self, zadd_zero]

theorem zmul_comm (x y : Int) : x * y = y * x := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rw [hx, hy, d_mul, d_mul, Nat.mul_comm p r, Nat.mul_comm n s,
      Nat.mul_comm p s, Nat.mul_comm n r, Nat.add_comm (s * p) (r * n)]

theorem zmul_zero (x : Int) : x * 0 = 0 := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  have hz : (0 : Int) = D 0 0 := rfl
  rw [hx, hz, d_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem zzero_mul (x : Int) : 0 * x = 0 := by
  rw [zmul_comm 0 x]
  exact zmul_zero x

theorem zmul_one (x : Int) : x * 1 = x := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  have h1 : (1 : Int) = D 1 0 := rfl
  rw [hx, h1, d_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one,
      Nat.add_zero, Nat.zero_add]

theorem zone_mul (x : Int) : 1 * x = x := by
  rw [zmul_comm 1 x]
  exact zmul_one x

theorem zmul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rw [hx, hy, d_neg, d_mul, d_mul, d_neg]

theorem zneg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rw [zmul_comm (-x) y, zmul_neg y x, zmul_comm y x]

theorem zneg_mul_neg (x y : Int) : (-x) * (-y) = x * y := by
  rw [zneg_mul, zmul_neg, zneg_neg]

theorem zmul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rcases int_eq_D z with ⟨u, v, hz⟩
  rw [hx, hy, hz, d_add, d_mul, d_mul, d_mul, d_add]
  rw [Nat.mul_add p r u, Nat.mul_add n s v, Nat.mul_add p s v, Nat.mul_add n r u]
  rw [nat_add_four_swap (p * r) (p * u) (n * s) (n * v)]
  rw [nat_add_four_swap (p * s) (p * v) (n * r) (n * u)]

theorem zadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [zmul_comm (x + y) z, zmul_add z x y, zmul_comm z x, zmul_comm z y]

theorem zmul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [zsub_eq_add_neg, zmul_add, zmul_neg]
  rfl

theorem zsub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [zsub_eq_add_neg, zadd_mul, zneg_mul]
  rfl

theorem zmul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_eq_D x with ⟨p, n, hx⟩
  rcases int_eq_D y with ⟨r, s, hy⟩
  rcases int_eq_D z with ⟨u, v, hz⟩
  rw [hx, hy, hz, d_mul, d_mul, d_mul, d_mul]
  rw [nat_add_mul_af (p * r) (n * s) u, nat_add_mul_af (p * s) (n * r) v]
  rw [nat_add_mul_af (p * r) (n * s) v, nat_add_mul_af (p * s) (n * r) u]
  rw [Nat.mul_add p (r * u) (s * v), Nat.mul_add n (r * v) (s * u)]
  rw [Nat.mul_add p (r * v) (s * u), Nat.mul_add n (r * u) (s * v)]
  rw [nat_mul_assoc_af p r u, nat_mul_assoc_af n s u, nat_mul_assoc_af p s v, nat_mul_assoc_af n r v]
  rw [nat_mul_assoc_af p r v, nat_mul_assoc_af n s v, nat_mul_assoc_af p s u, nat_mul_assoc_af n r u]
  rw [nat_add_four_swap (p * (r * u)) (n * (s * u)) (p * (s * v)) (n * (r * v))]
  rw [Nat.add_comm (n * (s * u)) (n * (r * v))]
  rw [nat_add_four_swap (p * (r * v)) (n * (s * v)) (p * (s * u)) (n * (r * u))]
  rw [Nat.add_comm (n * (s * v)) (n * (r * u))]

theorem zadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [zadd_assoc a b (c + d), ← zadd_assoc b c d, zadd_comm b c, zadd_assoc c b d, ← zadd_assoc a c (b + d)]

theorem zsq_add (a b : Int) : (a + b) * (a + b) = a * a + (2 * (a * b) + b * b) := by
  rw [zadd_mul, zmul_add, zmul_add, zmul_comm b a]
  have h2 : (2 : Int) * (a * b) = a * b + a * b := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, zadd_mul, zone_mul]
  rw [h2, zadd_assoc (a * a) (a * b) (a * b + b * b), ← zadd_assoc (a * b) (a * b) (b * b)]

theorem zsq_sub (a b : Int) : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
  rw [zsub_eq_add_neg, zsq_add a (-b), zneg_mul_neg, zmul_neg, zmul_neg]
  rw [zadd_comm (-(2 * (a * b))) (b * b), ← zadd_assoc (a * a) (b * b) (-(2 * (a * b)))]
  rfl

theorem zle_of_nonneg_diff {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  show Int.NonNeg (b - a)
  rw [h]
  exact Int.NonNeg.mk k

theorem znonneg_ofNat (k : Nat) : (0 : Int) ≤ Int.ofNat k := by
  apply zle_of_nonneg_diff (k := k)
  exact zsub_zero (Int.ofNat k)

theorem znonneg_add {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a + b := by
  have ha' : Int.NonNeg (a - 0) := ha
  have hb' : Int.NonNeg (b - 0) := hb
  rw [zsub_zero] at ha'
  rw [zsub_zero] at hb'
  cases ha' with
  | mk x =>
      cases hb' with
      | mk y =>
          exact znonneg_ofNat (x + y)

theorem znonneg_mul {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) ≤ b) : (0 : Int) ≤ a * b := by
  have ha' : Int.NonNeg (a - 0) := ha
  have hb' : Int.NonNeg (b - 0) := hb
  rw [zsub_zero] at ha'
  rw [zsub_zero] at hb'
  cases ha' with
  | mk x =>
      cases hb' with
      | mk y =>
          exact znonneg_ofNat (x * y)

theorem zle_refl (a : Int) : a ≤ a := by
  apply zle_of_nonneg_diff (k := 0)
  exact zsub_self a

theorem zle_trans {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  have h1' : (0 : Int) ≤ b - a := by
    show Int.NonNeg ((b - a) - 0)
    rw [zsub_zero]
    exact h1
  have h2' : (0 : Int) ≤ c - b := by
    show Int.NonNeg ((c - b) - 0)
    rw [zsub_zero]
    exact h2
  have hs := znonneg_add h1' h2'
  have heq : (b - a) + (c - b) = c - a := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zadd_comm (b + -a) (c + -b)]
    rw [zadd_assoc c (-b) (b + -a), ← zadd_assoc (-b) b (-a)]
    rw [zadd_comm (-b) b, zadd_neg_self, zzero_add]
    rfl
  show Int.NonNeg (c - a)
  have hs' : Int.NonNeg ((b - a) + (c - b) - 0) := hs
  rw [zsub_zero, heq] at hs'
  exact hs'

theorem zle_add_right {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c := by
  show Int.NonNeg ((b + c) - (a + c))
  have heq : (b + c) - (a + c) = b - a := by
    rw [zsub_eq_add_neg, zneg_add, zadd_four_swap b c (-a) (-c), zadd_neg_self, zadd_zero]
    rfl
  rw [heq]
  exact h

theorem zle_add_both {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' := zle_add_right h1 c
  have h2' := zle_add_right h2 b
  rw [zadd_comm c b, zadd_comm d b] at h2'
  exact zle_trans h1' h2'

theorem zle_mul_nonneg_left {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : c * a ≤ c * b := by
  have hd : (0 : Int) ≤ b - a := by
    show Int.NonNeg ((b - a) - 0)
    rw [zsub_zero]
    exact h
  have hm := znonneg_mul hc hd
  have hm' : Int.NonNeg (c * (b - a) - 0) := hm
  rw [zsub_zero, zmul_sub] at hm'
  exact hm'

theorem zle_mul_nonneg_right {a b c : Int} (hc : (0 : Int) ≤ c) (h : a ≤ b) : a * c ≤ b * c := by
  rw [zmul_comm a c, zmul_comm b c]
  exact zle_mul_nonneg_left hc h

theorem zsq_nonneg (a : Int) : (0 : Int) ≤ a * a := by
  cases a with
  | ofNat n => exact znonneg_ofNat (n * n)
  | negSucc n => exact znonneg_ofNat ((n + 1) * (n + 1))

theorem ztwo_mul_le_sq_add (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have hsq := zsq_nonneg (a - b)
  have hsq' : Int.NonNeg ((a - b) * (a - b) - 0) := hsq
  rw [zsub_zero, zsq_sub] at hsq'
  exact hsq'

theorem zsq_sum_le_two (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h1 := ztwo_mul_le_sq_add a b
  have h2 : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    rw [zsq_add, zadd_comm (2 * (a * b)) (b * b), ← zadd_assoc]
  rw [h2]
  have h3 : 2 * (a * a + b * b) = (a * a + b * b) + (a * a + b * b) := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, zadd_mul, zone_mul]
  rw [h3]
  have h4 := zle_add_right h1 (a * a + b * b)
  rw [zadd_comm (2 * (a * b)) (a * a + b * b)] at h4
  exact h4

/-- Exact weighted Young's inequality over integers:
    for p >= 0, q >= 0, p * q * (a + b)^2 <= q * (p + q) * a^2 + p * (p + q) * b^2.
    Equivalent over Q to (a + b)^2 <= (1 + q/p) a^2 + (1 + p/q) b^2 without inspecting sign(a*b). -/
theorem zweighted_young (p q a b : Int) (hp : (0 : Int) ≤ p) (hq : (0 : Int) ≤ q) :
    p * q * ((a + b) * (a + b)) ≤ q * (p + q) * (a * a) + p * (p + q) * (b * b) := by
  have hdiff :
      (q * (p + q) * (a * a) + p * (p + q) * (b * b)) - p * q * ((a + b) * (a + b)) =
      (q * a - p * b) * (q * a - p * b) := by
    rw [zsq_add a b, zsq_sub (q * a) (p * b)]
    rw [zmul_add q p q, zmul_add p p q, zadd_mul, zadd_mul]
    rw [zmul_add (p * q) (a * a) (2 * (a * b) + b * b), zmul_add (p * q) (2 * (a * b)) (b * b)]
    have hqa : (q * a) * (q * a) = q * q * (a * a) := by
      rw [zmul_assoc q a (q * a), ← zmul_assoc a q a, zmul_comm a q, zmul_assoc q a a, ← zmul_assoc q q (a * a)]
    have hpb : (p * b) * (p * b) = p * p * (b * b) := by
      rw [zmul_assoc p b (p * b), ← zmul_assoc b p b, zmul_comm b p, zmul_assoc p b b, ← zmul_assoc p p (b * b)]
    have hcross : 2 * ((q * a) * (p * b)) = p * q * (2 * (a * b)) := by
      rw [zmul_assoc q a (p * b), ← zmul_assoc a p b, zmul_comm a p, zmul_assoc p a b,
          ← zmul_assoc q p (a * b), zmul_comm q p]
      rw [← zmul_assoc (p * q) 2 (a * b), zmul_comm (p * q) 2, zmul_assoc 2 (p * q) (a * b)]
    have hqp : q * p * (a * a) = p * q * (a * a) := by rw [zmul_comm q p]
    have hpq2 : p * q * (b * b) = p * q * (b * b) := rfl
    rw [hqa, hpb, hcross, hqp]
    have hleft :
        (p * q * (a * a) + q * q * (a * a)) + (p * p * (b * b) + p * q * (b * b)) =
        (q * q * (a * a) + p * p * (b * b)) + (p * q * (a * a) + p * q * (b * b)) := by
      rw [zadd_comm (p * q * (a * a)) (q * q * (a * a))]
      rw [zadd_four_swap (q * q * (a * a)) (p * q * (a * a)) (p * p * (b * b)) (p * q * (b * b))]
    have hright :
        p * q * (a * a) + (p * q * (2 * (a * b)) + p * q * (b * b)) =
        (p * q * (a * a) + p * q * (b * b)) + p * q * (2 * (a * b)) := by
      rw [zadd_comm (p * q * (2 * (a * b))) (p * q * (b * b)), ← zadd_assoc]
    rw [hleft, hright, zsub_eq_add_neg, zneg_add]
    rw [zadd_assoc (q * q * (a * a) + p * p * (b * b)) (p * q * (a * a) + p * q * (b * b))
                   (-(p * q * (a * a) + p * q * (b * b)) + -(p * q * (2 * (a * b))))]
    rw [← zadd_assoc (p * q * (a * a) + p * q * (b * b)) (-(p * q * (a * a) + p * q * (b * b)))
                     (-(p * q * (2 * (a * b))))]
    rw [zadd_neg_self, zzero_add]
    rfl
  have _ := hp
  have _ := hq
  show Int.NonNeg ((q * (p + q) * (a * a) + p * (p + q) * (b * b)) - p * q * ((a + b) * (a + b)))
  rw [hdiff]
  have hsq := zsq_nonneg (q * a - p * b)
  have hsq' : Int.NonNeg ((q * a - p * b) * (q * a - p * b) - 0) := hsq
  rw [zsub_zero] at hsq'
  exact hsq'

/-! ### Finite Sums and Pointwise Integer Matrix Algebra -/

def sumFin {n : Nat} (f : Fin n → Int) : Int :=
  match n with
  | 0 => 0
  | m + 1 => f ⟨0, Nat.zero_lt_succ m⟩ + sumFin (fun i : Fin m => f i.succ)

theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold sumFin
      rw [ih, zzero_add]

theorem sumFin_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold sumFin
      rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      unfold sumFin
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      exact zadd_four_swap _ _ _ _

theorem sumFin_succ {n : Nat} (f : Fin (n + 1) → Int) :
    sumFin f = f ⟨0, Nat.zero_lt_succ n⟩ + sumFin (fun i : Fin n => f i.succ) := rfl

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ f, sumFin_succ g]
      rw [ih (fun i => f i.succ) (fun i => g i.succ)]
      have h0 : (f ⟨0, Nat.zero_lt_succ m⟩ - g ⟨0, Nat.zero_lt_succ m⟩) =
                f ⟨0, Nat.zero_lt_succ m⟩ + -g ⟨0, Nat.zero_lt_succ m⟩ := rfl
      rw [h0, zsub_eq_add_neg (sumFin (fun i => f i.succ)) (sumFin (fun i => g i.succ)),
          zsub_eq_add_neg (f ⟨0, Nat.zero_lt_succ m⟩ + sumFin (fun i => f i.succ))
                          (g ⟨0, Nat.zero_lt_succ m⟩ + sumFin (fun i => g i.succ)), zneg_add]
      exact zadd_four_swap _ _ _ _

theorem sumFin_const_mul {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => exact (zmul_zero c).symm
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ f, ih (fun i => f i.succ), ← zmul_add]

theorem sumFin_mul_const {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => exact (zzero_mul c).symm
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ f, ih (fun i => f i.succ), ← zadd_mul]

theorem sumFin_swap {r c : Nat} (f : Fin r → Fin c → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction r with
  | zero =>
      have hL : sumFin (fun i : Fin 0 => sumFin (fun j => f i j)) = 0 := rfl
      have hR : sumFin (fun j : Fin c => sumFin (fun i : Fin 0 => f i j)) =
                sumFin (fun _ : Fin c => (0 : Int)) := by
        apply sumFin_congr
        intro j
        rfl
      rw [hL, hR]
      exact sumFin_zero.symm
  | succ m ih =>
      rw [sumFin_succ (fun i : Fin (m + 1) => sumFin (fun j => f i j))]
      rw [ih (fun i j => f i.succ j), ← sumFin_add]
      apply sumFin_congr
      intro j
      exact (sumFin_succ (fun i : Fin (m + 1) => f i j)).symm

theorem sumFin_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, (0 : Int) ≤ f i) :
    (0 : Int) ≤ sumFin f := by
  induction n with
  | zero => exact zle_refl 0
  | succ m ih =>
      unfold sumFin
      exact znonneg_add (hf ⟨0, Nat.zero_lt_succ m⟩) (ih (fun i => f i.succ) (fun i => hf i.succ))

theorem sumFin_le_sumFin {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => exact zle_refl 0
  | succ m ih =>
      unfold sumFin
      exact zle_add_both (h ⟨0, Nat.zero_lt_succ m⟩) (ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

theorem sumFin_eq_zero_of_forall {n : Nat} (f : Fin n → Int) (h : ∀ i, f i = 0) :
    sumFin f = 0 := by
  rw [sumFin_congr f (fun _ => 0) h]
  exact sumFin_zero

def kronecker {n : Nat} (i j : Fin n) : Int :=
  if Nat.beq i.val j.val then 1 else 0

theorem kronecker_self {n : Nat} (i : Fin n) : kronecker i i = 1 := by
  unfold kronecker
  have h : Nat.beq i.val i.val = true := by
    induction i.val with
    | zero => rfl
    | succ k ih => exact ih
  rw [h]
  rfl

theorem kronecker_symm {n : Nat} (i j : Fin n) : kronecker i j = kronecker j i := by
  unfold kronecker
  cases hb : Nat.beq i.val j.val with
  | true =>
      have heq := nat_beq_true_eq hb
      rw [heq]
      have hs : Nat.beq j.val j.val = true := by
        induction j.val with
        | zero => rfl
        | succ k ih => exact ih
      rw [hs]
  | false =>
      cases hb2 : Nat.beq j.val i.val with
      | false => rfl
      | true =>
          have heq := nat_beq_true_eq hb2
          rw [heq] at hb
          have hs : Nat.beq i.val i.val = true := by
            induction i.val with
            | zero => rfl
            | succ k ih => exact ih
          rw [hs] at hb
          cases hb

theorem sumFin_kronecker_mul {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumFin (fun j => kronecker i j * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      rw [sumFin_succ (fun j : Fin (m + 1) => kronecker i j * f j)]
      cases i with
      | mk val hlt =>
          cases val with
          | zero =>
              have h0 : kronecker ⟨0, hlt⟩ ⟨0, Nat.zero_lt_succ m⟩ = 1 := rfl
              rw [h0, zone_mul]
              have hrest : sumFin (fun j : Fin m => kronecker ⟨0, hlt⟩ j.succ * f j.succ) = 0 := by
                apply sumFin_eq_zero_of_forall
                intro j
                have hkz : kronecker ⟨0, hlt⟩ j.succ = 0 := rfl
                rw [hkz, zzero_mul]
              rw [hrest, zadd_zero]
          | succ v =>
              have h0 : kronecker ⟨v + 1, hlt⟩ ⟨0, Nat.zero_lt_succ m⟩ = 0 := rfl
              rw [h0, zzero_mul, zzero_add]
              have htail := ih ⟨v, Nat.lt_of_succ_lt_succ hlt⟩ (fun j => f j.succ)
              exact htail

abbrev Mat (r c : Nat) := Fin r → Fin c → Int

def zdot {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

def znormSq {n : Nat} (u : Fin n → Int) : Int :=
  zdot u u

def zmatMul {r k c : Nat} (A : Mat r k) (B : Mat k c) : Mat r c :=
  fun i j => sumFin (fun t => A i t * B t j)

def zmatT {r c : Nat} (A : Mat r c) : Mat c r :=
  fun i j => A j i

def zmatAdd {r c : Nat} (A B : Mat r c) : Mat r c :=
  fun i j => A i j + B i j

def zmatSub {r c : Nat} (A B : Mat r c) : Mat r c :=
  fun i j => A i j - B i j

def zmatScale {r c : Nat} (s : Int) (A : Mat r c) : Mat r c :=
  fun i j => s * A i j

def zhadamardMul {r c : Nat} (M A : Mat r c) : Mat r c :=
  fun i j => M i j * A i j

def zscaleI (n : Nat) (s : Int) : Mat n n :=
  fun i j => s * kronecker i j

def zdiagMask {n : Nat} (m : Fin n → Int) : Mat n n :=
  fun i j => m i * kronecker i j

def zmatZero (r c : Nat) : Mat r c :=
  fun _ _ => 0

def zfrobSq {r c : Nat} (A : Mat r c) : Int :=
  sumFin (fun i => sumFin (fun j => A i j * A i j))

def zfrobInner {r c : Nat} (A B : Mat r c) : Int :=
  sumFin (fun i => sumFin (fun j => A i j * B i j))

theorem zdot_comm {n : Nat} (u v : Fin n → Int) : zdot u v = zdot v u := by
  unfold zdot
  apply sumFin_congr
  intro i
  exact zmul_comm (u i) (v i)

theorem znormSq_nonneg {n : Nat} (u : Fin n → Int) : (0 : Int) ≤ znormSq u := by
  unfold znormSq zdot
  apply sumFin_nonneg
  intro i
  exact zsq_nonneg (u i)

theorem zfrobSq_nonneg {r c : Nat} (A : Mat r c) : (0 : Int) ≤ zfrobSq A := by
  unfold zfrobSq
  apply sumFin_nonneg
  intro i
  apply sumFin_nonneg
  intro j
  exact zsq_nonneg (A i j)

theorem zmatMul_assoc {a b c d : Nat} (A : Mat a b) (B : Mat b c) (C : Mat c d) :
    ∀ i j, zmatMul (zmatMul A B) C i j = zmatMul A (zmatMul B C) i j := by
  intro i j
  unfold zmatMul
  have h1 : sumFin (fun t => sumFin (fun s => A i s * B s t) * C t j) =
            sumFin (fun t => sumFin (fun s => A i s * B s t * C t j)) := by
    apply sumFin_congr
    intro t
    exact (sumFin_mul_const (fun s => A i s * B s t) (C t j)).symm
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro s
  have h2 : sumFin (fun t => A i s * B s t * C t j) =
            sumFin (fun t => A i s * (B s t * C t j)) := by
    apply sumFin_congr
    intro t
    exact zmul_assoc (A i s) (B s t) (C t j)
  rw [h2]
  exact sumFin_const_mul (A i s) (fun t => B s t * C t j)

theorem zmatMul_add {r k c : Nat} (A : Mat r k) (B C : Mat k c) :
    ∀ i j, zmatMul A (zmatAdd B C) i j = zmatAdd (zmatMul A B) (zmatMul A C) i j := by
  intro i j
  unfold zmatMul zmatAdd
  have h : sumFin (fun t => A i t * (B t j + C t j)) =
           sumFin (fun t => A i t * B t j + A i t * C t j) := by
    apply sumFin_congr
    intro t
    exact zmul_add (A i t) (B t j) (C t j)
  rw [h]
  exact sumFin_add (fun t => A i t * B t j) (fun t => A i t * C t j)

theorem zmatAdd_mul {r k c : Nat} (A B : Mat r k) (C : Mat k c) :
    ∀ i j, zmatMul (zmatAdd A B) C i j = zmatAdd (zmatMul A C) (zmatMul B C) i j := by
  intro i j
  unfold zmatMul zmatAdd
  have h : sumFin (fun t => (A i t + B i t) * C t j) =
           sumFin (fun t => A i t * C t j + B i t * C t j) := by
    apply sumFin_congr
    intro t
    exact zadd_mul (A i t) (B i t) (C t j)
  rw [h]
  exact sumFin_add (fun t => A i t * C t j) (fun t => B i t * C t j)

theorem zmatSub_mul {r k c : Nat} (A B : Mat r k) (C : Mat k c) :
    ∀ i j, zmatMul (zmatSub A B) C i j = zmatSub (zmatMul A C) (zmatMul B C) i j := by
  intro i j
  unfold zmatMul zmatSub
  have h : sumFin (fun t => (A i t - B i t) * C t j) =
           sumFin (fun t => A i t * C t j - B i t * C t j) := by
    apply sumFin_congr
    intro t
    exact zsub_mul (A i t) (B i t) (C t j)
  rw [h]
  exact sumFin_sub (fun t => A i t * C t j) (fun t => B i t * C t j)

theorem zmatMul_sub {r k c : Nat} (A : Mat r k) (B C : Mat k c) :
    ∀ i j, zmatMul A (zmatSub B C) i j = zmatSub (zmatMul A B) (zmatMul A C) i j := by
  intro i j
  unfold zmatMul zmatSub
  have h : sumFin (fun t => A i t * (B t j - C t j)) =
           sumFin (fun t => A i t * B t j - A i t * C t j) := by
    apply sumFin_congr
    intro t
    exact zmul_sub (A i t) (B t j) (C t j)
  rw [h]
  exact sumFin_sub (fun t => A i t * B t j) (fun t => A i t * C t j)

theorem zmatMul_zero_left {r k c : Nat} (B : Mat k c) :
    ∀ i j, zmatMul (zmatZero r k) B i j = 0 := by
  intro i j
  unfold zmatMul zmatZero
  apply sumFin_eq_zero_of_forall
  intro t
  exact zzero_mul (B t j)

theorem zmatMul_zero_right {r k c : Nat} (A : Mat r k) :
    ∀ i j, zmatMul A (zmatZero k c) i j = 0 := by
  intro i j
  unfold zmatMul zmatZero
  apply sumFin_eq_zero_of_forall
  intro t
  exact zmul_zero (A i t)

theorem zmatMul_congr_left {r k c : Nat} (A1 A2 : Mat r k) (B : Mat k c)
    (h : ∀ i t, A1 i t = A2 i t) :
    ∀ i j, zmatMul A1 B i j = zmatMul A2 B i j := by
  intro i j
  unfold zmatMul
  apply sumFin_congr
  intro t
  rw [h i t]

theorem zmatMul_congr_right {r k c : Nat} (A : Mat r k) (B1 B2 : Mat k c)
    (h : ∀ t j, B1 t j = B2 t j) :
    ∀ i j, zmatMul A B1 i j = zmatMul A B2 i j := by
  intro i j
  unfold zmatMul
  apply sumFin_congr
  intro t
  rw [h t j]

theorem zmatT_involutive {r c : Nat} (A : Mat r c) :
    ∀ i j, zmatT (zmatT A) i j = A i j := fun _ _ => rfl

theorem zmatT_matMul {r k c : Nat} (A : Mat r k) (B : Mat k c) :
    ∀ i j, zmatT (zmatMul A B) i j = zmatMul (zmatT B) (zmatT A) i j := by
  intro i j
  unfold zmatT zmatMul
  apply sumFin_congr
  intro t
  exact zmul_comm (A j t) (B t i)

theorem zscaleI_mul {r c : Nat} (s : Int) (A : Mat r c) :
    ∀ i j, zmatMul (zscaleI r s) A i j = zmatScale s A i j := by
  intro i j
  unfold zmatMul zscaleI zmatScale
  have h1 : sumFin (fun t => s * kronecker i t * A t j) =
            sumFin (fun t => s * (kronecker i t * A t j)) := by
    apply sumFin_congr
    intro t
    exact zmul_assoc s (kronecker i t) (A t j)
  rw [h1, sumFin_const_mul, sumFin_kronecker_mul i (fun t => A t j)]

theorem zmul_scaleI {r c : Nat} (A : Mat r c) (s : Int) :
    ∀ i j, zmatMul A (zscaleI c s) i j = zmatScale s A i j := by
  intro i j
  unfold zmatMul zscaleI zmatScale
  have h1 : sumFin (fun t => A i t * (s * kronecker t j)) =
            sumFin (fun t => s * (kronecker j t * A i t)) := by
    apply sumFin_congr
    intro t
    rw [kronecker_symm t j, zmul_comm (A i t) (s * kronecker j t), zmul_assoc s (kronecker j t) (A i t)]
  rw [h1, sumFin_const_mul, sumFin_kronecker_mul j (fun t => A i t)]

theorem zmatScale_mul {r k c : Nat} (s : Int) (A : Mat r k) (B : Mat k c) :
    ∀ i j, zmatMul (zmatScale s A) B i j = zmatScale s (zmatMul A B) i j := by
  intro i j
  unfold zmatMul zmatScale
  have h : sumFin (fun t => s * A i t * B t j) = sumFin (fun t => s * (A i t * B t j)) := by
    apply sumFin_congr
    intro t
    exact zmul_assoc s (A i t) (B t j)
  rw [h, sumFin_const_mul]

theorem zmatMul_matScale {r k c : Nat} (A : Mat r k) (s : Int) (B : Mat k c) :
    ∀ i j, zmatMul A (zmatScale s B) i j = zmatScale s (zmatMul A B) i j := by
  intro i j
  unfold zmatMul zmatScale
  have h : sumFin (fun t => A i t * (s * B t j)) = sumFin (fun t => s * (A i t * B t j)) := by
    apply sumFin_congr
    intro t
    rw [← zmul_assoc, zmul_comm (A i t) s, zmul_assoc]
  rw [h, sumFin_const_mul]

/-! ### Exact Rational `Q` with Axiom-Free Order and Arithmetic -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def qLe (x y : Q) : Prop := x.num * Int.ofNat y.den ≤ y.num * Int.ofNat x.den

def qEq (x y : Q) : Prop := x.num * Int.ofNat y.den = y.num * Int.ofNat x.den

def qAdd (x y : Q) : Q :=
  { num := x.num * Int.ofNat y.den + y.num * Int.ofNat x.den
    den := x.den * y.den
    den_pos := Nat.mul_pos x.den_pos y.den_pos }

def qMul (x y : Q) : Q :=
  { num := x.num * y.num
    den := x.den * y.den
    den_pos := Nat.mul_pos x.den_pos y.den_pos }

theorem qLe_refl (x : Q) : qLe x x := zle_refl (x.num * Int.ofNat x.den)

theorem qEq_refl (x : Q) : qEq x x := rfl

theorem qEq_symm {x y : Q} (h : qEq x y) : qEq y x := h.symm

theorem qAdd_comm (x y : Q) : qEq (qAdd x y) (qAdd y x) := by
  show (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat (y.den * x.den) =
       (y.num * Int.ofNat x.den + x.num * Int.ofNat y.den) * Int.ofNat (x.den * y.den)
  rw [zadd_comm (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den), Nat.mul_comm y.den x.den]

theorem qMul_comm (x y : Q) : qEq (qMul x y) (qMul y x) := by
  show (x.num * y.num) * Int.ofNat (y.den * x.den) =
       (y.num * x.num) * Int.ofNat (x.den * y.den)
  rw [zmul_comm x.num y.num, Nat.mul_comm y.den x.den]

theorem qLe_add_right {x y : Q} (h : qLe x y) (z : Q) : qLe (qAdd x z) (qAdd y z) := by
  show (x.num * Int.ofNat z.den + z.num * Int.ofNat x.den) * Int.ofNat (y.den * z.den) ≤
       (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) * Int.ofNat (x.den * z.den)
  have hpos : (0 : Int) ≤ Int.ofNat (z.den * z.den) := znonneg_ofNat (z.den * z.den)
  have hm := zle_mul_nonneg_right hpos h
  have hcast : ∀ a b : Nat, Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := fun _ _ => rfl
  rw [hcast y.den z.den, hcast x.den z.den, zadd_mul, zadd_mul]
  have hl1 : x.num * Int.ofNat z.den * (Int.ofNat y.den * Int.ofNat z.den) =
             x.num * Int.ofNat y.den * Int.ofNat (z.den * z.den) := by
    rw [hcast z.den z.den, ← zmul_assoc (x.num * Int.ofNat z.den) (Int.ofNat y.den) (Int.ofNat z.den)]
    rw [zmul_assoc x.num (Int.ofNat z.den) (Int.ofNat y.den), zmul_comm (Int.ofNat z.den) (Int.ofNat y.den)]
    rw [← zmul_assoc x.num (Int.ofNat y.den) (Int.ofNat z.den), zmul_assoc (x.num * Int.ofNat y.den)]
  have hr1 : y.num * Int.ofNat z.den * (Int.ofNat x.den * Int.ofNat z.den) =
             y.num * Int.ofNat x.den * Int.ofNat (z.den * z.den) := by
    rw [hcast z.den z.den, ← zmul_assoc (y.num * Int.ofNat z.den) (Int.ofNat x.den) (Int.ofNat z.den)]
    rw [zmul_assoc y.num (Int.ofNat z.den) (Int.ofNat x.den), zmul_comm (Int.ofNat z.den) (Int.ofNat x.den)]
    rw [← zmul_assoc y.num (Int.ofNat x.den) (Int.ofNat z.den), zmul_assoc (y.num * Int.ofNat x.den)]
  have hz_eq : z.num * Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den) =
               z.num * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den) := by
    rw [← zmul_assoc (z.num * Int.ofNat x.den) (Int.ofNat y.den) (Int.ofNat z.den)]
    rw [← zmul_assoc (z.num * Int.ofNat y.den) (Int.ofNat x.den) (Int.ofNat z.den)]
    rw [zmul_assoc z.num (Int.ofNat x.den) (Int.ofNat y.den), zmul_comm (Int.ofNat x.den) (Int.ofNat y.den)]
    rw [← zmul_assoc z.num (Int.ofNat y.den) (Int.ofNat x.den)]
  rw [hl1, hr1, hz_eq]
  exact zle_add_right hm _

/-! ## Module 1: Nullspace Edit & Sparse Gate Exactness -/

def pAllow {d r : Nat} (U : Mat d r) : Mat d d :=
  zmatMul U (zmatT U)

def pNull {d r : Nat} (s : Int) (U : Mat d r) : Mat d d :=
  zmatSub (zscaleI d s) (pAllow U)

def isScaledOrthonormal {d r : Nat} (s : Int) (U : Mat d r) : Prop :=
  ∀ i j, zmatMul (zmatT U) U i j = zscaleI r s i j

theorem pAllow_symm {d r : Nat} (U : Mat d r) :
    ∀ i j, zmatT (pAllow U) i j = pAllow U i j := by
  intro i j
  unfold pAllow
  rw [zmatT_matMul U (zmatT U) i j]
  rfl

theorem pNull_symm {d r : Nat} (s : Int) (U : Mat d r) :
    ∀ i j, zmatT (pNull s U) i j = pNull s U i j := by
  intro i j
  unfold pNull zmatT zmatSub zscaleI
  rw [kronecker_symm j i]
  have hp := pAllow_symm U i j
  unfold zmatT at hp
  rw [hp]

theorem pAllow_mul_U {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (pAllow U) U i j = zmatScale s U i j := by
  intro i j
  unfold pAllow
  rw [zmatMul_assoc]
  rw [zmatMul_congr_right U (zmatMul (zmatT U) U) (zscaleI r s) hU i j]
  exact zmul_scaleI U s i j

/-- Exact benign subspace annihilation: P_null * U = 0. -/
theorem pNull_mul_U {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (pNull s U) U i j = 0 := by
  intro i j
  unfold pNull
  rw [zmatSub_mul]
  unfold zmatSub
  rw [zscaleI_mul s U i j, pAllow_mul_U s U hU i j, zsub_self]

theorem UT_mul_pAllow {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (zmatT U) (pAllow U) i j = zmatScale s (zmatT U) i j := by
  intro i j
  unfold pAllow
  rw [← zmatMul_assoc]
  rw [zmatMul_congr_left (zmatMul (zmatT U) U) (zscaleI r s) (zmatT U) hU i j]
  exact zscaleI_mul s (zmatT U) i j

theorem UT_mul_pNull {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (zmatT U) (pNull s U) i j = 0 := by
  intro i j
  unfold pNull
  rw [zmatMul_sub]
  unfold zmatSub
  rw [zmul_scaleI (zmatT U) s i j, UT_mul_pAllow s U hU i j, zsub_self]

theorem pAllow_idempotent_scaled {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (pAllow U) (pAllow U) i j = zmatScale s (pAllow U) i j := by
  intro i j
  unfold pAllow
  rw [← zmatMul_assoc]
  rw [zmatMul_congr_left (zmatMul (zmatMul U (zmatT U)) U) (zmatScale s U) (zmatT U) (pAllow_mul_U s U hU) i j]
  exact zmatScale_mul s U (zmatT U) i j

theorem pNull_mul_pAllow_zero {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (pNull s U) (pAllow U) i j = 0 := by
  intro i j
  unfold pAllow
  rw [← zmatMul_assoc]
  rw [zmatMul_congr_left (zmatMul (pNull s U) U) (zmatZero d r) (zmatT U) (pNull_mul_U s U hU) i j]
  exact zmatMul_zero_left (zmatT U) i j

theorem pAllow_mul_pNull_zero {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (pAllow U) (pNull s U) i j = 0 := by
  intro i j
  unfold pAllow
  rw [zmatMul_assoc]
  rw [zmatMul_congr_right U (zmatMul (zmatT U) (pNull s U)) (zmatZero r d) (UT_mul_pNull s U hU) i j]
  exact zmatMul_zero_right U i j

theorem pNull_idempotent_scaled {d r : Nat} (s : Int) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j, zmatMul (pNull s U) (pNull s U) i j = zmatScale s (pNull s U) i j := by
  intro i j
  have h1 : zmatMul (pNull s U) (pNull s U) i j =
            zmatSub (zmatMul (pNull s U) (zscaleI d s)) (zmatMul (pNull s U) (pAllow U)) i j :=
    zmatMul_sub (pNull s U) (zscaleI d s) (pAllow U) i j
  rw [h1]
  unfold zmatSub
  rw [zmul_scaleI (pNull s U) s i j, pNull_mul_pAllow_zero s U hU i j, zsub_zero]

/-- Module 1 Main Theorem (Right-Nullspace Input Protection):
    For any W_base, sparse gate mask M_g, edit Delta, and benign input X_b = U * C
    in the span of U, `(W_base + (M_g ⊙ Delta) * P_null) * X_b = W_base * X_b`. -/
theorem right_null_edit_benign_invariant {m d r n : Nat} (s : Int)
    (Wbase Mg Delta : Mat m d) (U : Mat d r) (C : Mat r n)
    (hU : isScaledOrthonormal s U) :
    ∀ i j,
      zmatMul (zmatAdd Wbase (zmatMul (zhadamardMul Mg Delta) (pNull s U))) (zmatMul U C) i j =
      zmatMul Wbase (zmatMul U C) i j := by
  intro i j
  rw [zmatAdd_mul]
  unfold zmatAdd
  have hzero : zmatMul (zmatMul (zhadamardMul Mg Delta) (pNull s U)) (zmatMul U C) i j = 0 := by
    rw [zmatMul_assoc (zhadamardMul Mg Delta) (pNull s U) (zmatMul U C)]
    have hinner : ∀ t q, zmatMul (pNull s U) (zmatMul U C) t q = 0 := by
      intro t q
      rw [← zmatMul_assoc (pNull s U) U C]
      rw [zmatMul_congr_left (zmatMul (pNull s U) U) (zmatZero d r) C (pNull_mul_U s U hU) t q]
      exact zmatMul_zero_left C t q
    rw [zmatMul_congr_right (zhadamardMul Mg Delta) (zmatMul (pNull s U) (zmatMul U C)) (zmatZero d n) hinner i j]
    exact zmatMul_zero_right (zhadamardMul Mg Delta) i j
  rw [hzero, zadd_zero]

/-- Module 1 Theorem (Output-Whitened Nullspace Edit Invariance):
    Composing any output whitener W_white on the left of the sparse-gated nullspace edit
    still preserves exact zero benign drift on X_b = U * C. -/
theorem whitened_edit_benign_invariant {m d r n : Nat} (s : Int)
    (Wbase Wwhite : Mat m m) (W0 Mg Delta : Mat m d) (U : Mat d r) (C : Mat r n)
    (hU : isScaledOrthonormal s U) :
    ∀ i j,
      zmatMul (zmatAdd W0 (zmatMul Wwhite (zmatMul (zhadamardMul Mg Delta) (pNull s U)))) (zmatMul U C) i j =
      zmatMul W0 (zmatMul U C) i j := by
  intro i j
  have _ := Wbase
  rw [zmatAdd_mul]
  unfold zmatAdd
  have hzero : zmatMul (zmatMul Wwhite (zmatMul (zhadamardMul Mg Delta) (pNull s U))) (zmatMul U C) i j = 0 := by
    rw [zmatMul_assoc Wwhite (zmatMul (zhadamardMul Mg Delta) (pNull s U)) (zmatMul U C)]
    have hmid : ∀ t q, zmatMul (zmatMul (zhadamardMul Mg Delta) (pNull s U)) (zmatMul U C) t q = 0 := by
      intro t q
      rw [zmatMul_assoc (zhadamardMul Mg Delta) (pNull s U) (zmatMul U C)]
      have hinner : ∀ a b, zmatMul (pNull s U) (zmatMul U C) a b = 0 := by
        intro a b
        rw [← zmatMul_assoc (pNull s U) U C]
        rw [zmatMul_congr_left (zmatMul (pNull s U) U) (zmatZero d r) C (pNull_mul_U s U hU) a b]
        exact zmatMul_zero_left C a b
      rw [zmatMul_congr_right (zhadamardMul Mg Delta) (zmatMul (pNull s U) (zmatMul U C)) (zmatZero d n) hinner t q]
      exact zmatMul_zero_right (zhadamardMul Mg Delta) t q
    rw [zmatMul_congr_right Wwhite (zmatMul (zmatMul (zhadamardMul Mg Delta) (pNull s U)) (zmatMul U C)) (zmatZero m n) hmid i j]
    exact zmatMul_zero_right Wwhite i j
  rw [hzero, zadd_zero]

/-- Module 1 Theorem (Left-Nullspace Readout Protection):
    `U^T * (W_base + P_null * (M_g ⊙ Delta)) = U^T * W_base`. -/
theorem left_null_edit_readout_invariant {d r c : Nat} (s : Int)
    (Wbase Mg Delta : Mat d c) (U : Mat d r) (hU : isScaledOrthonormal s U) :
    ∀ i j,
      zmatMul (zmatT U) (zmatAdd Wbase (zmatMul (pNull s U) (zhadamardMul Mg Delta))) i j =
      zmatMul (zmatT U) Wbase i j := by
  intro i j
  rw [zmatMul_add]
  unfold zmatAdd
  have hzero : zmatMul (zmatT U) (zmatMul (pNull s U) (zhadamardMul Mg Delta)) i j = 0 := by
    rw [← zmatMul_assoc]
    rw [zmatMul_congr_left (zmatMul (zmatT U) (pNull s U)) (zmatZero r d) (zhadamardMul Mg Delta) (UT_mul_pNull s U hU) i j]
    exact zmatMul_zero_left (zhadamardMul Mg Delta) i j
  rw [hzero, zadd_zero]

theorem diagMask_mul {n c : Nat} (m : Fin n → Int) (A : Mat n c) :
    ∀ i j, zmatMul (zdiagMask m) A i j = m i * A i j := by
  intro i j
  unfold zmatMul zdiagMask
  have h : sumFin (fun t => m i * kronecker i t * A t j) =
           sumFin (fun t => m i * (kronecker i t * A t j)) := by
    apply sumFin_congr
    intro t
    exact zmul_assoc (m i) (kronecker i t) (A t j)
  rw [h, sumFin_const_mul, sumFin_kronecker_mul i (fun t => A t j)]

theorem mul_diagMask {r n : Nat} (A : Mat r n) (m : Fin n → Int) :
    ∀ i j, zmatMul A (zdiagMask m) i j = A i j * m j := by
  intro i j
  unfold zmatMul zdiagMask
  have h : sumFin (fun t => A i t * (m t * kronecker t j)) =
           sumFin (fun t => kronecker j t * (A i t * m t)) := by
    apply sumFin_congr
    intro t
    rw [kronecker_symm t j, ← zmul_assoc (A i t) (m t) (kronecker j t), zmul_comm (A i t * m t) (kronecker j t)]
  rw [h, sumFin_kronecker_mul j (fun t => A i t * m t)]

/-- Exact commutation characterization between diagonal sparse gate mask D_m and matrix P:
    D_m * P = P * D_m iff for every (i, j), (m_i - m_j) * P_{i,j} = 0. -/
theorem diagMask_commutes_iff {n : Nat} (m : Fin n → Int) (P : Mat n n) :
    (∀ i j, zmatMul (zdiagMask m) P i j = zmatMul P (zdiagMask m) i j) ↔
    (∀ i j, (m i - m j) * P i j = 0) := by
  constructor
  · intro h i j
    have hij := h i j
    rw [diagMask_mul m P i j, mul_diagMask P m i j, zmul_comm (P i j) (m j)] at hij
    rw [zsub_mul, hij, zsub_self]
  · intro h i j
    rw [diagMask_mul m P i j, mul_diagMask P m i j, zmul_comm (P i j) (m j)]
    have hij := h i j
    rw [zsub_mul] at hij
    have hadd := congrArg (fun x => x + m j * P i j) hij
    rw [zsub_add_cancel, zzero_add] at hadd
    exact hadd

theorem mask_idempotent_binary {r c : Nat} (M A : Mat r c)
    (hbin : ∀ i j, M i j = 0 ∨ M i j = 1) :
    ∀ i j, zhadamardMul M (zhadamardMul M A) i j = zhadamardMul M A i j := by
  intro i j
  unfold zhadamardMul
  cases hbin i j with
  | inl h0 => rw [h0, zzero_mul, zzero_mul]
  | inr h1 => rw [h1, zone_mul]

theorem mask_preserves_zero_entries {r c : Nat} (M A : Mat r c) (i : Fin r) (j : Fin c)
    (h : M i j = 0) : zhadamardMul M A i j = 0 := by
  unfold zhadamardMul
  rw [h, zzero_mul]

/-- Concrete 2x2 witness: Mask-AFTER-Nullspace leaks benign drift (= 4 > 0),
    whereas Mask-BEFORE-Nullspace has exact zero drift (= 0). -/
def witnessU2 : Mat 2 1 := fun _ _ => 1
def witnessDelta2 : Mat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 2
  | 1, 0 => 0
  | _, _ => 0
def witnessMask2 : Mat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1
  | _, _ => 0

theorem witnessU2_orthonormal : isScaledOrthonormal 2 witnessU2 := by
  intro i j
  cases i with | mk iv hi => cases j with | mk jv hj =>
    cases iv with
    | zero =>
        cases jv with
        | zero => rfl
        | succ v => exact False.elim (Nat.not_lt_zero v (Nat.lt_of_succ_lt_succ hj))
    | succ v => exact False.elim (Nat.not_lt_zero v (Nat.lt_of_succ_lt_succ hi))

theorem witness_mask_before_null_zero_drift :
    zfrobSq (zmatMul (zmatT witnessU2) (zmatMul (pNull 2 witnessU2) (zhadamardMul witnessMask2 witnessDelta2))) = 0 := rfl

theorem witness_mask_after_null_leaks_four :
    zfrobSq (zmatMul (zmatT witnessU2) (zhadamardMul witnessMask2 (zmatMul (pNull 2 witnessU2) witnessDelta2))) = 4 := rfl

theorem witness_mask_order_strictly_separated :
    zfrobSq (zmatMul (zmatT witnessU2) (zmatMul (pNull 2 witnessU2) (zhadamardMul witnessMask2 witnessDelta2))) <
    zfrobSq (zmatMul (zmatT witnessU2) (zhadamardMul witnessMask2 (zmatMul (pNull 2 witnessU2) witnessDelta2))) := by
  rw [witness_mask_before_null_zero_drift, witness_mask_after_null_leaks_four]
  exact Int.NonNeg.mk 3

theorem zfrob_add_decomp {r c : Nat} (A B : Mat r c) :
    zfrobSq (zmatAdd A B) = zfrobSq A + (2 * zfrobInner A B + zfrobSq B) := by
  unfold zfrobSq zfrobInner zmatAdd
  have hinner : ∀ i : Fin r,
      sumFin (fun j => (A i j + B i j) * (A i j + B i j)) =
      sumFin (fun j => A i j * A i j) + (2 * sumFin (fun j => A i j * B i j) + sumFin (fun j => B i j * B i j)) := by
    intro i
    have h1 : sumFin (fun j => (A i j + B i j) * (A i j + B i j)) =
              sumFin (fun j => A i j * A i j + (2 * (A i j * B i j) + B i j * B i j)) := by
      apply sumFin_congr
      intro j
      exact zsq_add (A i j) (B i j)
    rw [h1, sumFin_add, sumFin_add, sumFin_const_mul]
  rw [sumFin_congr _ _ hinner, sumFin_add, sumFin_add, sumFin_const_mul]

theorem zfrobInner_zero_of_orth {d r c : Nat} (s : Int) (U : Mat d r) (A B : Mat d c)
    (hU : isScaledOrthonormal s U) :
    zfrobInner (zmatMul (pAllow U) A) (zmatMul (pNull s U) B) = 0 := by
  unfold zfrobInner
  have hsum :
      sumFin (fun i => sumFin (fun j => zmatMul (pAllow U) A i j * zmatMul (pNull s U) B i j)) =
      sumFin (fun j => zmatMul (zmatT (zmatMul (pAllow U) A)) (zmatMul (pNull s U) B) j j) := by
    rw [sumFin_swap]
    rfl
  rw [hsum]
  apply sumFin_eq_zero_of_forall
  intro j
  rw [zmatMul_congr_left (zmatT (zmatMul (pAllow U) A)) (zmatMul (zmatT A) (zmatT (pAllow U))) (zmatMul (pNull s U) B)
      (zmatT_matMul (pAllow U) A) j j]
  rw [zmatMul_assoc (zmatT A) (zmatT (pAllow U)) (zmatMul (pNull s U) B)]
  have hmid : ∀ a b, zmatMul (zmatT (pAllow U)) (zmatMul (pNull s U) B) a b = 0 := by
    intro a b
    rw [← zmatMul_assoc]
    have hp : ∀ x y, zmatMul (zmatT (pAllow U)) (pNull s U) x y = 0 := by
      intro x y
      rw [zmatMul_congr_left (zmatT (pAllow U)) (pAllow U) (pNull s U) (pAllow_symm U) x y]
      exact pAllow_mul_pNull_zero s U hU x y
    rw [zmatMul_congr_left (zmatMul (zmatT (pAllow U)) (pNull s U)) (zmatZero d d) B hp a b]
    exact zmatMul_zero_left B a b
  rw [zmatMul_congr_right (zmatT A) (zmatMul (zmatT (pAllow U)) (zmatMul (pNull s U) B)) (zmatZero d c) hmid j j]
  exact zmatMul_zero_right (zmatT A) j j

/-- Exact Pythagorean energy split between benign-subspace projection and nullspace complement. -/
theorem pythagorean_orth_decomp {d r c : Nat} (s : Int) (U : Mat d r) (E : Mat d c)
    (hU : isScaledOrthonormal s U) :
    zfrobSq (zmatScale s E) = zfrobSq (zmatMul (pAllow U) E) + zfrobSq (zmatMul (pNull s U) E) := by
  have hsplit : ∀ i j, zmatScale s E i j = zmatAdd (zmatMul (pAllow U) E) (zmatMul (pNull s U) E) i j := by
    intro i j
    unfold zmatAdd pNull
    rw [zmatSub_mul]
    unfold zmatSub
    rw [zscaleI_mul s E i j, zadd_comm (zmatMul (pAllow U) E i j), zsub_add_cancel]
  have hsq : zfrobSq (zmatScale s E) = zfrobSq (zmatAdd (zmatMul (pAllow U) E) (zmatMul (pNull s U) E)) := by
    unfold zfrobSq
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro j
    rw [hsplit i j]
  rw [hsq, zfrob_add_decomp, zfrobInner_zero_of_orth s U E E hU, zmul_zero, zzero_add]

/-! ## Module 2: Destructive Interference (DI-1 / DI-2), Had.16.3, rho*, Budget, Feistel & BF16 -/

/-! ### 2A. DI-1 Spectral Whitening Amplification Obstruction -/

/-- Worst-case unweighted RTN step scales linearly with whitening factor kappa,
    so squared quantization error bound scales quadratically as kappa^2 * eps0^2. -/
theorem di1_whitening_sq_amplification (kappa eps0 : Int) :
    (kappa * eps0) * (kappa * eps0) = (kappa * kappa) * (eps0 * eps0) := by
  rw [zmul_assoc kappa eps0 (kappa * eps0), ← zmul_assoc eps0 kappa eps0,
      zmul_comm eps0 kappa, zmul_assoc kappa eps0 eps0, ← zmul_assoc kappa kappa (eps0 * eps0)]

theorem di1_amplification_monotone (k1 k2 eps0 : Int)
    (hk1 : (0 : Int) ≤ k1) (hk : k1 ≤ k2) :
    (k1 * eps0) * (k1 * eps0) ≤ (k2 * eps0) * (k2 * eps0) := by
  rw [di1_whitening_sq_amplification k1 eps0, di1_whitening_sq_amplification k2 eps0]
  have hk2 : (0 : Int) ≤ k2 := zle_trans hk1 hk
  have hsq : k1 * k1 ≤ k2 * k2 :=
    zle_trans (zle_mul_nonneg_left hk1 hk) (zle_mul_nonneg_right hk2 hk)
  exact zle_mul_nonneg_right (zsq_nonneg eps0) hsq

theorem di1_kappa_ge_one_worsens (kappa eps0 : Int) (hk : (1 : Int) ≤ kappa) :
    eps0 * eps0 ≤ (kappa * eps0) * (kappa * eps0) := by
  have h := di1_amplification_monotone 1 kappa eps0 (znonneg_ofNat 1) hk
  rw [zone_mul] at h
  exact h

theorem di1_kappa16_witness_256x (eps0 : Int) :
    (16 * eps0) * (16 * eps0) = 256 * (eps0 * eps0) := by
  rw [di1_whitening_sq_amplification 16 eps0]
  rfl

/-! ### 2B. Sloane Hall Class-III Had.16.3 Orthogonality, Parseval, Peak Bound & Isometry -/

def had163Row (r : Nat) : List Int :=
  match r with
  | 0 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1]
  | 2 => [1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1]
  | 3 => [1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1]
  | 4 => [1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1]
  | 5 => [1, -1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1]
  | 6 => [1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1]
  | 7 => [1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1]
  | 8 => [1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1]
  | 9 => [1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, 1]
  | 10 => [1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1, 1, -1]
  | 11 => [1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, 1]
  | 12 => [1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, 1, 1]
  | 13 => [1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1]
  | 14 => [1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1]
  | 15 => [1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1]
  | _ => []

def nthInt (xs : List Int) (k : Nat) : Int :=
  match xs, k with
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: rest, k + 1 => nthInt rest k

def had163Entry (i j : Fin 16) : Int :=
  nthInt (had163Row i.val) j.val

def sylvesterH16Entry (i j : Fin 16) : Int :=
  let p := (i.val % 2) * (j.val % 2) +
           ((i.val / 2) % 2) * ((j.val / 2) % 2) +
           ((i.val / 4) % 2) * ((j.val / 4) % 2) +
           ((i.val / 8) % 2) * ((j.val / 8) % 2)
  if Nat.beq (p % 2) 1 then -1 else 1

def had163Mat : Mat 16 16 := had163Entry

def had163OrthRightBool : Bool :=
  allFin (n := 16) (fun i =>
    allFin (n := 16) (fun j =>
      intBeq (zmatMul had163Mat (zmatT had163Mat) i j) (zscaleI 16 16 i j)))

def had163OrthLeftBool : Bool :=
  allFin (n := 16) (fun i =>
    allFin (n := 16) (fun j =>
      intBeq (zmatMul (zmatT had163Mat) had163Mat i j) (zscaleI 16 16 i j)))

def had163EntrySqBool : Bool :=
  allFin (n := 16) (fun i =>
    allFin (n := 16) (fun j =>
      intBeq (had163Entry i j * had163Entry i j) 1))

theorem had163OrthRightBool_true : had163OrthRightBool = true := rfl
theorem had163OrthLeftBool_true : had163OrthLeftBool = true := rfl
theorem had163EntrySqBool_true : had163EntrySqBool = true := rfl

theorem had163_entry_sq_one (i j : Fin 16) : had163Entry i j * had163Entry i j = 1 :=
  intBeq_true_eq (allFin_true (allFin_true had163EntrySqBool_true i) j)

theorem had163_orthog_right : ∀ i j : Fin 16, zmatMul had163Mat (zmatT had163Mat) i j = zscaleI 16 16 i j :=
  fun i j => intBeq_true_eq (allFin_true (allFin_true had163OrthRightBool_true i) j)

theorem had163_orthog_left : ∀ i j : Fin 16, zmatMul (zmatT had163Mat) had163Mat i j = zscaleI 16 16 i j :=
  fun i j => intBeq_true_eq (allFin_true (allFin_true had163OrthLeftBool_true i) j)

theorem had163_not_symmetric :
    had163Entry ⟨9, Nat.lt_succ_of_le (Nat.le_add_right 9 6)⟩ ⟨1, Nat.lt_succ_of_le (Nat.le_add_right 1 14)⟩ ≠
    had163Entry ⟨1, Nat.lt_succ_of_le (Nat.le_add_right 1 14)⟩ ⟨9, Nat.lt_succ_of_le (Nat.le_add_right 9 6)⟩ := by
  intro h
  cases h

theorem had163_ne_sylvester_H16 :
    had163Entry ⟨9, Nat.lt_succ_of_le (Nat.le_add_right 9 6)⟩ ⟨1, Nat.lt_succ_of_le (Nat.le_add_right 1 14)⟩ ≠
    sylvesterH16Entry ⟨9, Nat.lt_succ_of_le (Nat.le_add_right 9 6)⟩ ⟨1, Nat.lt_succ_of_le (Nat.le_add_right 1 14)⟩ := by
  intro h
  cases h

def matVec {r c : Nat} (A : Mat r c) (x : Fin c → Int) : Fin r → Int :=
  fun i => sumFin (fun j => A i j * x j)

theorem had163_transpose_left_inv (x : Fin 16 → Int) :
    ∀ i : Fin 16, matVec (zmatT had163Mat) (matVec had163Mat x) i = 16 * x i := by
  intro i
  unfold matVec
  have h1 : sumFin (fun t => zmatT had163Mat i t * sumFin (fun j => had163Mat t j * x j)) =
            sumFin (fun t => sumFin (fun j => zmatT had163Mat i t * had163Mat t j * x j)) := by
    apply sumFin_congr
    intro t
    rw [← sumFin_const_mul]
    apply sumFin_congr
    intro j
    exact (zmul_assoc (zmatT had163Mat i t) (had163Mat t j) (x j)).symm
  rw [h1, sumFin_swap]
  have h2 : sumFin (fun j => sumFin (fun t => zmatT had163Mat i t * had163Mat t j * x j)) =
            sumFin (fun j => zmatMul (zmatT had163Mat) had163Mat i j * x j) := by
    apply sumFin_congr
    intro j
    exact sumFin_mul_const (fun t => zmatT had163Mat i t * had163Mat t j) (x j)
  rw [h2]
  have h3 : sumFin (fun j => zmatMul (zmatT had163Mat) had163Mat i j * x j) =
            sumFin (fun j => 16 * (kronecker i j * x j)) := by
    apply sumFin_congr
    intro j
    rw [had163_orthog_left i j]
    unfold zscaleI
    exact zmul_assoc 16 (kronecker i j) (x j)
  rw [h3, sumFin_const_mul, sumFin_kronecker_mul i x]

theorem had163_transpose_right_inv (x : Fin 16 → Int) :
    ∀ i : Fin 16, matVec had163Mat (matVec (zmatT had163Mat) x) i = 16 * x i := by
  intro i
  unfold matVec
  have h1 : sumFin (fun t => had163Mat i t * sumFin (fun j => zmatT had163Mat t j * x j)) =
            sumFin (fun t => sumFin (fun j => had163Mat i t * zmatT had163Mat t j * x j)) := by
    apply sumFin_congr
    intro t
    rw [← sumFin_const_mul]
    apply sumFin_congr
    intro j
    exact (zmul_assoc (had163Mat i t) (zmatT had163Mat t j) (x j)).symm
  rw [h1, sumFin_swap]
  have h2 : sumFin (fun j => sumFin (fun t => had163Mat i t * zmatT had163Mat t j * x j)) =
            sumFin (fun j => zmatMul had163Mat (zmatT had163Mat) i j * x j) := by
    apply sumFin_congr
    intro j
    exact sumFin_mul_const (fun t => had163Mat i t * zmatT had163Mat t j) (x j)
  rw [h2]
  have h3 : sumFin (fun j => zmatMul had163Mat (zmatT had163Mat) i j * x j) =
            sumFin (fun j => 16 * (kronecker i j * x j)) := by
    apply sumFin_congr
    intro j
    rw [had163_orthog_right i j]
    unfold zscaleI
    exact zmul_assoc 16 (kronecker i j) (x j)
  rw [h3, sumFin_const_mul, sumFin_kronecker_mul i x]

theorem matVec_adjoint {r c : Nat} (A : Mat r c) (u : Fin c → Int) (v : Fin r → Int) :
    zdot (matVec A u) v = zdot u (matVec (zmatT A) v) := by
  unfold zdot matVec zmatT
  have h1 : sumFin (fun i => sumFin (fun j => A i j * u j) * v i) =
            sumFin (fun i => sumFin (fun j => A i j * u j * v i)) := by
    apply sumFin_congr
    intro i
    exact (sumFin_mul_const (fun j => A i j * u j) (v i)).symm
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro j
  have h2 : sumFin (fun i => A i j * u j * v i) = sumFin (fun i => u j * (A i j * v i)) := by
    apply sumFin_congr
    intro i
    rw [zmul_comm (A i j) (u j), zmul_assoc (u j) (A i j) (v i)]
  rw [h2, sumFin_const_mul]

/-- Exact Had.16.3 inner-product preservation: <H x, H y> = 16 <x, y>. -/
theorem had163_inner_scale16 (x y : Fin 16 → Int) :
    zdot (matVec had163Mat x) (matVec had163Mat y) = 16 * zdot x y := by
  rw [matVec_adjoint had163Mat x (matVec had163Mat y)]
  unfold zdot
  have h : sumFin (fun i => x i * matVec (zmatT had163Mat) (matVec had163Mat y) i) =
           sumFin (fun i => 16 * (x i * y i)) := by
    apply sumFin_congr
    intro i
    rw [had163_transpose_left_inv y i, ← zmul_assoc, zmul_comm (x i) 16, zmul_assoc]
  rw [h, sumFin_const_mul]

/-- Exact Had.16.3 Parseval energy preservation: ||H x||^2 = 16 ||x||^2. -/
theorem had163_parseval_norm_sq (x : Fin 16 → Int) :
    znormSq (matVec had163Mat x) = 16 * znormSq x :=
  had163_inner_scale16 x x

theorem had163_transpose_parseval_norm_sq (x : Fin 16 → Int) :
    znormSq (matVec (zmatT had163Mat) x) = 16 * znormSq x := by
  show zdot (matVec (zmatT had163Mat) x) (matVec (zmatT had163Mat) x) = 16 * znormSq x
  rw [matVec_adjoint (zmatT had163Mat) x (matVec (zmatT had163Mat) x)]
  unfold zdot znormSq
  have h : sumFin (fun i => x i * matVec (zmatT (zmatT had163Mat)) (matVec (zmatT had163Mat) x) i) =
           sumFin (fun i => 16 * (x i * x i)) := by
    apply sumFin_congr
    intro i
    have ht : matVec (zmatT (zmatT had163Mat)) (matVec (zmatT had163Mat) x) i =
              matVec had163Mat (matVec (zmatT had163Mat) x) i := rfl
    rw [ht, had163_transpose_right_inv x i, ← zmul_assoc, zmul_comm (x i) 16, zmul_assoc]
  rw [h, sumFin_const_mul]
  rfl

theorem sumFin_entry_le_total {n : Nat} (f : Fin n → Int) (hf : ∀ i, (0 : Int) ≤ f i) (k : Fin n) :
    f k ≤ sumFin f := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      unfold sumFin
      cases k with
      | mk val hlt =>
          cases val with
          | zero =>
              have htail := sumFin_nonneg (fun i : Fin m => f i.succ) (fun i => hf i.succ)
              have h := zle_add_right htail (f ⟨0, Nat.zero_lt_succ m⟩)
              rw [zzero_add, zadd_comm] at h
              exact h
          | succ v =>
              have hrec := ih (fun i => f i.succ) (fun i => hf i.succ) ⟨v, Nat.lt_of_succ_lt_succ hlt⟩
              have h0 := hf ⟨0, Nat.zero_lt_succ m⟩
              have h := zle_add_both h0 hrec
              rw [zzero_add] at h
              exact h

/-- Exact Had.16.3 peak-to-average bound: for every coordinate i and every x,
    (H x)_i^2 <= 16 * ||x||^2. -/
theorem had163_peak_bound (x : Fin 16 → Int) (i : Fin 16) :
    (matVec had163Mat x i) * (matVec had163Mat x i) ≤ 16 * znormSq x := by
  rw [← had163_parseval_norm_sq x]
  unfold znormSq zdot
  exact sumFin_entry_le_total (fun j => matVec had163Mat x j * matVec had163Mat x j)
    (fun j => zsq_nonneg _) i

/-- Exact Had.16.3 spike isotropization: on any 1-sparse spike a * e_k,
    EVERY output coordinate has square EXACTLY a^2 (perfect peak-to-average = 1). -/
theorem had163_spike_isotropic (k : Fin 16) (a : Int) (i : Fin 16) :
    matVec had163Mat (fun j => a * kronecker k j) i * matVec had163Mat (fun j => a * kronecker k j) i = a * a := by
  unfold matVec
  have h1 : sumFin (fun j => had163Mat i j * (a * kronecker k j)) =
            sumFin (fun j => kronecker k j * (had163Mat i j * a)) := by
    apply sumFin_congr
    intro j
    rw [zmul_comm a (kronecker k j), ← zmul_assoc (had163Mat i j) (kronecker k j) a,
        zmul_comm (had163Mat i j) (kronecker k j), zmul_assoc]
  rw [h1, sumFin_kronecker_mul k (fun j => had163Mat i j * a)]
  have h2 : (had163Mat i k * a) * (had163Mat i k * a) = (had163Mat i k * had163Mat i k) * (a * a) :=
    di1_whitening_sq_amplification (had163Mat i k) a
  have h1sq : had163Mat i k * had163Mat i k = 1 := had163_entry_sq_one i k
  rw [h2, h1sq, zone_mul]

/-- Exact Had.16.3 Trellis Euclidean distortion isometry:
    ||H^T q - 16 w||^2 = 16 * ||q - H w||^2. -/
theorem had163_distortion_isometry (w q : Fin 16 → Int) :
    znormSq (fun i => matVec (zmatT had163Mat) q i - 16 * w i) =
    16 * znormSq (fun i => q i - matVec had163Mat w i) := by
  have hlin : ∀ i : Fin 16,
      matVec (zmatT had163Mat) (fun j => q j - matVec had163Mat w j) i =
      matVec (zmatT had163Mat) q i - 16 * w i := by
    intro i
    show sumFin (fun j => zmatT had163Mat i j * (q j - matVec had163Mat w j)) =
         sumFin (fun j => zmatT had163Mat i j * q j) - 16 * w i
    have hsub : sumFin (fun j => zmatT had163Mat i j * (q j - matVec had163Mat w j)) =
                sumFin (fun j => zmatT had163Mat i j * q j - zmatT had163Mat i j * matVec had163Mat w j) := by
      apply sumFin_congr
      intro j
      exact zmul_sub _ _ _
    rw [hsub]
    rw [sumFin_sub (fun j => zmatT had163Mat i j * q j) (fun j => zmatT had163Mat i j * matVec had163Mat w j)]
    have hinv : sumFin (fun j => zmatT had163Mat i j * matVec had163Mat w j) = 16 * w i :=
      had163_transpose_left_inv w i
    rw [hinv]
  have heq : znormSq (fun i => matVec (zmatT had163Mat) q i - 16 * w i) =
             znormSq (matVec (zmatT had163Mat) (fun j => q j - matVec had163Mat w j)) := by
    unfold znormSq zdot
    apply sumFin_congr
    intro i
    rw [hlin i]
  rw [heq]
  exact had163_transpose_parseval_norm_sq (fun j => q j - matVec had163Mat w j)

/-! ### 2C. DI-2 Benign-Gram Weighted Error Decomposition & Schur-Complement Reduction -/

/-- Exact post-compilation drift decomposition separating algebraic edit drift
    from quantization leakage eps_Q * X_benign. -/
theorem di2_total_drift_exact_decomp {m d n : Nat} (Edit EpsQ : Mat m d) (Xb : Mat d n) :
    zfrobSq (zmatMul (zmatAdd Edit EpsQ) Xb) =
    zfrobSq (zmatMul Edit Xb) + (2 * zfrobInner (zmatMul Edit Xb) (zmatMul EpsQ Xb) + zfrobSq (zmatMul EpsQ Xb)) := by
  have h : zfrobSq (zmatMul (zmatAdd Edit EpsQ) Xb) =
           zfrobSq (zmatAdd (zmatMul Edit Xb) (zmatMul EpsQ Xb)) := by
    unfold zfrobSq
    apply sumFin_congr
    intro i
    apply sumFin_congr
    intro j
    rw [zmatAdd_mul Edit EpsQ Xb i j]
  rw [h]
  exact zfrob_add_decomp (zmatMul Edit Xb) (zmatMul EpsQ Xb)

/-- When the algebraic edit is nullspace-projected (Edit * X_b = 0),
    100% of post-compilation benign drift is pure quantization leakage ||eps_Q X_b||_F^2. -/
theorem di2_nullspace_drift_pure_quant {m d n : Nat} (Edit EpsQ : Mat m d) (Xb : Mat d n)
    (hnull : ∀ i j, zmatMul Edit Xb i j = 0) :
    zfrobSq (zmatMul (zmatAdd Edit EpsQ) Xb) = zfrobSq (zmatMul EpsQ Xb) := by
  rw [di2_total_drift_exact_decomp Edit EpsQ Xb]
  have h1 : zfrobSq (zmatMul Edit Xb) = 0 := by
    unfold zfrobSq
    apply sumFin_eq_zero_of_forall
    intro i
    apply sumFin_eq_zero_of_forall
    intro j
    rw [hnull i j, zmul_zero]
  have h2 : zfrobInner (zmatMul Edit Xb) (zmatMul EpsQ Xb) = 0 := by
    unfold zfrobInner
    apply sumFin_eq_zero_of_forall
    intro i
    apply sumFin_eq_zero_of_forall
    intro j
    rw [hnull i j, zzero_mul]
  rw [h1, h2, zmul_zero, zzero_add, zzero_add]

/-- Exact DI-2 Schur-Complement ActGram-EF Reduction Law (2-block cleared denominator):
    For any PSD 2x2 benign Gram [[a, b], [b, c]] (c > 0) and first-block quantization residual e1:
    setting c * e2 = -b * e1 yields c * (a e1^2 + 2 b e1 e2 + c e2^2) = (a*c - b^2) * e1^2,
    which strictly cuts weighted drift by b^2 * e1^2 relative to unweighted zero-feedback (e2 = 0). -/
theorem di2_actgram_ef_schur_identity (a b c e1 e2 : Int) (hfb : c * e2 = -(b * e1)) :
    c * (a * (e1 * e1) + (2 * (b * (e1 * e2)) + c * (e2 * e2))) =
    (a * c - b * b) * (e1 * e1) := by
  rw [zmul_add, zmul_add]
  have ht1 : c * (a * (e1 * e1)) = (a * c) * (e1 * e1) := by
    rw [← zmul_assoc c a (e1 * e1), zmul_comm c a]
  have ht2 : c * (2 * (b * (e1 * e2))) = -(2 * ((b * b) * (e1 * e1))) := by
    have hs : c * (2 * (b * (e1 * e2))) = 2 * (b * (e1 * (c * e2))) := by
      rw [← zmul_assoc c 2, zmul_comm c 2, zmul_assoc 2 c]
      rw [← zmul_assoc c b, zmul_comm c b, zmul_assoc b c]
      rw [← zmul_assoc c e1, zmul_comm c e1, zmul_assoc e1 c]
    rw [hs, hfb, zmul_neg, zmul_neg, zmul_neg]
    apply congrArg Neg.neg
    rw [← zmul_assoc e1 b e1, zmul_comm e1 b, zmul_assoc b e1 e1, ← zmul_assoc b b (e1 * e1)]
  have ht3 : c * (c * (e2 * e2)) = (b * b) * (e1 * e1) := by
    have hs : c * (c * (e2 * e2)) = (c * e2) * (c * e2) := by
      rw [di1_whitening_sq_amplification c e2]
      rw [zmul_assoc c c (e2 * e2)]
    rw [hs, hfb, zneg_mul_neg, di1_whitening_sq_amplification b e1]
  rw [ht1, ht2, ht3, zsub_mul]
  have h2bb : 2 * ((b * b) * (e1 * e1)) = (b * b) * (e1 * e1) + (b * b) * (e1 * e1) := by
    have h11 : (2 : Int) = 1 + 1 := rfl
    rw [h11, zadd_mul, zone_mul]
  rw [h2bb, zneg_add, zadd_assoc (-(b * b * (e1 * e1))) (-(b * b * (e1 * e1))) (b * b * (e1 * e1))]
  rw [zadd_comm (-(b * b * (e1 * e1))) (b * b * (e1 * e1)), zadd_neg_self, zadd_zero]
  rfl

theorem di2_actgram_ef_schur_reduces_drift (a b c e1 e2 : Int) (hfb : c * e2 = -(b * e1)) :
    c * (a * (e1 * e1) + (2 * (b * (e1 * e2)) + c * (e2 * e2))) ≤ c * (a * (e1 * e1)) := by
  rw [di2_actgram_ef_schur_identity a b c e1 e2 hfb]
  have ht1 : c * (a * (e1 * e1)) = (a * c) * (e1 * e1) := by
    rw [← zmul_assoc c a (e1 * e1), zmul_comm c a]
  rw [ht1, zsub_mul]
  show Int.NonNeg (a * c * (e1 * e1) - (a * c * (e1 * e1) - b * b * (e1 * e1)))
  have heq : a * c * (e1 * e1) - (a * c * (e1 * e1) - b * b * (e1 * e1)) = (b * e1) * (b * e1) := by
    rw [zsub_eq_add_neg, zsub_eq_add_neg, zneg_add, zneg_neg, ← zadd_assoc, zadd_neg_self, zzero_add]
    exact (di1_whitening_sq_amplification b e1).symm
  rw [heq]
  have hsq := zsq_nonneg (b * e1)
  have hsq' : Int.NonNeg ((b * e1) * (b * e1) - 0) := hsq
  rw [zsub_zero] at hsq'
  exact hsq'

/-- Spectral Band Upper Bound Theorem:
    For nonnegative mode energies E_i and eigenvalues lam_i <= lamBar_i,
    sum_i lam_i * E_i <= sum_i lamBar_i * E_i. -/
theorem di2_spectral_band_upper_bound {n : Nat} (lam lamBar E : Fin n → Int)
    (hE : ∀ i, (0 : Int) ≤ E i) (hlam : ∀ i, lam i ≤ lamBar i) :
    sumFin (fun i => lam i * E i) ≤ sumFin (fun i => lamBar i * E i) := by
  apply sumFin_le_sumFin
  intro i
  exact zle_mul_nonneg_right (hE i) (hlam i)

/-- Spectral Band Constant Envelope: if every mode in a band has eigenvalue <= lamBar,
    then sum_i lam_i * E_i <= lamBar * sum_i E_i. -/
theorem di2_band_constant_envelope {n : Nat} (lam E : Fin n → Int) (lamBar : Int)
    (hE : ∀ i, (0 : Int) ≤ E i) (hlam : ∀ i, lam i ≤ lamBar) :
    sumFin (fun i => lam i * E i) ≤ lamBar * sumFin E := by
  rw [← sumFin_const_mul lamBar E]
  exact di2_spectral_band_upper_bound lam (fun _ => lamBar) E hE hlam

/-- Composed Spectral-Band + Young's Inequality Bound (no cross-term peeking):
    If total band coordinate u_i = d_i + e_i and lam_i <= lamBar, then
    p * q * sum_i lam_i * u_i^2 <= lamBar * (q*(p+q) * ||d||^2 + p*(p+q) * ||e||^2). -/
theorem di2_band_young_composed {n : Nat} (lam d e : Fin n → Int) (lamBar p q : Int)
    (hlam0 : (0 : Int) ≤ lamBar) (hp : (0 : Int) ≤ p) (hq : (0 : Int) ≤ q)
    (hlam : ∀ i, lam i ≤ lamBar) :
    p * q * sumFin (fun i => lam i * ((d i + e i) * (d i + e i))) ≤
    lamBar * (q * (p + q) * znormSq d + p * (p + q) * znormSq e) := by
  have h1 : sumFin (fun i => lam i * ((d i + e i) * (d i + e i))) ≤
            lamBar * sumFin (fun i => (d i + e i) * (d i + e i)) :=
    di2_band_constant_envelope lam (fun i => (d i + e i) * (d i + e i)) lamBar (fun i => zsq_nonneg _) hlam
  have hpq : (0 : Int) ≤ p * q := znonneg_mul hp hq
  have h2 := zle_mul_nonneg_left hpq h1
  have h3 : p * q * (lamBar * sumFin (fun i => (d i + e i) * (d i + e i))) =
            lamBar * sumFin (fun i => p * q * ((d i + e i) * (d i + e i))) := by
    rw [← zmul_assoc, zmul_comm (p * q) lamBar, zmul_assoc, sumFin_const_mul]
  rw [h3] at h2
  have h4 : sumFin (fun i => p * q * ((d i + e i) * (d i + e i))) ≤
            q * (p + q) * znormSq d + p * (p + q) * znormSq e := by
    unfold znormSq zdot
    rw [← sumFin_const_mul, ← sumFin_const_mul, ← sumFin_add]
    apply sumFin_le_sumFin
    intro i
    exact zweighted_young p q (d i) (e i) hp hq
  exact zle_trans h2 (zle_mul_nonneg_left hlam0 h4)

/-! ### 2C-bis. Target-Cannibalization Obstruction & Dual-Gram Joint-Protection Theorems (V1.1) -/

def zmatTrace {n : Nat} (A : Mat n n) : Int :=
  sumFin (fun i => A i i)

def zmatGram {d n : Nat} (X : Mat d n) : Mat d d :=
  zmatMul X (zmatT X)

def zgramLoss {m d : Nat} (Eps : Mat m d) (G : Mat d d) : Int :=
  zmatTrace (zmatMul (zmatMul Eps G) (zmatT Eps))

def zdualGram {d : Nat} (lamQ lamP : Int) (Gb Gt : Mat d d) : Mat d d :=
  zmatAdd (zmatScale lamQ Gb) (zmatScale lamP Gt)

theorem zmatMul_scale {r k c : Nat} (s : Int) (A : Mat r k) (B : Mat k c) :
    ∀ i j, zmatMul A (zmatScale s B) i j = zmatScale s (zmatMul A B) i j := by
  intro i j
  unfold zmatMul zmatScale
  have h1 : sumFin (fun t => A i t * (s * B t j)) =
            sumFin (fun t => s * (A i t * B t j)) := by
    apply sumFin_congr
    intro t
    rw [← zmul_assoc (A i t) s (B t j), zmul_comm (A i t) s, zmul_assoc s (A i t) (B t j)]
  rw [h1]
  exact sumFin_const_mul s (fun t => A i t * B t j)

theorem zgramLoss_eq_zfrobSq {m d n : Nat} (Eps : Mat m d) (X : Mat d n) :
    zgramLoss Eps (zmatGram X) = zfrobSq (zmatMul Eps X) := by
  unfold zgramLoss zmatTrace zmatGram zfrobSq
  apply sumFin_congr
  intro i
  have h1 : ∀ a b, zmatMul Eps (zmatMul X (zmatT X)) a b =
                   zmatMul (zmatMul Eps X) (zmatT X) a b := by
    intro a b
    exact (zmatMul_assoc Eps X (zmatT X) a b).symm
  rw [zmatMul_congr_left (zmatMul Eps (zmatMul X (zmatT X)))
                         (zmatMul (zmatMul Eps X) (zmatT X)) (zmatT Eps) h1 i i]
  rw [zmatMul_assoc (zmatMul Eps X) (zmatT X) (zmatT Eps) i i]
  have h2 : ∀ a b, zmatMul (zmatT X) (zmatT Eps) a b = zmatT (zmatMul Eps X) a b := by
    intro a b
    exact (zmatT_matMul Eps X a b).symm
  rw [zmatMul_congr_right (zmatMul Eps X) (zmatMul (zmatT X) (zmatT Eps))
                          (zmatT (zmatMul Eps X)) h2 i i]
  rfl

theorem zgramLoss_add {m d : Nat} (Eps : Mat m d) (G1 G2 : Mat d d) :
    zgramLoss Eps (zmatAdd G1 G2) = zgramLoss Eps G1 + zgramLoss Eps G2 := by
  unfold zgramLoss zmatTrace
  have hterm : ∀ i,
      zmatMul (zmatMul Eps (zmatAdd G1 G2)) (zmatT Eps) i i =
      zmatMul (zmatMul Eps G1) (zmatT Eps) i i +
      zmatMul (zmatMul Eps G2) (zmatT Eps) i i := by
    intro i
    rw [zmatMul_congr_left (zmatMul Eps (zmatAdd G1 G2))
                           (zmatAdd (zmatMul Eps G1) (zmatMul Eps G2)) (zmatT Eps)
                           (zmatMul_add Eps G1 G2) i i]
    exact zmatAdd_mul (zmatMul Eps G1) (zmatMul Eps G2) (zmatT Eps) i i
  rw [sumFin_congr _ _ hterm]
  exact sumFin_add (fun i => zmatMul (zmatMul Eps G1) (zmatT Eps) i i)
                   (fun i => zmatMul (zmatMul Eps G2) (zmatT Eps) i i)

theorem zgramLoss_scale {m d : Nat} (Eps : Mat m d) (c : Int) (G : Mat d d) :
    zgramLoss Eps (zmatScale c G) = c * zgramLoss Eps G := by
  unfold zgramLoss zmatTrace
  have hterm : ∀ i,
      zmatMul (zmatMul Eps (zmatScale c G)) (zmatT Eps) i i =
      c * zmatMul (zmatMul Eps G) (zmatT Eps) i i := by
    intro i
    rw [zmatMul_congr_left (zmatMul Eps (zmatScale c G))
                           (zmatScale c (zmatMul Eps G)) (zmatT Eps)
                           (zmatMul_scale c Eps G) i i]
    exact zmatScale_mul c (zmatMul Eps G) (zmatT Eps) i i
  rw [sumFin_congr _ _ hterm]
  exact sumFin_const_mul c (fun i => zmatMul (zmatMul Eps G) (zmatT Eps) i i)

theorem zfrobSq_scale {r c : Nat} (a : Int) (A : Mat r c) :
    zfrobSq (zmatScale a A) = (a * a) * zfrobSq A := by
  unfold zfrobSq zmatScale
  have hrow : ∀ i, sumFin (fun j => (a * A i j) * (a * A i j)) =
                   (a * a) * sumFin (fun j => A i j * A i j) := by
    intro i
    have hcell : ∀ j, (a * A i j) * (a * A i j) = (a * a) * (A i j * A i j) := by
      intro j
      exact di1_whitening_sq_amplification a (A i j)
    rw [sumFin_congr _ _ hcell]
    exact sumFin_const_mul (a * a) (fun j => A i j * A i j)
  rw [sumFin_congr _ _ hrow]
  exact sumFin_const_mul (a * a) (fun i => sumFin (fun j => A i j * A i j))

/-- Target-Cannibalization Obstruction (General Algebraic Form):
    If an edit E satisfies benign nullspace invariance E * X_b = 0, then ANY
    quantization residual aligned with E (`Eps = (-alpha) * E`, including complete
    erasure `alpha = 1`) incurs EXACTLY 0 loss under G_benign-only ActGram-EF. -/
theorem target_cannibalization_zero_benign_penalty {m d nb : Nat}
    (alpha : Int) (E : Mat m d) (Xb : Mat d nb)
    (hnull : ∀ i j, zmatMul E Xb i j = 0) :
    zgramLoss (zmatScale (-alpha) E) (zmatGram Xb) = 0 := by
  rw [zgramLoss_eq_zfrobSq]
  unfold zfrobSq
  apply sumFin_eq_zero_of_forall
  intro i
  apply sumFin_eq_zero_of_forall
  intro j
  rw [zmatScale_mul (-alpha) E Xb i j]
  unfold zmatScale
  rw [hnull i j, zmul_zero, zmul_zero]

/-- Target-Cannibalization Obstruction (Full Nullspace Edit Erasure):
    For E = (M_g ⊙ Delta) * P_null(s, U) and X_b = U * C, total cannibalization
    Eps = -E incurs 0 G_benign loss while erasing 100% of target output E * X_t. -/
theorem target_cannibalization_full_erasure_zero_benign_loss {m d r nb nt : Nat}
    (s : Int) (Mg Delta : Mat m d) (U : Mat d r) (C : Mat r nb) (Xt : Mat d nt)
    (hU : isScaledOrthonormal s U) :
    zgramLoss (zmatScale (-1) (zmatMul (zhadamardMul Mg Delta) (pNull s U)))
              (zmatGram (zmatMul U C)) = 0 ∧
    (∀ i j,
      zmatMul (zmatAdd (zmatMul (zhadamardMul Mg Delta) (pNull s U))
                       (zmatScale (-1) (zmatMul (zhadamardMul Mg Delta) (pNull s U))))
              Xt i j = 0) := by
  have hnull : ∀ i j, zmatMul (zmatMul (zhadamardMul Mg Delta) (pNull s U)) (zmatMul U C) i j = 0 := by
    intro i j
    rw [zmatMul_assoc (zhadamardMul Mg Delta) (pNull s U) (zmatMul U C)]
    have hinner : ∀ a b, zmatMul (pNull s U) (zmatMul U C) a b = 0 := by
      intro a b
      rw [← zmatMul_assoc (pNull s U) U C]
      rw [zmatMul_congr_left (zmatMul (pNull s U) U) (zmatZero d r) C (pNull_mul_U s U hU) a b]
      exact zmatMul_zero_left C a b
    rw [zmatMul_congr_right (zhadamardMul Mg Delta) (zmatMul (pNull s U) (zmatMul U C))
                            (zmatZero d nb) hinner i j]
    exact zmatMul_zero_right (zhadamardMul Mg Delta) i j
  constructor
  · exact target_cannibalization_zero_benign_penalty 1
            (zmatMul (zhadamardMul Mg Delta) (pNull s U)) (zmatMul U C) hnull
  · intro i j
    rw [zmatAdd_mul]
    unfold zmatAdd
    rw [zmatScale_mul (-1) (zmatMul (zhadamardMul Mg Delta) (pNull s U)) Xt i j]
    unfold zmatScale
    rw [zneg_mul, zone_mul, zadd_neg_self]

/-- Dual-Gram Joint-Protection Identity (Cleared-Denominator Rational Weight lamP / lamQ):
    Total weighted error under G_dual = lamQ * G_benign + lamP * G_target decomposes
    EXACTLY into lamQ * ||Eps * X_b||_F^2 + lamP * ||Eps * X_t||_F^2. -/
theorem dual_gram_exact_loss_decomp {m d nb nt : Nat}
    (lamQ lamP : Int) (Eps : Mat m d) (Xb : Mat d nb) (Xt : Mat d nt) :
    zgramLoss Eps (zdualGram lamQ lamP (zmatGram Xb) (zmatGram Xt)) =
    lamQ * zfrobSq (zmatMul Eps Xb) + lamP * zfrobSq (zmatMul Eps Xt) := by
  unfold zdualGram
  rw [zgramLoss_add, zgramLoss_scale, zgramLoss_scale, zgramLoss_eq_zfrobSq, zgramLoss_eq_zfrobSq]

/-- Unit-lambda (lambda_tgt = 1) specialization matching V1.1 pre-registered A8_dual:
    G_dual = G_benign + G_target decomposes into benign drift + target drift. -/
theorem dual_gram_unit_lambda_decomp {m d nb nt : Nat}
    (Eps : Mat m d) (Xb : Mat d nb) (Xt : Mat d nt) :
    zgramLoss Eps (zmatAdd (zmatGram Xb) (zmatGram Xt)) =
    zfrobSq (zmatMul Eps Xb) + zfrobSq (zmatMul Eps Xt) := by
  rw [zgramLoss_add, zgramLoss_eq_zfrobSq, zgramLoss_eq_zfrobSq]

/-- Dual-Gram Simultaneous Protection Theorem:
    Any upper bound B on the Dual-Gram loss with lamQ >= 0, lamP >= 0 simultaneously
    bounds BOTH benign drift (lamQ * ||Eps X_b||_F^2 <= B) AND target drift
    (lamP * ||Eps X_t||_F^2 <= B). -/
theorem dual_gram_simultaneous_benign_and_target_bounds {m d nb nt : Nat}
    (lamQ lamP B : Int) (Eps : Mat m d) (Xb : Mat d nb) (Xt : Mat d nt)
    (hQ : (0 : Int) ≤ lamQ) (hP : (0 : Int) ≤ lamP)
    (hB : zgramLoss Eps (zdualGram lamQ lamP (zmatGram Xb) (zmatGram Xt)) ≤ B) :
    lamQ * zfrobSq (zmatMul Eps Xb) ≤ B ∧ lamP * zfrobSq (zmatMul Eps Xt) ≤ B := by
  rw [dual_gram_exact_loss_decomp] at hB
  have hEb : (0 : Int) ≤ lamQ * zfrobSq (zmatMul Eps Xb) := znonneg_mul hQ (zfrobSq_nonneg _)
  have hEt : (0 : Int) ≤ lamP * zfrobSq (zmatMul Eps Xt) := znonneg_mul hP (zfrobSq_nonneg _)
  constructor
  · have hle1 : lamQ * zfrobSq (zmatMul Eps Xb) + 0 ≤
                lamQ * zfrobSq (zmatMul Eps Xb) + lamP * zfrobSq (zmatMul Eps Xt) :=
      zle_add_both (zle_refl _) hEt
    rw [zadd_zero] at hle1
    exact zle_trans hle1 hB
  · have hle2 : 0 + lamP * zfrobSq (zmatMul Eps Xt) ≤
                lamQ * zfrobSq (zmatMul Eps Xb) + lamP * zfrobSq (zmatMul Eps Xt) :=
      zle_add_both hEb (zle_refl _)
    rw [zzero_add] at hle2
    exact zle_trans hle2 hB

/-- Dual-Gram Blocks Target Cannibalization:
    Under G_dual with lamP >= 1, complete erasure Eps = -E of a nullspace edit E
    (E * X_b = 0) with nonzero target steering energy (||E * X_t||_F^2 >= 1) incurs
    strictly positive penalty lamP * ||E * X_t||_F^2 >= 1 (vs 0 under G_benign-only). -/
theorem dual_gram_blocks_target_cannibalization {m d nb nt : Nat}
    (lamQ lamP : Int) (E : Mat m d) (Xb : Mat d nb) (Xt : Mat d nt)
    (hnull : ∀ i j, zmatMul E Xb i j = 0)
    (hP : (1 : Int) ≤ lamP)
    (htgt : (1 : Int) ≤ zfrobSq (zmatMul E Xt)) :
    zgramLoss (zmatScale (-1) E) (zdualGram lamQ lamP (zmatGram Xb) (zmatGram Xt)) =
      lamP * zfrobSq (zmatMul E Xt) ∧
    (1 : Int) ≤ zgramLoss (zmatScale (-1) E) (zdualGram lamQ lamP (zmatGram Xb) (zmatGram Xt)) := by
  have heq :
      zgramLoss (zmatScale (-1) E) (zdualGram lamQ lamP (zmatGram Xb) (zmatGram Xt)) =
      lamP * zfrobSq (zmatMul E Xt) := by
    rw [dual_gram_exact_loss_decomp]
    have hb0 : zfrobSq (zmatMul (zmatScale (-1) E) Xb) = 0 := by
      have h0 := target_cannibalization_zero_benign_penalty 1 E Xb hnull
      rw [zgramLoss_eq_zfrobSq] at h0
      exact h0
    have ht_eq : zfrobSq (zmatMul (zmatScale (-1) E) Xt) = zfrobSq (zmatMul E Xt) := by
      have hsc : ∀ i j, zmatMul (zmatScale (-1) E) Xt i j = zmatScale (-1) (zmatMul E Xt) i j :=
        zmatScale_mul (-1) E Xt
      have hfs : zfrobSq (zmatMul (zmatScale (-1) E) Xt) = zfrobSq (zmatScale (-1) (zmatMul E Xt)) := by
        unfold zfrobSq
        apply sumFin_congr
        intro i
        apply sumFin_congr
        intro j
        rw [hsc i j]
      rw [hfs, zfrobSq_scale (-1) (zmatMul E Xt)]
      have hneg1 : (-1 : Int) * (-1 : Int) = 1 := rfl
      rw [hneg1, zone_mul]
    rw [hb0, zmul_zero, zzero_add, ht_eq]
  constructor
  · exact heq
  · rw [heq]
    have h0P : (0 : Int) ≤ lamP := zle_trans (znonneg_ofNat 1) hP
    have h1 : lamP * 1 ≤ lamP * zfrobSq (zmatMul E Xt) := zle_mul_nonneg_left h0P htgt
    rw [zmul_one] at h1
    exact zle_trans hP h1

/-- Joint-Nullspace Exact Zero-Loss Theorem:
    If quantization residual Eps lies in ker(G_benign) ∩ ker(G_target), then
    benign drift, target drift, and total Dual-Gram loss are all simultaneously 0. -/
theorem dual_gram_joint_nullspace_zero_loss {m d nb nt : Nat}
    (lamQ lamP : Int) (Eps : Mat m d) (Xb : Mat d nb) (Xt : Mat d nt)
    (hb : ∀ i j, zmatMul Eps Xb i j = 0)
    (ht : ∀ i j, zmatMul Eps Xt i j = 0) :
    zgramLoss Eps (zdualGram lamQ lamP (zmatGram Xb) (zmatGram Xt)) = 0 := by
  rw [dual_gram_exact_loss_decomp]
  have h1 : zfrobSq (zmatMul Eps Xb) = 0 := by
    unfold zfrobSq
    apply sumFin_eq_zero_of_forall
    intro i
    apply sumFin_eq_zero_of_forall
    intro j
    rw [hb i j, zmul_zero]
  have h2 : zfrobSq (zmatMul Eps Xt) = 0 := by
    unfold zfrobSq
    apply sumFin_eq_zero_of_forall
    intro i
    apply sumFin_eq_zero_of_forall
    intro j
    rw [ht i j, zmul_zero]
  rw [h1, h2, zmul_zero, zmul_zero, zadd_zero]

/-- Dual-Gram 2-Block Schur-Complement ActGram-EF Reduction Law:
    Applying block-16 Cholesky error feedback to G_dual = lamQ * G_b + lamP * G_t
    monotonically reduces joint benign + target quadratic loss. -/
theorem dual_gram_schur_reduces_joint_loss
    (lamQ lamP ab bb cb at_ bt ct e1 e2 : Int)
    (hfb : (lamQ * cb + lamP * ct) * e2 = -((lamQ * bb + lamP * bt) * e1)) :
    (lamQ * cb + lamP * ct) *
      ((lamQ * ab + lamP * at_) * (e1 * e1) +
        (2 * ((lamQ * bb + lamP * bt) * (e1 * e2)) +
          (lamQ * cb + lamP * ct) * (e2 * e2))) ≤
    (lamQ * cb + lamP * ct) * ((lamQ * ab + lamP * at_) * (e1 * e1)) :=
  di2_actgram_ef_schur_reduces_drift
    (lamQ * ab + lamP * at_) (lamQ * bb + lamP * bt) (lamQ * cb + lamP * ct) e1 e2 hfb

def witnessEditE : Mat 1 2 := fun _ j => if j.val == 0 then 0 else 3
def witnessBenignXb : Mat 2 1 := fun i _ => if i.val == 0 then 2 else 0
def witnessTargetXt : Mat 2 1 := fun i _ => if i.val == 0 then 0 else 4

/-- Concrete 2D Separation Witness:
    Complete cannibalization Eps = -E incurs 0 loss under G_benign-only while erasing
    144 units of target energy, whereas G_dual = G_benign + G_target charges 144. -/
theorem target_cannibalization_vs_dual_gram_witness :
    zgramLoss (zmatScale (-1) witnessEditE) (zmatGram witnessBenignXb) = 0 ∧
    zfrobSq (zmatMul witnessEditE witnessTargetXt) = 144 ∧
    zfrobSq (zmatMul (zmatAdd witnessEditE (zmatScale (-1) witnessEditE)) witnessTargetXt) = 0 ∧
    zgramLoss (zmatScale (-1) witnessEditE)
              (zmatAdd (zmatGram witnessBenignXb) (zmatGram witnessTargetXt)) = 144 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### 2D. Exact rho* Crossover, Zero-Extra-Bit Budget, Feistel Bijection & BF16 Pack -/

/-- Exact prune-vs-Feistel crossover over cleared-denominator naturals:
    With kept energy EK, tail energy EP, high-bit rate aHi/D, low-bit rate aLo/D (aHi < aLo < D),
    pruneLoss = aHi * EK + D * EP and fullLoss = aLo * (EK + EP).
    Then pruneLoss <= fullLoss iff EP * (D - aLo) <= EK * (aLo - aHi). -/
def pruneLossNat (D aHi EK EP : Nat) : Nat := aHi * EK + D * EP
def fullLossNat (aLo EK EP : Nat) : Nat := aLo * (EK + EP)

theorem rho_star_crossover_iff (D aHi aLo EK EP : Nat)
    (h1 : aHi ≤ aLo) (h2 : aLo ≤ D) :
    pruneLossNat D aHi EK EP ≤ fullLossNat aLo EK EP ↔
    EP * (D - aLo) ≤ EK * (aLo - aHi) := by
  unfold pruneLossNat fullLossNat
  rw [Nat.mul_add aLo EK EP]
  have haLo : aHi + (aLo - aHi) = aLo := nat_add_sub_of_le_af h1
  have hD : aLo + (D - aLo) = D := nat_add_sub_of_le_af h2
  have hL : aHi * EK + D * EP = (aHi * EK + aLo * EP) + EP * (D - aLo) := by
    calc aHi * EK + D * EP
        = aHi * EK + (aLo + (D - aLo)) * EP := by rw [hD]
      _ = aHi * EK + (aLo * EP + (D - aLo) * EP) := by rw [nat_add_mul_af]
      _ = (aHi * EK + aLo * EP) + (D - aLo) * EP := by rw [← Nat.add_assoc]
      _ = (aHi * EK + aLo * EP) + EP * (D - aLo) := by rw [Nat.mul_comm (D - aLo) EP]
  have hR : aLo * EK + aLo * EP = (aHi * EK + aLo * EP) + EK * (aLo - aHi) := by
    calc aLo * EK + aLo * EP
        = (aHi + (aLo - aHi)) * EK + aLo * EP := by rw [haLo]
      _ = (aHi * EK + (aLo - aHi) * EK) + aLo * EP := by rw [nat_add_mul_af]
      _ = (aHi * EK + EK * (aLo - aHi)) + aLo * EP := by rw [Nat.mul_comm (aLo - aHi) EK]
      _ = aHi * EK + (EK * (aLo - aHi) + aLo * EP) := by rw [Nat.add_assoc]
      _ = aHi * EK + (aLo * EP + EK * (aLo - aHi)) := by rw [Nat.add_comm (EK * (aLo - aHi)) (aLo * EP)]
      _ = (aHi * EK + aLo * EP) + EK * (aLo - aHi) := by rw [← Nat.add_assoc]
  rw [hL, hR]
  constructor
  · intro h
    exact nat_le_of_add_le_add_left_af h
  · intro h
    exact Nat.add_le_add_left h (aHi * EK + aLo * EP)

theorem rho_star_tie_exact (D aHi aLo EK EP : Nat)
    (h1 : aHi ≤ aLo) (h2 : aLo ≤ D) (htie : EP * (D - aLo) = EK * (aLo - aHi)) :
    pruneLossNat D aHi EK EP = fullLossNat aLo EK EP := by
  have haLo : aHi + (aLo - aHi) = aLo := nat_add_sub_of_le_af h1
  have hD : aLo + (D - aLo) = D := nat_add_sub_of_le_af h2
  unfold pruneLossNat fullLossNat
  rw [Nat.mul_add aLo EK EP]
  calc aHi * EK + D * EP
      = aHi * EK + (aLo + (D - aLo)) * EP := by rw [hD]
    _ = aHi * EK + (aLo * EP + (D - aLo) * EP) := by rw [nat_add_mul_af]
    _ = (aHi * EK + aLo * EP) + EP * (D - aLo) := by rw [← Nat.add_assoc, Nat.mul_comm (D - aLo) EP]
    _ = (aHi * EK + aLo * EP) + EK * (aLo - aHi) := by rw [htie]
    _ = aHi * EK + (aLo * EP + EK * (aLo - aHi)) := by rw [Nat.add_assoc]
    _ = aHi * EK + (EK * (aLo - aHi) + aLo * EP) := by rw [Nat.add_comm (aLo * EP) (EK * (aLo - aHi))]
    _ = (aHi * EK + (aLo - aHi) * EK) + aLo * EP := by rw [← Nat.add_assoc, Nat.mul_comm EK (aLo - aHi)]
    _ = (aHi + (aLo - aHi)) * EK + aLo * EP := by rw [← nat_add_mul_af]
    _ = aLo * EK + aLo * EP := by rw [haLo]

/-- Exact B1 witnesses: (aHi=1/16, aLo=1/10 => rho* = 1/24) and (aHi=1/16, aLo=1/4 => rho* = 1/4). -/
theorem rho_star_witness_1_24 :
    pruneLossNat 80 5 24 1 = fullLossNat 8 24 1 := rfl

theorem rho_star_witness_1_4 :
    pruneLossNat 16 1 4 1 = fullLossNat 4 4 1 := rfl

theorem rho_star_full_wins_above_crossover :
    fullLossNat 8 24 2 < pruneLossNat 80 5 24 2 :=
  Nat.succ_le_succ (Nat.le_add_right 208 71)

/-- Exact zero-extra-bit effective_bpw budget invariant:
    With payload bits = M * K * B, scale bits = M * S, extra metadata bits = 0,
    total stored bits equal M * (K * B + S) with zero overhead over nominal budget. -/
def totalStoredBits (m k b scaleBits extraBits : Nat) : Nat :=
  m * (k * b + scaleBits) + extraBits

theorem effective_bpw_zero_extra_exact (m k b scaleBits : Nat) :
    totalStoredBits m k b scaleBits 0 = m * (k * b + scaleBits) :=
  Nat.add_zero _

theorem effective_bpw_budget_monotone (m k b scaleBits extraBits nomRowBits : Nat)
    (hrow : k * b + scaleBits ≤ nomRowBits) (hextra : extraBits = 0) :
    totalStoredBits m k b scaleBits extraBits ≤ m * nomRowBits := by
  rw [hextra, effective_bpw_zero_extra_exact]
  exact Nat.mul_le_mul_left m hrow

theorem effective_bpw_extra_exceeds_exact_budget (m k b scaleBits extraBits : Nat)
    (hpos : 0 < extraBits) :
    m * (k * b + scaleBits) < totalStoredBits m k b scaleBits extraBits := by
  unfold totalStoredBits
  have h := Nat.add_lt_add_left hpos (m * (k * b + scaleBits))
  rw [Nat.add_zero] at h
  exact h

/-- MiraiS LUT-Free Feistel Hash Constants & Exact Modular Inverses mod 2^32 (literal []). -/
def M32 : Nat := 4294967296
def HASH_MUL : Nat := 0xCFCCB83F
def HASH_MUL_INV : Nat := 0x321337BF
def HASH_INC : Nat := 0x584B4AA3
def HASH_AVAL : Nat := 0x85EBCA6B
def HASH_AVAL_INV : Nat := 0xA5CB9243

def xorBits (fuel a b : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | k + 1 =>
      let bit := if Nat.beq (a % 2) (b % 2) then 0 else 1
      bit + 2 * xorBits k (a / 2) (b / 2)

def feistelFold (x : Nat) : Nat := xorBits 32 x (x / 65536)

def fullFeistelHash (s : Nat) : Nat :=
  feistelFold (((feistelFold ((s * HASH_MUL + HASH_INC) % M32)) * HASH_AVAL) % M32)

def fullFeistelHashInv (y : Nat) : Nat :=
  let h := ((feistelFold y) * HASH_AVAL_INV) % M32
  let t := feistelFold h
  let d := (t + M32 - HASH_INC) % M32
  (d * HASH_MUL_INV) % M32

theorem feistel_mul_inv_right : (HASH_MUL * HASH_MUL_INV) % M32 = 1 := rfl
theorem feistel_mul_inv_left : (HASH_MUL_INV * HASH_MUL) % M32 = 1 := rfl
theorem feistel_aval_inv_right : (HASH_AVAL * HASH_AVAL_INV) % M32 = 1 := rfl
theorem feistel_aval_inv_left : (HASH_AVAL_INV * HASH_AVAL) % M32 = 1 := rfl

theorem feistel_roundtrip_state0 : fullFeistelHashInv (fullFeistelHash 0) = 0 := rfl
theorem feistel_roundtrip_state1 : fullFeistelHashInv (fullFeistelHash 1) = 1 := rfl
theorem feistel_roundtrip_state_deadbeef :
    fullFeistelHashInv (fullFeistelHash 0xDEADBEEF) = 0xDEADBEEF := rfl
theorem feistel_roundtrip_state_max :
    fullFeistelHashInv (fullFeistelHash 0xFFFFFFFF) = 0xFFFFFFFF := rfl

theorem feistel_corrupt_even_multiplier_collision :
    (0 * 0xCFCCB83E) % M32 = (0x80000000 * 0xCFCCB83E) % M32 := rfl

/-- Exact 4-lane SWAR biased_weight_scalar & tight [0, 109] range + BF16 | 0x4300 <= 128 exactness. -/
def biasedWeightByte (b : Nat) : Nat :=
  let s := (b % 4) + ((b / 4) % 4) + ((b / 16) % 4) + ((b / 64) % 4)
  let dither := (3 * (b % 16)) % 16
  s * 8 + dither

def biasedWeightLe109Tree : Bool :=
  allPow2 8 0 (fun b => Nat.ble (biasedWeightByte b) 109)

theorem biasedWeightLe109Tree_true : biasedWeightLe109Tree = true := rfl

theorem biased_weight_byte_le_109 : ∀ b : Fin 256, biasedWeightByte b.val ≤ 109 := by
  intro b
  exact nat_ble_true_le (allPow2_sound 8 0 (fun x => Nat.ble (biasedWeightByte x) 109)
    biasedWeightLe109Tree_true b.val (Nat.zero_le b.val) b.isLt)

theorem biased_weight_byte_max_witness : biasedWeightByte 255 = 109 := rfl
theorem biased_weight_byte_min_witness : biasedWeightByte 0 = 0 := rfl

/-- Exact IEEE-754 BF16 integer decoding of `x ||| 0x4300` minus 128:
    For `x <= 127`: exp=134 (scale=1), mantissa=x => value = 128 + x, minus 128 = x.
    For `x = 128`: bit 7 flips exp to 135 (scale=2), mantissa=0 => value = 256, minus 128 = 128 = x!
    For `x in [129, 255]`: exp=135 (scale=2), mantissa=x-128 => value = 256 + 2*(x-128) = 2*x,
    minus 128 = 2*x - 128 > x (first binade break at x = 129 -> 130). -/
def bf16Or4300DecodedMinus128 (x : Nat) : Nat :=
  if Nat.ble x 127 then x else 2 * x - 128

def bf16ExactLe127Tree : Bool :=
  allPow2 7 0 (fun x => Nat.beq (bf16Or4300DecodedMinus128 x) x)

theorem bf16ExactLe127Tree_true : bf16ExactLe127Tree = true := rfl

theorem bf16_pack_boundary_128_exact : bf16Or4300DecodedMinus128 128 = 128 := rfl

theorem bf16_pack_exact_le_128 : ∀ x : Fin 129, bf16Or4300DecodedMinus128 x.val = x.val := by
  intro x
  cases nat_lt_or_ge_af x.val 128 with
  | inl hlt =>
      exact nat_beq_true_eq (allPow2_sound 7 0 (fun y => Nat.beq (bf16Or4300DecodedMinus128 y) y)
        bf16ExactLe127Tree_true x.val (Nat.zero_le x.val) hlt)
  | inr hge =>
      have hle : x.val ≤ 128 := Nat.le_of_lt_succ x.isLt
      have heq : x.val = 128 := Nat.le_antisymm hle hge
      rw [heq]
      exact bf16_pack_boundary_128_exact

theorem bf16_pack_first_break_129 : bf16Or4300DecodedMinus128 129 = 130 := rfl
theorem bf16_pack_first_break_ne : bf16Or4300DecodedMinus128 129 ≠ 129 :=
  nat_ne_of_beq_false rfl rfl

theorem biased_weight_bf16_exact_headroom (b : Fin 256) :
    bf16Or4300DecodedMinus128 (biasedWeightByte b.val) = biasedWeightByte b.val := by
  have h109 := biased_weight_byte_le_109 b
  have h129 : biasedWeightByte b.val < 129 :=
    Nat.lt_of_le_of_lt h109 (Nat.lt_succ_of_le (Nat.le_add_right 109 19))
  exact bf16_pack_exact_le_128 ⟨biasedWeightByte b.val, h129⟩

theorem biased_weight_headroom_19 : 109 + 19 = 128 := rfl

/-! ## Module 3: End-to-End Proof-Carrying Layer Certificate Schema -/

/-- Exact rational/integer spectral band certificate for one spectral bucket of a compiled layer.
    Cleared common denominator scale: all energies and eigenvalues scaled to exact Nat. -/
structure BandCert where
  lamBarNum : Nat
  editEnergyNum : Nat
  quantEnergyNum : Nat
  youngP : Nat
  youngQ : Nat
  bandBoundNum : Nat

/-- Complete machine-checked certificate for one compiled transformer/linear layer. -/
structure LayerCert where
  layerId : Nat
  mRows : Nat
  kCols : Nat
  bBits : Nat
  scaleBits : Nat
  extraBits : Nat
  nominalRowBits : Nat
  maxBiasedWeight : Nat
  empDriftNum : Nat
  empDriftDen : Nat
  certBoundNum : Nat
  certBoundDen : Nat
  slackCapNum : Nat
  slackCapDen : Nat
  bandCerts : List BandCert

def bandYoungUpper (b : BandCert) : Nat :=
  if Nat.beq b.editEnergyNum 0 then
    b.lamBarNum * b.quantEnergyNum
  else
    b.lamBarNum * (b.youngQ * (b.youngP + b.youngQ) * b.editEnergyNum +
                   b.youngP * (b.youngP + b.youngQ) * b.quantEnergyNum)

def bandYoungDen (b : BandCert) : Nat :=
  if Nat.beq b.editEnergyNum 0 then 1 else b.youngP * b.youngQ

def bandBoundValid (b : BandCert) : Prop :=
  0 < bandYoungDen b ∧ bandYoungUpper b ≤ b.bandBoundNum * bandYoungDen b

def allBandsValid (bs : List BandCert) : Prop :=
  match bs with
  | [] => True
  | b :: rest => bandBoundValid b ∧ allBandsValid rest

def sumBandBounds (bs : List BandCert) : Nat :=
  match bs with
  | [] => 0
  | b :: rest => b.bandBoundNum + sumBandBounds rest

def bitBudgetValid (c : LayerCert) : Prop :=
  c.extraBits = 0 ∧ c.kCols * c.bBits + c.scaleBits ≤ c.nominalRowBits

def bf16HeadroomValid (c : LayerCert) : Prop :=
  c.maxBiasedWeight ≤ 128

def driftCertified (c : LayerCert) : Prop :=
  0 < c.empDriftDen ∧ 0 < c.certBoundDen ∧
  c.empDriftNum * c.certBoundDen ≤ c.certBoundNum * c.empDriftDen

def slackNonVacuous (c : LayerCert) : Prop :=
  0 < c.empDriftNum ∧ 0 < c.slackCapDen ∧
  c.certBoundNum * c.empDriftDen * c.slackCapDen ≤
    c.slackCapNum * c.empDriftNum * c.certBoundDen

def nonEmptyBands (bs : List BandCert) : Prop :=
  match bs with
  | [] => False
  | _ :: _ => True

def bandsAggregateValid (c : LayerCert) : Prop :=
  nonEmptyBands c.bandCerts ∧ allBandsValid c.bandCerts ∧ sumBandBounds c.bandCerts ≤ c.certBoundNum

/-- Master End-to-End Proof-Carrying Layer Certificate Predicate (`pcwsc_layer_cert_valid`). -/
def pcwsc_layer_cert_valid (c : LayerCert) : Prop :=
  bitBudgetValid c ∧
  bf16HeadroomValid c ∧
  bandsAggregateValid c ∧
  driftCertified c ∧
  slackNonVacuous c

theorem pcwsc_layer_cert_implies_budget_ok {c : LayerCert} (h : pcwsc_layer_cert_valid c) :
    totalStoredBits c.mRows c.kCols c.bBits c.scaleBits c.extraBits ≤ c.mRows * c.nominalRowBits :=
  effective_bpw_budget_monotone c.mRows c.kCols c.bBits c.scaleBits c.extraBits c.nominalRowBits
    h.1.2 h.1.1

theorem pcwsc_layer_cert_implies_bf16_exact {c : LayerCert} (h : pcwsc_layer_cert_valid c) :
    bf16Or4300DecodedMinus128 c.maxBiasedWeight = c.maxBiasedWeight := by
  have h128 := h.2.1
  have h129 : c.maxBiasedWeight < 129 := Nat.lt_succ_of_le h128
  exact bf16_pack_exact_le_128 ⟨c.maxBiasedWeight, h129⟩

theorem pcwsc_layer_cert_implies_drift_bound {c : LayerCert} (h : pcwsc_layer_cert_valid c) :
    c.empDriftNum * c.certBoundDen ≤ c.certBoundNum * c.empDriftDen :=
  h.2.2.2.1.2.2

theorem pcwsc_layer_cert_implies_nonvacuous_slack {c : LayerCert} (h : pcwsc_layer_cert_valid c) :
    c.certBoundNum * c.empDriftDen * c.slackCapDen ≤
      c.slackCapNum * c.empDriftNum * c.certBoundDen :=
  h.2.2.2.2.2.2

theorem pcwsc_layer_cert_implies_bands_sum {c : LayerCert} (h : pcwsc_layer_cert_valid c) :
    sumBandBounds c.bandCerts ≤ c.certBoundNum :=
  h.2.2.1.2.2

/-- Exact multi-layer additive aggregation when layers share common scale denominator D:
    if every layer satisfies empDriftNum <= certBoundNum, then total model drift <= total cert bound. -/
def sumEmpDrift (cs : List LayerCert) : Nat :=
  match cs with
  | [] => 0
  | c :: rest => c.empDriftNum + sumEmpDrift rest

def sumCertBound (cs : List LayerCert) : Nat :=
  match cs with
  | [] => 0
  | c :: rest => c.certBoundNum + sumCertBound rest

def allLayersValidCommonDen (D : Nat) (cs : List LayerCert) : Prop :=
  match cs with
  | [] => True
  | c :: rest =>
      pcwsc_layer_cert_valid c ∧
      c.empDriftDen = D ∧
      c.certBoundDen = D ∧
      allLayersValidCommonDen D rest

theorem nat_le_of_mul_pos_right {a b d : Nat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr hle => exact hle
  | inl hlt =>
      have hbad : b * d < a * d := Nat.mul_lt_mul_of_pos_right hlt hd
      exact False.elim (Nat.not_lt.mpr h hbad)

theorem pcwsc_multi_layer_sum_bound (D : Nat) (hD : 0 < D) (cs : List LayerCert)
    (h : allLayersValidCommonDen D cs) :
    sumEmpDrift cs ≤ sumCertBound cs := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
      unfold sumEmpDrift sumCertBound
      have hc := h.1
      have hd1 := h.2.1
      have hd2 := h.2.2.1
      have hrest := ih h.2.2.2
      have hle_mul := pcwsc_layer_cert_implies_drift_bound hc
      rw [hd1, hd2] at hle_mul
      have hle := nat_le_of_mul_pos_right hD hle_mul
      exact nat_le_add_both hle hrest

/-- Decidable kernel checker for LayerCert with axiom-free soundness proof:
    used directly by emitted real-model certificates (`smollm2_360m_cert.lean`). -/
def bandBoundCheck (b : BandCert) : Bool :=
  Nat.ble 1 (bandYoungDen b) && Nat.ble (bandYoungUpper b) (b.bandBoundNum * bandYoungDen b)

def allBandsCheck (bs : List BandCert) : Bool :=
  match bs with
  | [] => true
  | b :: rest => bandBoundCheck b && allBandsCheck rest

def nonEmptyBandsCheck (bs : List BandCert) : Bool :=
  match bs with
  | [] => false
  | _ :: _ => true

def layerCertCheck (c : LayerCert) : Bool :=
  Nat.beq c.extraBits 0 &&
  Nat.ble (c.kCols * c.bBits + c.scaleBits) c.nominalRowBits &&
  Nat.ble c.maxBiasedWeight 128 &&
  nonEmptyBandsCheck c.bandCerts &&
  allBandsCheck c.bandCerts &&
  Nat.ble (sumBandBounds c.bandCerts) c.certBoundNum &&
  Nat.ble 1 c.empDriftDen &&
  Nat.ble 1 c.certBoundDen &&
  Nat.ble (c.empDriftNum * c.certBoundDen) (c.certBoundNum * c.empDriftDen) &&
  Nat.ble 1 c.empDriftNum &&
  Nat.ble 1 c.slackCapDen &&
  Nat.ble (c.certBoundNum * c.empDriftDen * c.slackCapDen)
          (c.slackCapNum * c.empDriftNum * c.certBoundDen)

theorem nonEmptyBandsCheck_sound {bs : List BandCert} (h : nonEmptyBandsCheck bs = true) :
    nonEmptyBands bs := by
  cases bs with
  | nil => cases h
  | cons _ _ => exact True.intro

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

theorem bandBoundCheck_sound {b : BandCert} (h : bandBoundCheck b = true) : bandBoundValid b := by
  unfold bandBoundCheck at h
  exact ⟨nat_ble_true_le (bool_and_left h), nat_ble_true_le (bool_and_right h)⟩

theorem allBandsCheck_sound {bs : List BandCert} (h : allBandsCheck bs = true) : allBandsValid bs := by
  induction bs with
  | nil => exact True.intro
  | cons b rest ih =>
      unfold allBandsCheck at h
      exact ⟨bandBoundCheck_sound (bool_and_left h), ih (bool_and_right h)⟩

/-- Soundness of the executable layer certificate checker (`layerCertCheck c = true → pcwsc_layer_cert_valid c`). -/
theorem layerCertCheck_sound {c : LayerCert} (h : layerCertCheck c = true) :
    pcwsc_layer_cert_valid c := by
  unfold layerCertCheck at h
  have h12 := bool_and_right h
  have h11r := bool_and_left h
  have h11 := bool_and_right h11r
  have h10r := bool_and_left h11r
  have h10 := bool_and_right h10r
  have h9r := bool_and_left h10r
  have h9 := bool_and_right h9r
  have h8r := bool_and_left h9r
  have h8 := bool_and_right h8r
  have h7r := bool_and_left h8r
  have h7 := bool_and_right h7r
  have h6r := bool_and_left h7r
  have h6 := bool_and_right h6r
  have h5r := bool_and_left h6r
  have h5 := bool_and_right h5r
  have h4r := bool_and_left h5r
  have h4 := bool_and_right h4r
  have h3r := bool_and_left h4r
  have h3 := bool_and_right h3r
  have h2r := bool_and_left h3r
  have h2 := bool_and_right h2r
  have h1 := bool_and_left h2r
  refine ⟨⟨nat_beq_true_eq h1, nat_ble_true_le h2⟩,
          nat_ble_true_le h3,
          ⟨nonEmptyBandsCheck_sound h4, allBandsCheck_sound h5, nat_ble_true_le h6⟩,
          ⟨nat_ble_true_le h7, nat_ble_true_le h8, nat_ble_true_le h9⟩,
          ⟨nat_ble_true_le h10, nat_ble_true_le h11, nat_ble_true_le h12⟩⟩

/-! ### Reference Valid Certificate & R5 Planted-Fault Rejection Theorems -/

def refValidCert : LayerCert :=
  { layerId := 0
    mRows := 960
    kCols := 960
    bBits := 2
    scaleBits := 16
    extraBits := 0
    nominalRowBits := 1936
    maxBiasedWeight := 109
    empDriftNum := 100
    empDriftDen := 1000
    certBoundNum := 180
    certBoundDen := 1000
    slackCapNum := 3
    slackCapDen := 1
    bandCerts := [
      { lamBarNum := 10, editEnergyNum := 0, quantEnergyNum := 6, youngP := 1, youngQ := 1, bandBoundNum := 60 },
      { lamBarNum := 3, editEnergyNum := 5, quantEnergyNum := 15, youngP := 1, youngQ := 2, bandBoundNum := 120 }
    ] }

theorem refValidCert_valid : pcwsc_layer_cert_valid refValidCert :=
  layerCertCheck_sound rfl

def r5BadBudgetCert : LayerCert := { refValidCert with extraBits := 1 }
def r5BadDriftCert : LayerCert := { refValidCert with empDriftNum := 200 }
def r5BadSlackCert : LayerCert := { refValidCert with certBoundNum := 400 }
def r5BadBf16Cert : LayerCert := { refValidCert with maxBiasedWeight := 129 }
def r5BadBandCert : LayerCert :=
  { refValidCert with bandCerts := [
      { lamBarNum := 10, editEnergyNum := 0, quantEnergyNum := 25, youngP := 1, youngQ := 1, bandBoundNum := 100 }
    ] }

theorem r5_fault_extra_bits_rejected : ¬ pcwsc_layer_cert_valid r5BadBudgetCert := by
  intro h
  have h0 : (1 : Nat) = 0 := h.1.1
  cases h0

theorem r5_fault_drift_exceeds_bound_rejected : ¬ pcwsc_layer_cert_valid r5BadDriftCert := by
  intro h
  have hle : 200000 ≤ 180000 := pcwsc_layer_cert_implies_drift_bound h
  have hgt : 180000 < 200000 := Nat.lt_succ_of_le (Nat.le_add_right 180000 19999)
  exact Nat.not_lt.mpr hle hgt

theorem r5_fault_vacuous_slack_rejected : ¬ pcwsc_layer_cert_valid r5BadSlackCert := by
  intro h
  have hle : 400000 ≤ 300000 := pcwsc_layer_cert_implies_nonvacuous_slack h
  have hgt : 300000 < 400000 := Nat.lt_succ_of_le (Nat.le_add_right 300000 99999)
  exact Nat.not_lt.mpr hle hgt

theorem r5_fault_bf16_overflow_rejected : ¬ pcwsc_layer_cert_valid r5BadBf16Cert := by
  intro h
  have hle : 129 ≤ 128 := h.2.1
  have hgt : 128 < 129 := Nat.lt_succ_of_le (Nat.le_refl 128)
  exact Nat.not_lt.mpr hle hgt

def r5EmptyBandsCert : LayerCert :=
  { refValidCert with bandCerts := [] }

theorem r5_fault_band_bound_violated_rejected : ¬ pcwsc_layer_cert_valid r5BadBandCert := by
  intro h
  have hle : 250 ≤ 100 := h.2.2.1.2.1.1.2
  have hgt : 100 < 250 := Nat.lt_succ_of_le (Nat.le_add_right 100 149)
  exact Nat.not_lt.mpr hle hgt

theorem r5_fault_empty_bands_rejected : ¬ pcwsc_layer_cert_valid r5EmptyBandsCert := by
  intro h
  exact h.2.2.1.1

end PCWSCCompositionCert
