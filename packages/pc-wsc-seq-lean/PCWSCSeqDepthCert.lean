/-
SPDX-License-Identifier: Apache-2.0
Proof-carrying sequential multi-layer weight-space compiler certificate library (PC-WSC-Seq).
-/

namespace PCWSCSeqDepthCert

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


abbrev Vec (n : Nat) := Fin n → Int

def vadd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i

def vsub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i

def vneg {n : Nat} (u : Vec n) : Vec n := fun i => -u i

def vscale {n : Nat} (a : Int) (u : Vec n) : Vec n := fun i => a * u i

def vdot {n : Nat} (u v : Vec n) : Int := sumFin (fun i => u i * v i)

def vnormSq {n : Nat} (u : Vec n) : Int := vdot u u

def projNum {n : Nat} (u v : Vec n) : Int := vdot u v

def orthResid {n : Nat} (u v : Vec n) : Vec n :=
  vsub (vscale (vnormSq u) v) (vscale (projNum u v) u)

theorem vadd_point {n : Nat} (u v : Vec n) (i : Fin n) : vadd u v i = u i + v i := rfl

theorem vsub_point {n : Nat} (u v : Vec n) (i : Fin n) : vsub u v i = u i - v i := rfl

theorem vneg_point {n : Nat} (u : Vec n) (i : Fin n) : vneg u i = -u i := rfl

theorem vscale_point {n : Nat} (a : Int) (u : Vec n) (i : Fin n) : vscale a u i = a * u i := rfl

theorem vadd_comm_point {n : Nat} (u v : Vec n) (i : Fin n) :
    vadd u v i = vadd v u i := zadd_comm (u i) (v i)

theorem vadd_assoc_point {n : Nat} (u v w : Vec n) (i : Fin n) :
    vadd (vadd u v) w i = vadd u (vadd v w) i := zadd_assoc (u i) (v i) (w i)

theorem vadd_zero_point {n : Nat} (u : Vec n) (i : Fin n) :
    vadd u (fun _ => 0) i = u i := zadd_zero (u i)

theorem vzero_add_point {n : Nat} (u : Vec n) (i : Fin n) :
    vadd (fun _ => 0) u i = u i := zzero_add (u i)

theorem vadd_neg_self_point {n : Nat} (u : Vec n) (i : Fin n) :
    vadd u (vneg u) i = 0 := zadd_neg_self (u i)

theorem vsub_self_point {n : Nat} (u : Vec n) (i : Fin n) :
    vsub u u i = 0 := zsub_self (u i)

theorem vsub_eq_vadd_neg_point {n : Nat} (u v : Vec n) (i : Fin n) :
    vsub u v i = vadd u (vneg v) i := rfl

theorem vneg_neg_point {n : Nat} (u : Vec n) (i : Fin n) :
    vneg (vneg u) i = u i := zneg_neg (u i)

theorem vscale_zero_point {n : Nat} (u : Vec n) (i : Fin n) :
    vscale 0 u i = 0 := zzero_mul (u i)

theorem vscale_one_point {n : Nat} (u : Vec n) (i : Fin n) :
    vscale 1 u i = u i := zone_mul (u i)

theorem vscale_neg_point {n : Nat} (a : Int) (u : Vec n) (i : Fin n) :
    vscale a (vneg u) i = vneg (vscale a u) i := zmul_neg a (u i)

theorem vneg_scale_point {n : Nat} (a : Int) (u : Vec n) (i : Fin n) :
    vscale (-a) u i = vneg (vscale a u) i := zneg_mul a (u i)

theorem vscale_add_point {n : Nat} (a : Int) (u v : Vec n) (i : Fin n) :
    vscale a (vadd u v) i = vadd (vscale a u) (vscale a v) i := zmul_add a (u i) (v i)

theorem vadd_scale_point {n : Nat} (a b : Int) (u : Vec n) (i : Fin n) :
    vscale (a + b) u i = vadd (vscale a u) (vscale b u) i := zadd_mul a b (u i)

theorem vscale_mul_point {n : Nat} (a b : Int) (u : Vec n) (i : Fin n) :
    vscale (a * b) u i = vscale a (vscale b u) i := zmul_assoc a b (u i)

theorem vdot_comm {n : Nat} (u v : Vec n) : vdot u v = vdot v u := by
  unfold vdot
  apply sumFin_congr
  intro i
  exact zmul_comm (u i) (v i)

theorem vdot_add_left {n : Nat} (u v w : Vec n) :
    vdot (vadd u v) w = vdot u w + vdot v w := by
  unfold vdot vadd
  have h : sumFin (fun i => (u i + v i) * w i) = sumFin (fun i => u i * w i + v i * w i) := by
    apply sumFin_congr
    intro i
    exact zadd_mul (u i) (v i) (w i)
  rw [h]
  exact sumFin_add (fun i => u i * w i) (fun i => v i * w i)

theorem vdot_add_right {n : Nat} (u v w : Vec n) :
    vdot u (vadd v w) = vdot u v + vdot u w := by
  rw [vdot_comm u (vadd v w), vdot_add_left v w u, vdot_comm v u, vdot_comm w u]

theorem vdot_sub_left {n : Nat} (u v w : Vec n) :
    vdot (vsub u v) w = vdot u w - vdot v w := by
  unfold vdot vsub
  have h : sumFin (fun i => (u i - v i) * w i) = sumFin (fun i => u i * w i - v i * w i) := by
    apply sumFin_congr
    intro i
    exact zsub_mul (u i) (v i) (w i)
  rw [h]
  exact sumFin_sub (fun i => u i * w i) (fun i => v i * w i)

theorem vdot_sub_right {n : Nat} (u v w : Vec n) :
    vdot u (vsub v w) = vdot u v - vdot u w := by
  rw [vdot_comm u (vsub v w), vdot_sub_left v w u, vdot_comm v u, vdot_comm w u]

theorem vdot_scale_left {n : Nat} (a : Int) (u v : Vec n) :
    vdot (vscale a u) v = a * vdot u v := by
  unfold vdot vscale
  have h : sumFin (fun i => a * u i * v i) = sumFin (fun i => a * (u i * v i)) := by
    apply sumFin_congr
    intro i
    exact zmul_assoc a (u i) (v i)
  rw [h]
  exact sumFin_const_mul a (fun i => u i * v i)

theorem vdot_scale_right {n : Nat} (a : Int) (u v : Vec n) :
    vdot u (vscale a v) = a * vdot u v := by
  rw [vdot_comm u (vscale a v), vdot_scale_left a v u, vdot_comm v u]


theorem sumFin_neg {n : Nat} (f : Fin n → Int) :
    sumFin (fun i => -f i) = -sumFin f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [sumFin_succ, sumFin_succ f, ih (fun i => f i.succ), zneg_add]

theorem vdot_neg_left {n : Nat} (u v : Vec n) :
    vdot (vneg u) v = -vdot u v := by
  unfold vdot vneg
  have h : sumFin (fun i => -u i * v i) = sumFin (fun i => -(u i * v i)) := by
    apply sumFin_congr
    intro i
    exact zneg_mul (u i) (v i)
  rw [h]
  exact sumFin_neg (fun i => u i * v i)

theorem vdot_neg_right {n : Nat} (u v : Vec n) :
    vdot u (vneg v) = -vdot u v := by
  rw [vdot_comm u (vneg v), vdot_neg_left v u, vdot_comm v u]

theorem vnormSq_nonneg {n : Nat} (u : Vec n) : 0 ≤ vnormSq u := by
  unfold vnormSq vdot
  apply sumFin_nonneg
  intro i
  exact zsq_nonneg (u i)

theorem vnormSq_zero : vnormSq (fun _ : Fin 0 => 0) = 0 := rfl

theorem vdot_zero_left {n : Nat} (v : Vec n) : vdot (fun _ : Fin n => 0) v = 0 := by
  unfold vdot
  apply sumFin_eq_zero_of_forall
  intro i
  exact zzero_mul (v i)

theorem vdot_zero_right {n : Nat} (u : Vec n) : vdot u (fun _ : Fin n => 0) = 0 := by
  rw [vdot_comm u (fun _ : Fin n => 0)]
  exact vdot_zero_left u

theorem vnormSq_vadd_expand {n : Nat} (u v : Vec n) :
    vnormSq (vadd u v) = vnormSq u + (2 * vdot u v + vnormSq v) := by
  unfold vnormSq vdot vadd
  have h : sumFin (fun i => (u i + v i) * (u i + v i)) =
      sumFin (fun i => u i * u i + (2 * (u i * v i) + v i * v i)) := by
    apply sumFin_congr
    intro i
    exact zsq_add (u i) (v i)
  rw [h, sumFin_add]
  have h2 : sumFin (fun i => 2 * (u i * v i) + v i * v i) =
      sumFin (fun i => 2 * (u i * v i)) + sumFin (fun i => v i * v i) :=
    sumFin_add (fun i => 2 * (u i * v i)) (fun i => v i * v i)
  rw [h2, sumFin_const_mul]

theorem vnormSq_vsub_expand {n : Nat} (u v : Vec n) :
    vnormSq (vsub u v) = vnormSq u + vnormSq v - 2 * vdot u v := by
  unfold vnormSq vdot vsub
  have h : sumFin (fun i => (u i - v i) * (u i - v i)) =
      sumFin (fun i => u i * u i + v i * v i - 2 * (u i * v i)) := by
    apply sumFin_congr
    intro i
    exact zsq_sub (u i) (v i)
  rw [h]
  have h1 : sumFin (fun i => u i * u i + v i * v i - 2 * (u i * v i)) =
      sumFin (fun i => u i * u i + v i * v i) - sumFin (fun i => 2 * (u i * v i)) :=
    sumFin_sub (fun i => u i * u i + v i * v i) (fun i => 2 * (u i * v i))
  rw [h1]
  have h2 : sumFin (fun i => u i * u i + v i * v i) =
      sumFin (fun i => u i * u i) + sumFin (fun i => v i * v i) :=
    sumFin_add (fun i => u i * u i) (fun i => v i * v i)
  rw [h2, sumFin_const_mul]

theorem pythagoras_vadd {n : Nat} (u v : Vec n) (h : vdot u v = 0) :
    vnormSq (vadd u v) = vnormSq u + vnormSq v := by
  rw [vnormSq_vadd_expand u v, h, zmul_zero, zzero_add]

theorem pythagoras_vsub {n : Nat} (u v : Vec n) (h : vdot u v = 0) :
    vnormSq (vsub u v) = vnormSq u + vnormSq v := by
  rw [vnormSq_vsub_expand u v, h, zmul_zero, zsub_zero]

theorem vdot_congr_left {n : Nat} (u v w : Vec n) (h : ∀ i, u i = v i) :
    vdot u w = vdot v w := by
  unfold vdot
  apply sumFin_congr
  intro i
  rw [h i]

theorem vdot_congr_right {n : Nat} (u v w : Vec n) (h : ∀ i, v i = w i) :
    vdot u v = vdot u w := by
  unfold vdot
  apply sumFin_congr
  intro i
  rw [h i]

theorem vnormSq_congr {n : Nat} (u v : Vec n) (h : ∀ i, u i = v i) :
    vnormSq u = vnormSq v := by
  unfold vnormSq
  exact (vdot_congr_left u v u h).trans (vdot_congr_right v u v h)

abbrev Layer := Nat × Nat

def driftRec (d : Nat) (ls : List Layer) : Nat :=
  match ls with
  | [] => d
  | l :: ls => driftRec (l.1 * d + l.2) ls

def suffixProd (ls : List Layer) : Nat :=
  match ls with
  | [] => 1
  | l :: ls => l.1 * suffixProd ls

def telescopicSum (ls : List Layer) : Nat :=
  match ls with
  | [] => 0
  | l :: ls => l.2 * suffixProd ls + telescopicSum ls

theorem nat_mul3_rotate (a b c : Nat) : a * b * c = b * (a * c) := by
  rw [nat_mul_assoc_af a b c, Nat.mul_comm b c, ← nat_mul_assoc_af a c b, Nat.mul_comm (a * c) b]

theorem drift_expand_step (a d e P T : Nat) :
    (a * d + e) * P + T = d * (a * P) + (e * P + T) := by
  rw [nat_add_mul_af (a * d) e P, nat_mul3_rotate a d P, Nat.add_assoc]

theorem driftRec_closed (d : Nat) (ls : List Layer) :
    driftRec d ls = d * suffixProd ls + telescopicSum ls := by
  induction ls generalizing d with
  | nil =>
      rw [driftRec, suffixProd, telescopicSum, Nat.mul_one, Nat.add_zero]
  | cons l ls ih =>
      rw [driftRec, ih (l.1 * d + l.2), suffixProd, telescopicSum]
      exact drift_expand_step l.1 d l.2 (suffixProd ls) (telescopicSum ls)

theorem driftRec_zero_closed (ls : List Layer) :
    driftRec 0 ls = telescopicSum ls := by
  rw [driftRec_closed 0 ls, Nat.zero_mul, Nat.zero_add]

theorem suffixProd_nil : suffixProd [] = 1 := rfl

theorem suffixProd_cons (l : Layer) (ls : List Layer) :
    suffixProd (l :: ls) = l.1 * suffixProd ls := rfl

theorem telescopicSum_nil : telescopicSum [] = 0 := rfl

theorem telescopicSum_cons (l : Layer) (ls : List Layer) :
    telescopicSum (l :: ls) = l.2 * suffixProd ls + telescopicSum ls := rfl

theorem driftRec_nil (d : Nat) : driftRec d [] = d := rfl

theorem driftRec_cons (d : Nat) (l : Layer) (ls : List Layer) :
    driftRec d (l :: ls) = driftRec (l.1 * d + l.2) ls := rfl

theorem driftRec_append (d : Nat) (xs ys : List Layer) :
    driftRec d (xs ++ ys) = driftRec (driftRec d xs) ys := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
      rw [List.cons_append, driftRec, driftRec, ih]

theorem suffixProd_append (xs ys : List Layer) :
    suffixProd (xs ++ ys) = suffixProd xs * suffixProd ys := by
  induction xs with
  | nil =>
      rw [List.nil_append, suffixProd, Nat.one_mul]
  | cons x xs ih =>
      rw [List.cons_append, suffixProd, suffixProd, ih, nat_mul_assoc_af]

theorem nat_mul_add_swap (a b c d : Nat) :
    (a + b) * c + d = a * c + (b * c + d) := by
  rw [nat_add_mul_af, Nat.add_assoc]

theorem telescopicSum_append_step (e P T Q Q0 : Nat) :
    (e * (P * Q) + T * Q) + Q0 = e * (P * Q) + (T * Q + Q0) := by
  rw [Nat.add_assoc]

theorem telescopicSum_append (xs ys : List Layer) :
    telescopicSum (xs ++ ys) = telescopicSum xs * suffixProd ys + telescopicSum ys := by
  induction xs with
  | nil =>
      rw [List.nil_append, telescopicSum, Nat.zero_mul, Nat.zero_add]
  | cons x xs ih =>
      rw [List.cons_append, telescopicSum, telescopicSum, ih, suffixProd_append, ← nat_mul_assoc_af x.2 (suffixProd xs) (suffixProd ys)]
      rw [nat_mul_add_swap (x.2 * suffixProd xs) (telescopicSum xs) (suffixProd ys) (telescopicSum ys)]

theorem driftRec_append_closed (d : Nat) (xs ys : List Layer) :
    driftRec d (xs ++ ys) =
      (d * suffixProd xs + telescopicSum xs) * suffixProd ys + telescopicSum ys := by
  rw [driftRec_append, driftRec_closed (driftRec d xs) ys, driftRec_closed d xs]

inductive LayersLe : List Layer → List Layer → Prop where
  | nil : LayersLe [] []
  | cons {l r : Layer} {ls rs : List Layer} :
      l.1 ≤ r.1 → l.2 ≤ r.2 → LayersLe ls rs → LayersLe (l :: ls) (r :: rs)

theorem LayersLe_nil_nil : LayersLe [] [] := LayersLe.nil

theorem LayersLe_cons_inv1 {l r : Layer} {ls rs : List Layer} (h : LayersLe (l :: ls) (r :: rs)) : l.1 ≤ r.1 := by
  cases h with
  | cons h1 _ _ => exact h1

theorem LayersLe_cons_inv2 {l r : Layer} {ls rs : List Layer} (h : LayersLe (l :: ls) (r :: rs)) : l.2 ≤ r.2 := by
  cases h with
  | cons _ h2 _ => exact h2

theorem LayersLe_cons_tail {l r : Layer} {ls rs : List Layer} (h : LayersLe (l :: ls) (r :: rs)) : LayersLe ls rs := by
  cases h with
  | cons _ _ ht => exact ht

theorem driftRec_mono_rec (ls : List Layer) :
    ∀ (d e : Nat) (rs : List Layer), d ≤ e → LayersLe ls rs → driftRec d ls ≤ driftRec e rs := by
  induction ls with
  | nil =>
      intro d e rs hd h
      cases h with
      | nil => exact hd
  | cons l ls ih =>
      intro d e rs hd h
      cases h with
      | cons h1 h2 ht =>
          have hm : l.1 * d ≤ _ * e := nat_mul_le_mul_both h1 hd
          have hs : l.1 * d + l.2 ≤ _ * e + _ := nat_le_add_both hm h2
          exact ih (l.1 * d + l.2) (_ * e + _) _ hs ht

theorem driftRec_mono {d e : Nat} {ls rs : List Layer} (hd : d ≤ e) (h : LayersLe ls rs) :
    driftRec d ls ≤ driftRec e rs :=
  driftRec_mono_rec ls d e rs hd h

theorem suffixProd_mono {ls rs : List Layer} (h : LayersLe ls rs) :
    suffixProd ls ≤ suffixProd rs := by
  induction h with
  | nil => exact Nat.le_refl 1
  | cons h1 _ _ ih => exact nat_mul_le_mul_both h1 ih

theorem telescopicSum_mono {ls rs : List Layer} (h : LayersLe ls rs) :
    telescopicSum ls ≤ telescopicSum rs := by
  induction h with
  | nil => exact Nat.le_refl 0
  | cons _ h2 ht ih =>
      have hp : suffixProd _ ≤ suffixProd _ := suffixProd_mono ht
      have hm : _ * suffixProd _ ≤ _ * suffixProd _ := nat_mul_le_mul_both h2 hp
      exact nat_le_add_both hm ih

theorem nonneg_exists_ofNat : ∀ {d : Int}, Int.NonNeg d → ∃ n : Nat, d = Int.ofNat n
  | _, Int.NonNeg.mk n => ⟨n, rfl⟩

theorem int_one_eq_ofNat : (1 : Int) = Int.ofNat 1 := rfl

theorem int_ofNat_add_one (x : Nat) : Int.ofNat x + 1 = Int.ofNat (x + 1) := by
  rw [int_one_eq_ofNat, ← d_pos x, ← d_pos 1, d_add, Nat.add_zero]
  exact d_pos (x + 1)

theorem zpos_ofNat_succ (n : Nat) : 0 < Int.ofNat (n + 1) := by
  change Int.NonNeg (Int.ofNat (n + 1) - (0 + 1))
  have hsub : Int.ofNat (n + 1) - (0 + 1) = Int.ofNat n := by
    rw [zzero_add (1 : Int), int_one_eq_ofNat, ← d_pos (n + 1), ← d_pos 1, d_sub, Nat.add_zero, Nat.zero_add]
    exact d_pos_shift n 1
  rw [hsub]
  exact Int.NonNeg.mk n

theorem zpos_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rcases nonneg_exists_ofNat ha with ⟨x, hax⟩
  rcases nonneg_exists_ofNat hb with ⟨y, hby⟩
  rw [zzero_add (1 : Int)] at hax
  rw [zzero_add (1 : Int)] at hby
  have hx : a = Int.ofNat (x + 1) := by
    have hadd := congrArg (fun z => z + 1) hax
    rw [zsub_add_cancel] at hadd
    rw [int_ofNat_add_one x] at hadd
    exact hadd
  have hy : b = Int.ofNat (y + 1) := by
    have hadd := congrArg (fun z => z + 1) hby
    rw [zsub_add_cancel] at hadd
    rw [int_ofNat_add_one y] at hadd
    exact hadd
  rw [hx, hy]
  change 0 < Int.ofNat ((x + 1) * (y + 1))
  have hs : (x + 1) * (y + 1) = ((x + 1) * y + x) + 1 := by
    change (x + 1) * y + (x + 1) = (x + 1) * y + x + 1
    rw [Nat.add_succ]
  rw [hs]
  exact zpos_ofNat_succ ((x + 1) * y + x)

theorem zsq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => exact False.elim (ha rfl)
      | succ k =>
          change 0 < Int.ofNat (Nat.succ k * Nat.succ k)
          have hpos : Nat.succ k * Nat.succ k = (Nat.succ k * k + k) + 1 := by
            change Nat.succ k * k + Nat.succ k = Nat.succ k * k + k + 1
            rw [Nat.add_succ]
          rw [hpos]
          exact zpos_ofNat_succ (Nat.succ k * k + k)
  | negSucc k =>
      change 0 < Int.ofNat (Nat.succ k * Nat.succ k)
      have hpos : Nat.succ k * Nat.succ k = (Nat.succ k * k + k) + 1 := by
        change Nat.succ k * k + Nat.succ k = Nat.succ k * k + k + 1
        rw [Nat.add_succ]
      rw [hpos]
      exact zpos_ofNat_succ (Nat.succ k * k + k)

theorem vnormSq_scale {n : Nat} (a : Int) (u : Vec n) :
    vnormSq (vscale a u) = a * a * vnormSq u := by
  unfold vnormSq vdot vscale
  have h : sumFin (fun i => a * u i * (a * u i)) = sumFin (fun i => a * a * (u i * u i)) := by
    apply sumFin_congr
    intro i
    rw [zmul_assoc a (u i) (a * u i), ← zmul_assoc (u i) a (u i), zmul_comm (u i) a, zmul_assoc a (u i) (u i), ← zmul_assoc a a (u i * u i)]
  rw [h]
  exact sumFin_const_mul (a * a) (fun i => u i * u i)

def gramErr {n : Nat} (a : Int) (x y : Vec n) : Int := vnormSq (vsub y (vscale a x))

theorem stale_leak_exact {n : Nat} (e x delta : Vec n) (h : vdot e x = 0) :
    vdot e (vadd x delta) = vdot e delta := by
  rw [vdot_add_right, h, zzero_add]

theorem gram_fit_point {n : Nat} (stale opt : Int) (x y : Vec n) (i : Fin n) :
    vsub y (vscale stale x) i = vadd (vsub y (vscale opt x)) (vscale (opt - stale) x) i := by
  change y i - stale * x i = (y i - opt * x i) + (opt - stale) * x i
  rw [zsub_eq_add_neg (opt : Int) stale, zadd_mul, zsub_eq_add_neg (y i) (opt * x i), zsub_eq_add_neg (y i) (stale * x i)]
  rw [zneg_mul stale (x i)]
  rw [← zadd_assoc (y i + -(opt * x i)) (opt * x i) (-(stale * x i))]
  rw [zadd_assoc (y i) (-(opt * x i)) (opt * x i), zadd_comm (-(opt * x i)) (opt * x i), zadd_neg_self, zadd_zero]

theorem gram_decompose_point {n : Nat} (stale opt : Int) (x y : Vec n) (i : Fin n) :
    vsub y (vscale stale x) i = vadd (vsub y (vscale opt x)) (vscale (opt - stale) x) i :=
  gram_fit_point stale opt x y i

theorem gramErr_identity {n : Nat} (stale opt : Int) (x y : Vec n)
    (hnorm : vdot (vsub y (vscale opt x)) x = 0) :
    gramErr stale x y = gramErr opt x y + (stale - opt) * (stale - opt) * vnormSq x := by
  unfold gramErr
  have hpt : ∀ i, vsub y (vscale stale x) i = vadd (vsub y (vscale opt x)) (vscale (opt - stale) x) i :=
    gram_decompose_point stale opt x y
  have hc := vnormSq_congr (vsub y (vscale stale x)) (vadd (vsub y (vscale opt x)) (vscale (opt - stale) x)) hpt
  rw [hc]
  have horth : vdot (vsub y (vscale opt x)) (vscale (opt - stale) x) = 0 := by
    rw [vdot_scale_right, hnorm, zmul_zero]
  rw [pythagoras_vadd (vsub y (vscale opt x)) (vscale (opt - stale) x) horth]
  rw [vnormSq_scale (opt - stale) x]
  have hdiffsq : (opt - stale) * (opt - stale) = (stale - opt) * (stale - opt) := by
    have hn : stale - opt = -(opt - stale) := by
      rw [zsub_eq_add_neg stale opt, zsub_eq_add_neg opt stale, zneg_add, zneg_neg]
      exact zadd_comm stale (-opt)
    rw [hn, zneg_mul_neg]
  rw [hdiffsq]

theorem gramErr_minimal {n : Nat} (stale opt : Int) (x y : Vec n)
    (hnorm : vdot (vsub y (vscale opt x)) x = 0) :
    gramErr opt x y ≤ gramErr stale x y := by
  rw [gramErr_identity stale opt x y hnorm]
  have hs := zsq_nonneg (stale - opt)
  have hn := vnormSq_nonneg x
  have hp := znonneg_mul hs hn
  show Int.NonNeg (gramErr opt x y + (stale - opt) * (stale - opt) * vnormSq x - gramErr opt x y)
  have heq : gramErr opt x y + (stale - opt) * (stale - opt) * vnormSq x - gramErr opt x y =
      (stale - opt) * (stale - opt) * vnormSq x := by
    rw [zadd_comm (gramErr opt x y) ((stale - opt) * (stale - opt) * vnormSq x)]
    exact zadd_sub_cancel ((stale - opt) * (stale - opt) * vnormSq x) (gramErr opt x y)
  rw [heq]
  have hp' : Int.NonNeg ((stale - opt) * (stale - opt) * vnormSq x - 0) := hp
  rw [zsub_zero] at hp'
  exact hp'

theorem gramErr_strict_gt {n : Nat} (stale opt : Int) (x y : Vec n)
    (hnorm : vdot (vsub y (vscale opt x)) x = 0)
    (hd : stale ≠ opt) (hx : 0 < vnormSq x) :
    gramErr opt x y < gramErr stale x y := by
  rw [gramErr_identity stale opt x y hnorm]
  have hdn : stale - opt ≠ 0 := by
    intro hz
    apply hd
    have hadd := congrArg (fun z => z + opt) hz
    rw [zsub_add_cancel] at hadd
    exact hadd.trans (zzero_add opt)
  have hsq := zsq_pos_of_ne_zero (stale - opt) hdn
  have hp := zpos_mul_pos hsq hx
  change Int.NonNeg (gramErr opt x y + (stale - opt) * (stale - opt) * vnormSq x - (gramErr opt x y + 1))
  have heq : gramErr opt x y + (stale - opt) * (stale - opt) * vnormSq x - (gramErr opt x y + 1) =
      (stale - opt) * (stale - opt) * vnormSq x - 1 := by
    rw [zsub_eq_add_neg, zneg_add, zadd_four_swap (gramErr opt x y) ((stale - opt) * (stale - opt) * vnormSq x) (-(gramErr opt x y)) (-1)]
    rw [zadd_neg_self, zzero_add]
    rfl
  rw [heq, ← zzero_add (1 : Int)]
  exact hp

def scaledSum (S : Nat) (ls : List Layer) : Nat :=
  match ls with
  | [] => 0
  | l :: ls => (S * l.2) * suffixProd ls + S * scaledSum S ls

def Steps (S : Nat) (h : Nat → Nat) (ls : List Layer) : Prop :=
  match ls with
  | [] => True
  | l :: ls => S * h 1 ≤ l.1 * h 0 + S * l.2 ∧ Steps S (fun i => h (i + 1)) ls

theorem scaledSum_nil (S : Nat) : scaledSum S [] = 0 := rfl

theorem scaledSum_cons (S : Nat) (l : Layer) (ls : List Layer) :
    scaledSum S (l :: ls) = (S * l.2) * suffixProd ls + S * scaledSum S ls := rfl

theorem Steps_nil (S : Nat) (h : Nat → Nat) : Steps S h [] := True.intro

theorem Steps_cons_inv1 {S : Nat} {h : Nat → Nat} {l : Layer} {ls : List Layer}
    (hs : Steps S h (l :: ls)) : S * h 1 ≤ l.1 * h 0 + S * l.2 := hs.1

theorem Steps_cons_tail {S : Nat} {h : Nat → Nat} {l : Layer} {ls : List Layer}
    (hs : Steps S h (l :: ls)) : Steps S (fun i => h (i + 1)) ls := hs.2

theorem nat_le_mul_right_scale {a b c : Nat} (h : a ≤ b) : c * a ≤ c * b :=
  Nat.mul_le_mul_left c h

theorem nat_le_mul_right_scale2 {a b c : Nat} (h : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h

theorem nat_pow_succ_left (S n : Nat) : S ^ (n + 1) = S * S ^ n := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem nat_shift_one (h : Nat → Nat) (i : Nat) : (fun j => h (j + 1)) i = h (i + 1) := rfl

theorem scaled_depth_rec (S : Nat) (ls : List Layer) :
    ∀ (h : Nat → Nat) (d : Nat), Steps S h ls → h 0 ≤ d →
      S ^ ls.length * h ls.length ≤ d * suffixProd ls + scaledSum S ls := by
  induction ls with
  | nil =>
      intro h d hs hd
      rw [List.length, Nat.pow_zero, Nat.one_mul, suffixProd, Nat.mul_one, scaledSum, Nat.add_zero]
      exact hd
  | cons l ls ih =>
      intro h d hs hd
      have htail := ih (fun i => h (i + 1)) (h 1) hs.2 (Nat.le_refl (h 1))
      have hmul0 : S * (S ^ ls.length * h (ls.length + 1)) ≤
          S * (h 1 * suffixProd ls + scaledSum S ls) :=
        nat_le_mul_right_scale htail
      have hdist : S * (h 1 * suffixProd ls + scaledSum S ls) =
          S * (h 1 * suffixProd ls) + S * scaledSum S ls := Nat.mul_add S (h 1 * suffixProd ls) (scaledSum S ls)
      rw [hdist] at hmul0
      have hleft : S ^ (ls.length + 1) * h (ls.length + 1) =
          S * (S ^ ls.length * h (ls.length + 1)) := by
        rw [nat_pow_succ_left S ls.length, nat_mul_assoc_af]
      rw [← hleft] at hmul0
      have hswap : S * (h 1 * suffixProd ls) = (S * h 1) * suffixProd ls := by
        rw [← nat_mul_assoc_af]
      rw [hswap] at hmul0
      have hstepmul : (S * h 1) * suffixProd ls ≤ (l.1 * h 0 + S * l.2) * suffixProd ls :=
        nat_le_mul_right_scale2 hs.1
      have hcomb : (S * h 1) * suffixProd ls + S * scaledSum S ls ≤
          (l.1 * h 0 + S * l.2) * suffixProd ls + S * scaledSum S ls :=
        Nat.add_le_add_right hstepmul (S * scaledSum S ls)
      have hpre := Nat.le_trans hmul0 hcomb
      have hinit : l.1 * h 0 ≤ l.1 * d := Nat.mul_le_mul_left l.1 hd
      have hinitadd : l.1 * h 0 + S * l.2 ≤ l.1 * d + S * l.2 :=
        Nat.add_le_add_right hinit (S * l.2)
      have hinitmul : (l.1 * h 0 + S * l.2) * suffixProd ls ≤
          (l.1 * d + S * l.2) * suffixProd ls :=
        nat_le_mul_right_scale2 hinitadd
      have hcomb2 : (l.1 * h 0 + S * l.2) * suffixProd ls + S * scaledSum S ls ≤
          (l.1 * d + S * l.2) * suffixProd ls + S * scaledSum S ls :=
        Nat.add_le_add_right hinitmul (S * scaledSum S ls)
      have halmost := Nat.le_trans hpre hcomb2
      have hexpand : (l.1 * d + S * l.2) * suffixProd ls + S * scaledSum S ls =
          d * (l.1 * suffixProd ls) + ((S * l.2) * suffixProd ls + S * scaledSum S ls) :=
        drift_expand_step l.1 d (S * l.2) (suffixProd ls) (S * scaledSum S ls)
      rw [hexpand] at halmost
      exact halmost

theorem scaled_depth_bound (S : Nat) (h : Nat → Nat) (d : Nat) (ls : List Layer)
    (hs : Steps S h ls) (hd : h 0 ≤ d) :
    S ^ ls.length * h ls.length ≤ d * suffixProd ls + scaledSum S ls :=
  scaled_depth_rec S ls h d hs hd

theorem scaledSum_one (ls : List Layer) : scaledSum 1 ls = telescopicSum ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      rw [scaledSum, telescopicSum, Nat.one_mul, Nat.one_mul, ih]

theorem unscaled_depth_bound (h : Nat → Nat) (d : Nat) (ls : List Layer)
    (hs : Steps 1 h ls) (hd : h 0 ≤ d) :
    h ls.length ≤ driftRec d ls := by
  have hb := scaled_depth_bound 1 h d ls hs hd
  rw [driftRec_closed]
  have hp : 1 ^ ls.length * h ls.length = h ls.length := by
    rw [Nat.one_pow, Nat.one_mul]
  rw [hp] at hb
  rw [scaledSum_one ls] at hb
  exact hb

theorem unscaled_depth_closed (h : Nat → Nat) (d : Nat) (ls : List Layer)
    (hs : Steps 1 h ls) (hd : h 0 ≤ d) :
    h ls.length ≤ d * suffixProd ls + telescopicSum ls := by
  have hb := unscaled_depth_bound h d ls hs hd
  rw [driftRec_closed] at hb
  exact hb

def geoSum (A n : Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => A ^ n + geoSum A n

def LayersUB (A E : Nat) (ls : List Layer) : Prop :=
  match ls with
  | [] => True
  | l :: ls => l.1 ≤ A ∧ l.2 ≤ E ∧ LayersUB A E ls

theorem geoSum_zero (A : Nat) : geoSum A 0 = 0 := rfl

theorem geoSum_succ (A n : Nat) : geoSum A (n + 1) = A ^ n + geoSum A n := rfl

theorem LayersUB_nil (A E : Nat) : LayersUB A E [] := True.intro

theorem LayersUB_cons_inv1 {A E : Nat} {l : Layer} {ls : List Layer}
    (h : LayersUB A E (l :: ls)) : l.1 ≤ A := h.1

theorem LayersUB_cons_inv2 {A E : Nat} {l : Layer} {ls : List Layer}
    (h : LayersUB A E (l :: ls)) : l.2 ≤ E := h.2.1

theorem LayersUB_cons_tail {A E : Nat} {l : Layer} {ls : List Layer}
    (h : LayersUB A E (l :: ls)) : LayersUB A E ls := h.2.2

theorem suffixProd_ub_pow (A E : Nat) (ls : List Layer) (h : LayersUB A E ls) :
    suffixProd ls ≤ A ^ ls.length := by
  induction ls with
  | nil =>
      exact Nat.le_refl 1
  | cons l ls ih =>
      rw [suffixProd, List.length, Nat.pow_succ, Nat.mul_comm (A ^ ls.length) A]
      exact nat_mul_le_mul_both h.1 (ih h.2.2)

theorem layersUB_weaken_err {A E F : Nat} {ls : List Layer} (hEF : E ≤ F) :
    LayersUB A E ls → LayersUB A F ls := by
  induction ls with
  | nil =>
      intro h
      exact True.intro
  | cons l ls ih =>
      intro h
      exact ⟨h.1, Nat.le_trans h.2.1 hEF, ih h.2.2⟩

theorem telescopic_uniform_bound (A E : Nat) (ls : List Layer) (h : LayersUB A E ls) :
    telescopicSum ls ≤ E * geoSum A ls.length := by
  induction ls with
  | nil =>
      exact Nat.zero_le 0
  | cons l ls ih =>
      have hp : suffixProd ls ≤ A ^ ls.length := suffixProd_ub_pow A E ls h.2.2
      have hm : l.2 * suffixProd ls ≤ E * A ^ ls.length := nat_mul_le_mul_both h.2.1 hp
      have ht : telescopicSum ls ≤ E * geoSum A ls.length := ih h.2.2
      have hsum : l.2 * suffixProd ls + telescopicSum ls ≤ E * A ^ ls.length + E * geoSum A ls.length :=
        nat_le_add_both hm ht
      have hgeo : geoSum A (l :: ls).length = A ^ ls.length + geoSum A ls.length := rfl
      have hdist : E * (A ^ ls.length + geoSum A ls.length) = E * A ^ ls.length + E * geoSum A ls.length :=
        Nat.mul_add E (A ^ ls.length) (geoSum A ls.length)
      rw [hgeo, hdist]
      exact hsum

theorem geoSum_one (n : Nat) : geoSum 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [geoSum, Nat.one_pow, ih, Nat.add_comm]

theorem telescopic_uniform_one_bound (E : Nat) (ls : List Layer) (h : LayersUB 1 E ls) :
    telescopicSum ls ≤ ls.length * E := by
  have hb := telescopic_uniform_bound 1 E ls h
  rw [geoSum_one ls.length, Nat.mul_comm] at hb
  exact hb

def lastErr : List Layer → Nat
  | [] => 0
  | l :: rest =>
      match rest with
      | [] => l.2
      | r :: rs => lastErr (r :: rs)

inductive ZeroFactors : List Layer → Prop where
  | nil : ZeroFactors []
  | cons {l : Layer} {ls : List Layer} : l.1 = 0 → ZeroFactors ls → ZeroFactors (l :: ls)

theorem zeroFactors_tail {l : Layer} {ls : List Layer} (h : ZeroFactors (l :: ls)) : ZeroFactors ls := by
  cases h with
  | cons _ ht => exact ht

theorem zeroFactors_head {l : Layer} {ls : List Layer} (h : ZeroFactors (l :: ls)) : l.1 = 0 := by
  cases h with
  | cons h1 _ => exact h1

theorem suffixProd_zero_of_cons_zero (l : Layer) (ls : List Layer) (hz : l.1 = 0) :
    suffixProd (l :: ls) = 0 := by
  rw [suffixProd, hz, Nat.zero_mul]

theorem telescopic_zero_factors (ls : List Layer) (hz : ZeroFactors ls) :
    telescopicSum ls = lastErr ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      cases ls with
      | nil =>
          rw [telescopicSum, suffixProd, telescopicSum, Nat.mul_one, Nat.add_zero]
          rfl
      | cons l2 ls2 =>
          have hzt : ZeroFactors (l2 :: ls2) := zeroFactors_tail hz
          have hp : suffixProd (l2 :: ls2) = 0 := suffixProd_zero_of_cons_zero l2 ls2 (zeroFactors_head hzt)
          rw [telescopicSum, hp, Nat.mul_zero, Nat.zero_add]
          exact ih hzt

def spanOp {n m : Nat} (blocks : List (Vec n × Vec m)) (x : Vec n) : Vec m :=
  match blocks with
  | [] => fun _ => 0
  | (u, w) :: tail => vadd (vscale (vdot u x) w) (spanOp tail x)

def OrthToBlocks {n m : Nat} (blocks : List (Vec n × Vec m)) (x : Vec n) : Prop :=
  match blocks with
  | [] => True
  | (u, _) :: tail => vdot u x = 0 ∧ OrthToBlocks tail x

def AllInputOrth {n m : Nat} (u : Vec n) (blocks : List (Vec n × Vec m)) : Prop :=
  match blocks with
  | [] => True
  | (v, _) :: tail => vdot u v = 0 ∧ AllInputOrth u tail

def SpanOrth {n m : Nat} (blocks : List (Vec n × Vec m)) : Prop :=
  match blocks with
  | [] => True
  | (u, _) :: tail => AllInputOrth u tail ∧ SpanOrth tail

theorem spanOp_nil_point {n m : Nat} (x : Vec n) (i : Fin m) :
    spanOp ([] : List (Vec n × Vec m)) x i = 0 := rfl

theorem spanOp_cons_point {n m : Nat} (u : Vec n) (w : Vec m)
    (tail : List (Vec n × Vec m)) (x : Vec n) (i : Fin m) :
    spanOp ((u, w) :: tail) x i = vadd (vscale (vdot u x) w) (spanOp tail x) i := rfl

theorem OrthToBlocks_tail {n m : Nat} {u : Vec n} {w : Vec m}
    {tail : List (Vec n × Vec m)} {x : Vec n}
    (h : OrthToBlocks ((u, w) :: tail) x) : OrthToBlocks tail x := h.2

theorem OrthToBlocks_head {n m : Nat} {u : Vec n} {w : Vec m}
    {tail : List (Vec n × Vec m)} {x : Vec n}
    (h : OrthToBlocks ((u, w) :: tail) x) : vdot u x = 0 := h.1

theorem spanOp_zero_of_orth {n m : Nat} (blocks : List (Vec n × Vec m)) (x : Vec n)
    (h : OrthToBlocks blocks x) (i : Fin m) :
    spanOp blocks x i = 0 := by
  induction blocks generalizing i with
  | nil => rfl
  | cons b tail ih =>
      cases b with
      | mk u w =>
          rw [spanOp]
          have hz : vdot u x = 0 := h.1
          rw [hz, vadd_point, vscale_point, zzero_mul, zzero_add]
          exact ih h.2 i

theorem vadd_congr_point {n : Nat} (u1 u2 v1 v2 : Vec n)
    (hu : ∀ i, u1 i = u2 i) (hv : ∀ i, v1 i = v2 i) (i : Fin n) :
    vadd u1 v1 i = vadd u2 v2 i := by
  rw [vadd_point, vadd_point, hu i, hv i]

theorem vscale_congr_scalar_point {n : Nat} (a b : Int) (u : Vec n)
    (h : a = b) (i : Fin n) : vscale a u i = vscale b u i := by
  rw [vscale_point, vscale_point, h]

theorem spanOp_vadd_ignore_perp {n m : Nat} (blocks : List (Vec n × Vec m))
    (p perp : Vec n) (h : OrthToBlocks blocks perp) (i : Fin m) :
    spanOp blocks (vadd p perp) i = spanOp blocks p i := by
  induction blocks generalizing i with
  | nil => rfl
  | cons b tail ih =>
      cases b with
      | mk u w =>
          rw [spanOp, spanOp]
          have hd : vdot u (vadd p perp) = vdot u p := by
            rw [vdot_add_right, h.1, zadd_zero]
          have hs : ∀ j, vscale (vdot u (vadd p perp)) w j = vscale (vdot u p) w j := by
            intro j
            exact vscale_congr_scalar_point (vdot u (vadd p perp)) (vdot u p) w hd j
          exact vadd_congr_point (vscale (vdot u (vadd p perp)) w) (vscale (vdot u p) w)
            (spanOp tail (vadd p perp)) (spanOp tail p) hs (fun j => ih h.2 j) i

theorem absorption_resid_zero_point {n : Nat} (W A : Vec n → Vec n) (x r : Vec n)
    (h : ∀ i, A x i = r i) (i : Fin n) :
    vsub (vadd (W x) (A x)) (vadd (W x) r) i = 0 := by
  rw [vsub_point, vadd_point, vadd_point, h i]
  exact zsub_self (W x i + r i)

theorem absorption_resid_norm_zero {n : Nat} (W A : Vec n → Vec n) (x r : Vec n)
    (h : ∀ i, A x i = r i) :
    vnormSq (vsub (vadd (W x) (A x)) (vadd (W x) r)) = 0 := by
  unfold vnormSq vdot
  apply sumFin_eq_zero_of_forall
  intro i
  rw [absorption_resid_zero_point W A x r h i]
  exact zmul_zero 0

theorem vdot_scale_both {n : Nat} (a b : Int) (u v : Vec n) :
    vdot (vscale a u) (vscale b v) = a * b * vdot u v := by
  rw [vdot_scale_left, vdot_scale_right, ← zmul_assoc]

theorem orthogonal_ridge_norm {n : Nat} (D a : Int) (r c : Vec n)
    (horth : vdot r c = 0) :
    vnormSq (vsub (vscale D r) (vscale a c)) =
      D * D * vnormSq r + a * a * vnormSq c := by
  have horth2 : vdot (vscale D r) (vscale a c) = 0 := by
    rw [vdot_scale_both, horth, zmul_zero]
  rw [pythagoras_vsub (vscale D r) (vscale a c) horth2]
  rw [vnormSq_scale D r, vnormSq_scale a c]

theorem zle_sq_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) :
    a * a ≤ b * b := by
  have h1 : a * a ≤ b * a := zle_mul_nonneg_right ha h
  have h2 : b * a ≤ b * b := zle_mul_nonneg_left hb h
  exact zle_trans h1 h2

theorem orthogonal_ridge_mono {n : Nat} (D a1 a2 : Int) (r c : Vec n)
    (horth : vdot r c = 0) (ha1 : 0 ≤ a1) (ha12 : a1 ≤ a2) (_ha2D : a2 ≤ D) :
    vnormSq (vsub (vscale D r) (vscale a1 c)) ≤
    vnormSq (vsub (vscale D r) (vscale a2 c)) := by
  rw [orthogonal_ridge_norm D a1 r c horth, orthogonal_ridge_norm D a2 r c horth]
  have ha2 : 0 ≤ a2 := zle_trans ha1 ha12
  have hsq : a1 * a1 ≤ a2 * a2 := zle_sq_of_nonneg ha1 ha2 ha12
  have hn : 0 ≤ vnormSq c := vnormSq_nonneg c
  have hm : a1 * a1 * vnormSq c ≤ a2 * a2 * vnormSq c := zle_mul_nonneg_right hn hsq
  exact zle_add_both (zle_refl (D * D * vnormSq r)) hm

theorem obstruction_diff_identity (nr nc p : Int) :
    nr - (nr + nc - 2 * p) = 2 * p - nc := by
  rw [zsub_eq_add_neg nr (nr + nc - 2 * p)]
  rw [zsub_eq_add_neg (nr + nc) (2 * p), zneg_add]
  rw [zneg_add nr nc, zneg_neg]
  rw [zadd_assoc (-nr) (-nc) (2 * p), ← zadd_assoc nr (-nr) (-nc + 2 * p), zadd_neg_self, zzero_add]
  rw [zadd_comm (-nc) (2 * p)]
  rfl

theorem obstruction_improvement_iff {n : Nat} (r c : Vec n) :
    vnormSq (vsub r c) ≤ vnormSq r ↔ vnormSq c ≤ 2 * vdot r c := by
  constructor
  · intro h
    rw [vnormSq_vsub_expand] at h
    show Int.NonNeg (2 * vdot r c - vnormSq c)
    have h' : Int.NonNeg (vnormSq r - (vnormSq r + vnormSq c - 2 * vdot r c)) := h
    rw [obstruction_diff_identity] at h'
    exact h'
  · intro h
    rw [vnormSq_vsub_expand]
    show Int.NonNeg (vnormSq r - (vnormSq r + vnormSq c - 2 * vdot r c))
    rw [obstruction_diff_identity]
    exact h

theorem obstruction_strict_worsens {n : Nat} (r c : Vec n)
    (h : 2 * vdot r c < vnormSq c) :
    vnormSq r < vnormSq (vsub r c) := by
  rw [vnormSq_vsub_expand]
  show Int.NonNeg (vnormSq r + vnormSq c - 2 * vdot r c - (vnormSq r + 1))
  have h' : Int.NonNeg (vnormSq c - (2 * vdot r c + 1)) := h
  have heq : vnormSq r + vnormSq c - 2 * vdot r c - (vnormSq r + 1) =
      vnormSq c - (2 * vdot r c + 1) := by
    rw [zsub_eq_add_neg (vnormSq r + vnormSq c - 2 * vdot r c) (vnormSq r + 1)]
    rw [zsub_eq_add_neg (vnormSq r + vnormSq c) (2 * vdot r c), zneg_add (vnormSq r) 1]
    rw [zadd_assoc (vnormSq r + vnormSq c) (-(2 * vdot r c)) (-(vnormSq r) + -1)]
    rw [zadd_comm (-(2 * vdot r c)) (-(vnormSq r) + -1)]
    rw [zadd_assoc (-(vnormSq r)) (-1) (-(2 * vdot r c))]
    rw [zadd_comm (-1) (-(2 * vdot r c))]
    rw [zadd_four_swap (vnormSq r) (vnormSq c) (-(vnormSq r)) (-(2 * vdot r c) + -1)]
    rw [zadd_neg_self, zzero_add]
    rw [zsub_eq_add_neg (vnormSq c) (2 * vdot r c + 1), zneg_add]
  rw [heq]
  exact h'

theorem obstruction_nonalignment_worsens {n : Nat} (r c : Vec n)
    (hdot : vdot r c ≤ 0) (hc : 0 < vnormSq c) :
    vnormSq r < vnormSq (vsub r c) := by
  have htwice : 2 * vdot r c ≤ 0 := by
    have hz : (0 : Int) ≤ 2 := znonneg_ofNat 2
    have hm := zle_mul_nonneg_left hz hdot
    rw [zmul_zero] at hm
    exact hm
  have hlt : 2 * vdot r c < vnormSq c := by
    show Int.NonNeg (vnormSq c - (2 * vdot r c + 1))
    have hc' : Int.NonNeg (vnormSq c - (0 + 1)) := hc
    rw [zzero_add (1 : Int)] at hc'
    have hdif : 0 ≤ -(2 * vdot r c) := by
      show Int.NonNeg (-(2 * vdot r c) - 0)
      rw [zsub_zero]
      have hnn : Int.NonNeg (0 - 2 * vdot r c) := htwice
      have heq : 0 - 2 * vdot r c = -(2 * vdot r c) := by
        rw [zsub_eq_add_neg, zzero_add]
      rw [heq] at hnn
      exact hnn
    have hc0 : (0 : Int) ≤ vnormSq c - 1 := by
      show Int.NonNeg ((vnormSq c - 1) - 0)
      rw [zsub_zero]
      exact hc'
    have hsum := znonneg_add hc0 hdif
    have heq2 : (vnormSq c - 1) + -(2 * vdot r c) = vnormSq c - (2 * vdot r c + 1) := by
      rw [zsub_eq_add_neg (vnormSq c) 1, zsub_eq_add_neg (vnormSq c) (2 * vdot r c + 1), zneg_add]
      rw [zadd_assoc (vnormSq c) (-1) (-(2 * vdot r c)), zadd_comm (-1) (-(2 * vdot r c)), ← zadd_assoc]
    rw [← heq2]
    have hsum' : Int.NonNeg ((vnormSq c - 1 + -(2 * vdot r c)) - 0) := hsum
    rw [zsub_zero] at hsum'
    exact hsum'
  exact obstruction_strict_worsens r c hlt

theorem nat_le_sub_of_add_le_af {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b := by
  induction b generalizing c with
  | zero =>
      rw [Nat.add_zero] at h
      exact h
  | succ b ih =>
      cases c with
      | zero =>
          have hs : (a + b) + 1 ≤ 0 := by
            rw [← Nat.add_assoc] at h
            exact h
          exact False.elim (Nat.not_succ_le_zero (a + b) hs)
      | succ c =>
          have hs : (a + b) + 1 ≤ c + 1 := by
            rw [← Nat.add_assoc] at h
            exact h
          have hp : a + b ≤ c := Nat.le_of_succ_le_succ hs
          have hr := ih hp
          rw [Nat.succ_sub_succ_eq_sub]
          exact hr

theorem nat_le_div_go (d : Nat) (hd : 0 < d) :
    ∀ (fuel x : Nat) (hf : x < fuel) (a : Nat), a * d ≤ x →
      a ≤ Nat.div.go d hd fuel x hf := by
  intro fuel
  induction fuel with
  | zero =>
      intro x hf a h
      exact False.elim (Nat.not_lt_zero x hf)
  | succ fuel ih =>
      intro x hf a hmul
      rw [Nat.div.go.eq_1]
      cases nat_lt_or_ge_af x d with
      | inl hlt =>
          have hnot : ¬ d ≤ x := by
            intro hdle
            exact Nat.not_lt_of_ge hdle hlt
          rw [dite_eq_right hnot]
          cases a with
          | zero => exact Nat.zero_le 0
          | succ a =>
              have hm : a * d + d ≤ x := by
                rw [Nat.succ_mul] at hmul
                exact hmul
              have hdle : d ≤ x := Nat.le_trans (Nat.le_add_left d (a * d)) hm
              exact False.elim (hnot hdle)
      | inr hdle =>
          rw [dite_eq_left hdle]
          cases a with
          | zero => exact Nat.zero_le _
          | succ a =>
              have hm : a * d + d ≤ x := by
                rw [Nat.succ_mul] at hmul
                exact hmul
              have hsub : a * d ≤ x - d := nat_le_sub_of_add_le_af hm
              have hrec := ih (x - d) (Nat.div_rec_fuel_lemma hd hdle hf) a hsub
              exact Nat.succ_le_succ hrec

theorem nat_le_div_of_mul_le {a x d : Nat} (hd : 0 < d) (h : a * d ≤ x) :
    a ≤ x / d := by
  change a ≤ Nat.div x d
  rw [Nat.div.eq_def, dite_eq_left hd]
  exact nat_le_div_go d hd x.succ x (Nat.lt_succ_self x) a h

def totalBits (M K t s i side : Nat) : Nat := M * (i + t * (K / 2 - 1) + s + side)

def maskTotal (M maskCount : Nat) : Nat := M * maskCount

def sideTotal (M sideCount : Nat) : Nat := M * sideCount

def emitterBits (M K t s i maskCount sideCount : Nat) : Nat :=
  totalBits M K t s i 0 + maskTotal M maskCount + sideTotal M sideCount

def checkTelescopicBound (measured bound : Nat) : Bool := Nat.ble measured bound

def checkSlackRatio (num1 den1 num2 den2 : Nat) : Bool :=
  Nat.ble (num1 * den2) (num2 * den1)

def checkBitBudget (actual budget : Nat) : Bool := Nat.ble actual budget

theorem totalBits_def (M K t s i side : Nat) :
    totalBits M K t s i side = M * (i + t * (K / 2 - 1) + s + side) := rfl

theorem emitterBits_def (M K t s i maskCount sideCount : Nat) :
    emitterBits M K t s i maskCount sideCount =
      totalBits M K t s i 0 + maskTotal M maskCount + sideTotal M sideCount := rfl

theorem checkTelescopicBound_sound {measured bound : Nat}
    (h : checkTelescopicBound measured bound = true) : measured ≤ bound :=
  nat_ble_true_le h

theorem checkSlackRatio_sound {num1 den1 num2 den2 : Nat}
    (h : checkSlackRatio num1 den1 num2 den2 = true) :
    num1 * den2 ≤ num2 * den1 :=
  nat_ble_true_le h

theorem checkBitBudget_sound {actual budget : Nat}
    (h : checkBitBudget actual budget = true) : actual ≤ budget :=
  nat_ble_true_le h

theorem bit_budget_div_sound {bits num M K den : Nat} (hd : 0 < den)
    (h : bits * den ≤ num * M * K) : bits ≤ num * M * K / den :=
  nat_le_div_of_mul_le hd h

theorem totalBits_div_bound {M K t s i side num den : Nat} (hd : 0 < den)
    (h : totalBits M K t s i side * den ≤ num * M * K) :
    totalBits M K t s i side ≤ num * M * K / den :=
  nat_le_div_of_mul_le hd h

def ratLe (a b c d : Nat) : Prop := a * d ≤ c * b

theorem nat_mul_right_rotate (a b c : Nat) : a * b * c = a * c * b := by
  rw [nat_mul_assoc_af a b c, Nat.mul_comm b c, ← nat_mul_assoc_af a c b]

theorem nat_mul4_shuffle (w x y z : Nat) : (w * x) * (y * z) = (w * y) * (x * z) := by
  rw [nat_mul_assoc_af w x (y * z), ← nat_mul_assoc_af x y z, nat_mul3_rotate x y z, ← nat_mul_assoc_af w y (x * z)]

theorem ratLe_refl (a b : Nat) : ratLe a b a b :=
  Nat.le_refl (a * b)

theorem ratLe_trans {a b c d e f : Nat} (hd : 0 < d)
    (h1 : ratLe a b c d) (h2 : ratLe c d e f) : ratLe a b e f := by
  have h1f : (a * d) * f ≤ (c * b) * f := Nat.mul_le_mul_right f h1
  rw [nat_mul3_rotate a d f, nat_mul_right_rotate c b f] at h1f
  have h2b : (c * f) * b ≤ (e * d) * b := Nat.mul_le_mul_right b h2
  rw [nat_mul3_rotate e d b] at h2b
  have hchain : d * (a * f) ≤ d * (e * b) := Nat.le_trans h1f h2b
  exact Nat.le_of_mul_le_mul_left hchain hd

theorem ratLe_scale_pos_iff {a b c d k : Nat} (hk : 0 < k) :
    ratLe (k * a) (k * b) c d ↔ ratLe a b c d := by
  constructor
  · intro h
    have hcross : (k * a) * d ≤ c * (k * b) := h
    rw [nat_mul_assoc_af k a d] at hcross
    rw [← nat_mul_assoc_af c k b, nat_mul3_rotate c k b] at hcross
    exact Nat.le_of_mul_le_mul_left hcross hk
  · intro h
    have hm : k * (a * d) ≤ k * (c * b) := Nat.mul_le_mul_left k h
    rw [← nat_mul_assoc_af k a d] at hm
    rw [← nat_mul3_rotate c k b, nat_mul_assoc_af c k b] at hm
    exact hm

theorem ratLe_mul_nonneg {a b c d e f g h : Nat}
    (h1 : ratLe a b c d) (h2 : ratLe e f g h) :
    ratLe (a * e) (b * f) (c * g) (d * h) := by
  have hm : (a * d) * (e * h) ≤ (c * b) * (g * f) := nat_mul_le_mul_both h1 h2
  rw [nat_mul4_shuffle a d e h] at hm
  rw [nat_mul4_shuffle c b g f] at hm
  exact hm

theorem ratLe_of_cross_le {a b c d : Nat} (h : a * d ≤ c * b) : ratLe a b c d := h

theorem ratLe_cross_le {a b c d : Nat} (h : ratLe a b c d) : a * d ≤ c * b := h

theorem ratLe_zero_num (b c d : Nat) : ratLe 0 b c d := by
  rw [ratLe, Nat.zero_mul]
  exact Nat.zero_le _

theorem ratLe_self_scale (a b k : Nat) : ratLe (k * a) (k * b) a b := by
  rw [ratLe]
  have hm : (k * a) * b = k * (a * b) := nat_mul_assoc_af k a b
  have hn : a * (k * b) = k * (a * b) := by
    rw [← nat_mul_assoc_af a k b]
    exact nat_mul3_rotate a k b
  rw [hm, hn]
  exact Nat.le_refl (k * (a * b))

theorem ratLe_add_same_denom {a c d e : Nat} (h : ratLe a d c d) :
    ratLe (a + e) d (c + e) d := by
  rw [ratLe, nat_add_mul_af, nat_add_mul_af]
  exact Nat.add_le_add_right h (e * d)

theorem ratLe_add_nonneg_same_denom {a c d e : Nat} (h : ratLe a d c d) :
    ratLe a d (c + e) d := by
  rw [ratLe, nat_add_mul_af]
  have hz : c * d ≤ c * d + e * d := Nat.le_add_right (c * d) (e * d)
  exact Nat.le_trans h hz

theorem gram_residual_expand {n : Nat} (a b : Int) (u v : Vec n) :
    vnormSq (vsub (vscale a v) (vscale b u)) =
      a * a * vnormSq v + b * b * vnormSq u - 2 * (a * b * vdot u v) := by
  rw [vnormSq_vsub_expand, vnormSq_scale a v, vnormSq_scale b u, vdot_scale_both]
  rw [vdot_comm v u]

theorem zsub_add_restore (x y : Int) : x - y + y = x := zsub_add_cancel x y

theorem zmul3_rotate (x y z : Int) : x * y * z = y * (x * z) := by
  rw [zmul_assoc x y z, zmul_comm y z, ← zmul_assoc x z y, zmul_comm (x * z) y]

theorem zmul4_shuffle (w x y z : Int) : (w * x) * (y * z) = (w * y) * (x * z) := by
  rw [zmul_assoc w x (y * z), ← zmul_assoc x y z, zmul3_rotate x y z, ← zmul_assoc w y (x * z)]

theorem zsq_middle_shuffle (a b : Int) : (a * a) * (b * b) = (a * b) * (a * b) :=
  zmul4_shuffle a a b b

theorem zlagrange_positive (a b s t p : Int) :
    (a * a + s) * (b * b + t) + (p * p + 2 * ((a * b) * p)) =
    (a * b + p) * (a * b + p) + (s * t + ((a * a) * t + (b * b) * s)) := by
  rw [zadd_mul (a * a) s (b * b + t)]
  rw [zmul_add (a * a) (b * b) t, zmul_add s (b * b) t]
  rw [zsq_add (a * b) p]
  rw [zsq_middle_shuffle a b]
  rw [zmul_comm s (b * b)]
  -- LHS: ((a*b)*(a*b) + a*a*t + (b*b*s + s*t)) + (p*p + 2*((a*b)*p))
  -- RHS: ((a*b)*(a*b) + 2*((a*b)*p) + p*p) + (s*t + (a*a*t + b*b*s))
  have h1 : p * p + 2 * ((a * b) * p) = 2 * ((a * b) * p) + p * p := zadd_comm (p * p) (2 * ((a * b) * p))
  rw [h1]
  have h2 : b * b * s + s * t = s * t + b * b * s := zadd_comm (b * b * s) (s * t)
  rw [h2]
  have h3 : a * a * t + (s * t + b * b * s) = s * t + (a * a * t + b * b * s) := by
    rw [← zadd_assoc (a * a * t) (s * t) (b * b * s)]
    rw [zadd_comm (a * a * t) (s * t)]
    rw [zadd_assoc (s * t) (a * a * t) (b * b * s)]
  rw [zadd_assoc ((a * b) * (a * b)) (a * a * t) (s * t + b * b * s)]
  rw [h3]
  rw [zadd_assoc ((a * b) * (a * b)) (s * t + (a * a * t + b * b * s)) (2 * ((a * b) * p) + p * p)]
  rw [zadd_comm (s * t + (a * a * t + b * b * s)) (2 * ((a * b) * p) + p * p)]
  rw [← zadd_assoc ((a * b) * (a * b)) (2 * ((a * b) * p) + p * p) (s * t + (a * a * t + b * b * s))]

end PCWSCSeqDepthCert
