-- SPDX-License-Identifier: Apache-2.0
import QuantizationRotationCodebookCore

/-!
# Prime valuations, norm equations and finite chains

Natural numbers index the Pascal triangle, digit positions and simplex
counts. Signed coordinates use integers throughout. Divisibility over
the naturals is written with an explicit cofactor at each construction.
-/

namespace ExactCert10.Arithmetic

open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Prime powers and exact valuation witnesses

Primality is given in Euclid's form. A witness for order k exhibits a
cofactor free of p. No convention for the order of zero is needed.
-/

def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ a b : Nat, p ∣ a*b → p ∣ a ∨ p ∣ b

def OrderAt (p n k : Nat) : Prop := ∃ u : Nat, n = p^k*u ∧ ¬p ∣ u

variable {p a b c m n k j : Nat}

private theorem offset (h : a ≤ b) : ∃ r, b = a+r := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    rcases ih with ⟨r,e⟩
    exact ⟨r+1,congrArg Nat.succ e⟩

private theorem eraseFactor (ha : 0 < a) (e : a*b = a*c) : b = c :=
  Nat.le_antisymm (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e) ha)
    (Nat.le_of_mul_le_mul_left (Nat.le_of_eq e.symm) ha)

private theorem eraseAdd (e : a+b = a+c) : b = c := by
  cases Nat.lt_trichotomy b c with
  | inl h => exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_left h a) e)
  | inr h =>
    cases h with
    | inl h => exact h
    | inr h => exact False.elim (Nat.ne_of_gt (Nat.add_lt_add_left h a) e)

private theorem assocN (a b c : Nat) : a*b*c = a*(b*c) :=
  Int.ofNat.inj (imul_assoc (.ofNat a) (.ofNat b) (.ofNat c))

private theorem swapN (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) :=
  Int.ofNat.inj (imul_four_swap (.ofNat a) (.ofNat b) (.ofNat c) (.ofNat d))

private theorem distN (a b c : Nat) : (a+b)*c = a*c+b*c :=
  Int.ofNat.inj (iadd_mul (.ofNat a) (.ofNat b) (.ofNat c))

theorem positive_divisor_bound (h : a ∣ b) (hb : 0 < b) : a ≤ b := by
  rcases h with ⟨r,rfl⟩
  cases r with
  | zero => exact False.elim (Nat.lt_irrefl _ hb)
  | succ r => exact Nat.le_add_left a (a*r)

theorem no_small_multiple (h : 0 < a) (e : a < p) : ¬p ∣ a :=
  fun g => Nat.not_le_of_gt e (positive_divisor_bound g h)

theorem multiple_sum (ha : p ∣ a) (hb : p ∣ b) : p ∣ a+b := by
  rcases ha with ⟨r,rfl⟩
  rcases hb with ⟨s,rfl⟩
  exact ⟨r+s,(Nat.mul_add _ _ _).symm⟩

theorem multiple_scale (h : p ∣ a) (b : Nat) : p ∣ a*b := by
  rcases h with ⟨r,rfl⟩
  exact ⟨r*b,assocN _ _ _⟩

theorem multiple_drop (hp : 0 < p) (h : p ∣ a+b) (ha : p ∣ a) : p ∣ b := by
  rcases ha with ⟨r,rfl⟩
  rcases h with ⟨s,e⟩
  have hrs := Nat.le_of_mul_le_mul_left
    (show p*r ≤ p*s from e ▸ Nat.le_add_right (p*r) b) hp
  rcases offset hrs with ⟨t,rfl⟩
  rw [Nat.mul_add] at e
  exact ⟨t,eraseAdd e⟩

theorem multiple_factor_cancel (ha : 0 < a) : a*b ∣ a*c ↔ b ∣ c := by
  constructor
  · rintro ⟨k,e⟩
    rw [assocN] at e
    exact ⟨k,eraseFactor ha e⟩
  · rintro ⟨k,rfl⟩
    exact ⟨k,(assocN _ _ _).symm⟩

theorem power_split (p m n : Nat) : p^(m+n) = p^m*p^n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih => rw [← Nat.add_assoc,Nat.pow_succ,ih,Nat.pow_succ,assocN]

theorem prime_pos (hp : Prime p) : 0 < p := Nat.lt_trans (by decide) hp.1

theorem units_multiply (hp : Prime p) (ha : ¬p ∣ a) (hb : ¬p ∣ b) : ¬p ∣ a*b := by
  intro h
  cases hp.2 a b h with
  | inl e => exact ha e
  | inr e => exact hb e

theorem power_divisor (h : m ≤ n) (p : Nat) : p^m ∣ p^n := by
  rcases offset h with ⟨r,rfl⟩
  exact ⟨p^r,power_split _ _ _⟩

theorem power_divisor_scale (hp : 0 < p) (pwr : Nat) :
    p^(pwr+k) ∣ p^pwr*a ↔ p^k ∣ a := by
  rw [power_split]
  exact multiple_factor_cancel (Nat.pow_pos hp)

theorem prime_power_in_unit_product (hp : Prime p) (ha : ¬p ∣ a)
    (h : p^k ∣ a*b) : p^k ∣ b := by
  induction k generalizing b with
  | zero => exact ⟨b,(Nat.one_mul _).symm⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm (p^k)] at h
    have h₁ : p ∣ a*b := by
      rcases h with ⟨r,e⟩
      rw [assocN] at e
      exact ⟨_,e⟩
    cases hp.2 _ _ h₁ with
    | inl e => exact False.elim (ha e)
    | inr e =>
      rcases e with ⟨r,rfl⟩
      rw [← assocN a p,Nat.mul_comm a p,assocN] at h
      rw [Nat.pow_succ,Nat.mul_comm (p^k)]
      exact (multiple_factor_cancel (prime_pos hp)).2
        (ih ((multiple_factor_cancel (prime_pos hp)).1 h))

theorem order_multiple (h : OrderAt p n k) : p^k ∣ n := by
  rcases h with ⟨u,e,_⟩
  exact ⟨u,e⟩

theorem order_maximal (hp : 0 < p) (h : OrderAt p n k) : ¬p^(k+1) ∣ n := by
  rcases h with ⟨u,rfl,hu⟩
  rw [Nat.pow_succ]
  exact fun e => hu ((multiple_factor_cancel (Nat.pow_pos hp)).1 e)

theorem order_characterization (hp : 0 < p) :
    OrderAt p n k ↔ p^k ∣ n ∧ ¬p^(k+1) ∣ n := by
  constructor
  · exact fun h => ⟨order_multiple h,order_maximal hp h⟩
  · rintro ⟨⟨u,rfl⟩,e⟩
    rw [Nat.pow_succ] at e
    exact ⟨u,rfl,fun h => e ((multiple_factor_cancel (Nat.pow_pos hp)).2 h)⟩

theorem order_bound (hp : 0 < p) (h : OrderAt p n k) : p^j ∣ n ↔ j ≤ k := by
  constructor
  · intro e
    cases Nat.lt_or_ge k j with
    | inl g =>
      rcases power_divisor g p with ⟨t,ht⟩
      rcases e with ⟨s,hs⟩
      rw [ht,assocN] at hs
      exact False.elim (order_maximal hp h ⟨t*s,hs⟩)
    | inr g => exact g
  · intro g
    rcases power_divisor g p with ⟨t,ht⟩
    rcases order_multiple h with ⟨s,hs⟩
    rw [ht,assocN] at hs
    exact ⟨t*s,hs⟩

theorem order_unique (hp : 0 < p) (h : OrderAt p n k) (g : OrderAt p n j) : k = j :=
  Nat.le_antisymm ((order_bound hp g).1 (order_multiple h))
    ((order_bound hp h).1 (order_multiple g))

theorem order_zero (h : ¬p ∣ a) : OrderAt p a 0 :=
  ⟨a,(Nat.one_mul _).symm,h⟩

theorem order_one (hp : 1 < p) : OrderAt p 1 0 :=
  order_zero (no_small_multiple (by decide) hp)

theorem order_power (hp : 1 < p) (k : Nat) : OrderAt p (p^k) k :=
  ⟨1,(Nat.mul_one _).symm,no_small_multiple (by decide) hp⟩

theorem order_mul (hp : Prime p) (ha : OrderAt p a m) (hb : OrderAt p b n) :
    OrderAt p (a*b) (m+n) := by
  rcases ha with ⟨u,rfl,hu⟩
  rcases hb with ⟨v,rfl,hv⟩
  exact ⟨u*v,by rw [power_split,swapN], units_multiply hp hu hv⟩

theorem order_cancel (hp : Prime p) (ha : OrderAt p a m) (h : OrderAt p (a*b) (m+n)) :
    OrderAt p b n := by
  apply (order_characterization (prime_pos hp)).2
  rcases ha with ⟨u,rfl,hu⟩
  rw [assocN] at h
  constructor
  · exact prime_power_in_unit_product hp hu
      ((power_divisor_scale (prime_pos hp) m).1 (order_multiple h))
  · intro e
    apply order_maximal (prime_pos hp) h
    rw [Nat.add_assoc]
    apply (power_divisor_scale (prime_pos hp) m).2
    rw [Nat.mul_comm u]
    exact multiple_scale e u

theorem order_pow (hp : Prime p) (h : OrderAt p a m) (k : Nat) :
    OrderAt p (a^k) (m*k) := by
  induction k with
  | zero => exact order_one hp.1
  | succ k ih => exact order_mul hp ih h

theorem order_distinct_prime (hp : Prime p) (hq : Prime a) (h : p ≠ a) : OrderAt p a 0 := by
  apply order_zero
  rintro ⟨u,hu⟩
  have eq : a ∣ p*u := ⟨1,by rw [← hu,Nat.mul_one]⟩
  cases hq.2 _ _ eq with
  | inl e =>
    exact h (Nat.le_antisymm (positive_divisor_bound ⟨u,hu⟩ (prime_pos hq))
      (positive_divisor_bound e (prime_pos hp)))
  | inr e =>
    rcases e with ⟨r,er⟩
    rw [er,← assocN,Nat.mul_comm p a,assocN] at hu
    have ht := eraseFactor (prime_pos hq) ((Nat.mul_one a).trans hu)
    exact no_small_multiple (by decide) hp.1 ⟨r,ht⟩

/-! ## Pascal rows and the elementary prime congruence -/

def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)

theorem fact_positive (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.succ_pos _
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem factorial_multiple (h : m ≤ n) : fact m ∣ fact n := by
  induction h with
  | refl => exact ⟨1,(Nat.mul_one _).symm⟩
  | step _ ih => exact multiple_scale ih _

theorem factor_in_factorial (ha : 0 < a) (h : a ≤ n) : a ∣ fact n := by
  induction h with
  | refl =>
    cases a with
    | zero => exact False.elim (Nat.lt_irrefl _ ha)
    | succ k => exact Nat.dvd_mul_left _ _
  | step _ ih => exact multiple_scale ih _

theorem bin_above (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ k =>
      have e := Nat.lt_of_succ_lt_succ h
      change bin n k + bin n (k+1) = 0
      rw [ih e, ih (Nat.lt_succ_of_lt e)]

theorem bin_diag (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bin n n + bin n (n+1) = 1
    rw [ih,bin_above (Nat.lt_succ_self n)]

private theorem bin_zero (n : Nat) : bin n 0 = 1 := by cases n <;> rfl

theorem bin_singleton (n : Nat) : bin n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bin n 0 + bin n 1 = n+1
    rw [bin_zero]
    rw [ih,Nat.add_comm]

theorem bin_weight (n k : Nat) : bin (n+1) (k+1)*(k+1) = bin n k*(n+1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rw [bin_above (Nat.succ_lt_succ (Nat.succ_pos k)),Nat.zero_mul]; rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [bin_singleton,Nat.mul_one]
      exact (Nat.one_mul _).symm
    | succ k =>
      change (bin (n+1) (k+1) + bin (n+1) (k+2))*(k+2) = bin (n+1) (k+1)*(n+2)
      rw [distN,ih (k+1),Nat.mul_succ,ih k,Nat.add_right_comm,← distN]
      rfl

theorem bin_factorial (m n : Nat) : fact m * fact n * bin (m+n) n = fact (m+n) := by
  induction n with
  | zero => rw [bin_zero, Nat.mul_one]; exact Nat.mul_one _
  | succ n ih =>
    change fact m * (fact n * (n+1)) * bin (m+n+1) (n+1) = fact (m+n)*(m+n+1)
    rw [← assocN,assocN (fact m * fact n),Nat.mul_comm (n+1),bin_weight,← assocN,ih]

theorem bin_symm (m n : Nat) : bin (m+n) n = bin (m+n) m := by
  apply eraseFactor (Nat.mul_pos (fact_positive m) (fact_positive n))
  rw [bin_factorial,Nat.add_comm,Nat.mul_comm (fact m),bin_factorial]

theorem bin_positive (m n : Nat) : 0 < bin (m+n) n := by
  have e := fact_positive (m+n)
  rw [← bin_factorial m n] at e
  cases eq : bin (m+n) n with
  | zero => rw [eq] at e; exact False.elim (Nat.lt_irrefl _ e)
  | succ k => exact Nat.succ_pos _

theorem prime_bin (hp : Prime p) (hk : 0 < k) (h : k < p) : p ∣ bin p k := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ p =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ hk)
    | succ k =>
      have e : p+1 ∣ bin (p+1) (k+1)*(k+1) := by
        rw [bin_weight]
        exact Nat.dvd_mul_left _ _
      exact (hp.2 _ _ e).resolve_right (no_small_multiple hk h)

/-- Sum of degrees zero through k in the nth binomial expansion. -/
def row (n x : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => row n x k + bin n (k+1)*x^(k+1)

theorem row_saturates (h : n ≤ k) (x : Nat) : row n x k = row n x n := by
  induction h with
  | refl => rfl
  | step h ih => rw [row,bin_above (Nat.lt_succ_of_le h),Nat.zero_mul,ih,Nat.add_zero]

private theorem firstPower (x : Nat) : x^1 = x := Nat.one_mul x

theorem row_recur (n x k : Nat) :
    row (n+1) x (k+1) = row n x (k+1) + row n x k*x := by
  induction k with
  | zero =>
    change 1 + (bin n 0+bin n 1)*x^1 = 1 + bin n 1*x^1 + 1*x
    rw [bin_zero,firstPower,distN,Nat.add_comm (1*x),Nat.add_assoc]
  | succ k ih =>
    change row (n+1) x (k+1) + (bin n (k+1) + bin n (k+2))*x^(k+2) =
      row n x (k+1) + bin n (k+2)*x^(k+2) + (row n x k + bin n (k+1)*x^(k+1))*x
    rw [ih,distN,distN (row n x k),assocN,Nat.pow_succ x (k+1),
      Nat.add_comm (bin n (k+1)*_),nat_four_swap]

theorem binomial_expansion (n x : Nat) : row n x n = (x+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row_recur,row_saturates (Nat.le_succ n),ih,Nat.pow_succ,Nat.mul_succ,Nat.add_comm]

theorem prime_row_tail (hp : Prime p) (h : k < p) (x : Nat) :
    ∃ t, row p x k = 1+p*t := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    rcases ih (Nat.lt_of_succ_lt h) with ⟨r,e⟩
    rcases multiple_scale (prime_bin hp (Nat.succ_pos _) h) (x^(k+1)) with ⟨s,f⟩
    exact ⟨r+s,by rw [row,e,f,Nat.mul_add,Nat.add_assoc]⟩

theorem freshman_dream (hp : Prime p) (x : Nat) :
    ∃ t, (x+1)^p = x^p+1+p*t := by
  cases p with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
  | succ k =>
    rcases prime_row_tail hp (Nat.lt_succ_self k) x with ⟨t,h⟩
    refine ⟨t,?_⟩
    rw [← binomial_expansion,row,h,bin_diag,Nat.one_mul,Nat.add_comm _ (x^_),Nat.add_assoc]

theorem fermat_prime (hp : Prime p) (x : Nat) : ∃ t, x^p = x+p*t := by
  induction x with
  | zero =>
    cases p with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hp.1)
    | succ p => exact ⟨0,rfl⟩
  | succ x ih =>
    rcases ih with ⟨r,h⟩
    rcases freshman_dream hp x with ⟨s,g⟩
    exact ⟨r+s,by rw [g,h,Nat.add_right_comm x,Nat.mul_add,Nat.add_assoc]⟩

theorem odd_power_plus_one (x k : Nat) : x+1 ∣ x^(k+k+1)+1 := by
  induction k with
  | zero => exact ⟨1,by rw [firstPower,Nat.mul_one]⟩
  | succ k ih =>
    have g := multiple_scale ih (x*x)
    have e : x+1 ∣ x+1 := ⟨1,(Nat.mul_one _).symm⟩
    apply multiple_drop (Nat.succ_pos _) _ (multiple_scale e x)
    have step : k+1+(k+1) = k+k+1+1 := by rw [← Nat.add_assoc,Nat.add_right_comm k 1 k]
    rw [step,Nat.pow_succ x (k+k+1+1),Nat.pow_succ x (k+k+1)]
    have aux (a : Nat) : (x+1)*x+(a*x*x+1) = (a+1)*(x*x)+(x+1) :=
      Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat x, Int.ofNat a])
        ((var 0 + 1)*var 0 + (var 1*var 0*var 0 + 1))
        ((var 1 + 1)*(var 0*var 0) + (var 0 + 1)) rfl
    rw [aux]
    exact multiple_sum g e

/-! ## The negative Pell obstruction

For p = 4k+3 the congruence x² ≡ −1 would imply x^p ≡ −x.
The prime congruence above leads to p ∣ 2x.
-/

theorem odd_square_factor (x k : Nat) : x*x+1 ∣ x^(4*k+3)+x := by
  have hw : 4*k+3 = (k+k+1)+(k+k+1)+1 :=
    Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat k])
      (4*var 0 + 3)
      (var 0 + var 0 + 1 + (var 0 + var 0 + 1) + 1) rfl
  have e (n : Nat) : x^(n+n) = (x*x)^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq : n+1+(n+1) = n+n+1+1 := by rw [← Nat.add_assoc,Nat.add_right_comm n 1 n]
      rw [eq,Nat.pow_succ x (n+n+1),Nat.pow_succ x (n+n),ih,Nat.pow_succ,assocN]
  rw [hw,Nat.pow_succ,e]
  have h := multiple_scale (odd_power_plus_one (x*x) k) x
  rw [distN,Nat.one_mul] at h
  exact h

theorem prime_not_minus_square (hp : Prime p) (e : p = 4*k+3) (x : Nat) :
    ¬p ∣ x*x+1 := by
  intro h
  have h2 : 2 < p := by rw [e]; exact Nat.le_add_left _ _
  have hx : ¬p ∣ x := fun g =>
    no_small_multiple (by decide) hp.1
      (multiple_drop (prime_pos hp) h (multiple_scale g x))
  have h₁ : p ∣ x^p+x := by
    rcases h with ⟨r,hr⟩
    rcases odd_square_factor x k with ⟨s,hs⟩
    rw [hr,assocN,← e] at hs
    exact ⟨_,hs⟩
  rcases fermat_prime hp x with ⟨u,hu⟩
  have h₃ : x+p*u+x = p*u + x*2 := Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat x, Int.ofNat p, Int.ofNat u])
      (var 0 + (var 1*var 2) + var 0)
      (var 1*var 2 + (var 0*2)) rfl
  rw [hu,h₃] at h₁
  exact units_multiply hp hx (no_small_multiple (by decide) h2)
    (multiple_drop (prime_pos hp) h₁ (Nat.dvd_mul_right _ _))

theorem negative_pell_mod_prime (hp : Prime p) (e : p = 4*k+3) (hd : p ∣ n)
    (x y : Nat) : x*x+1 ≠ n*(y*y) := by
  intro h
  apply prime_not_minus_square hp e x
  rw [h]
  exact multiple_scale hd _

theorem square_magnitude (x : Int) : Int.ofNat (x.natAbs*x.natAbs) = x*x := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    change Int.ofNat (n+1)*Int.ofNat (n+1) = -Int.ofNat (n+1)*(-Int.ofNat (n+1))
    rw [ineg_mul,imul_neg,ineg_neg]

def norm (d x y : Int) := x*x-d*(y*y)

theorem negative_pell_magnitudes {x y : Int} (h : norm (.ofNat n) x y = -1) :
    x.natAbs*x.natAbs+1 = n*(y.natAbs*y.natAbs) := by
  apply Int.ofNat.inj
  change Int.ofNat (x.natAbs*x.natAbs)+1 = Int.ofNat n*Int.ofNat (y.natAbs*y.natAbs)
  rw [square_magnitude,square_magnitude]
  apply (isub_eq_zero_iff).1
  have g (d : Int) : x*x+1-d*(y*y) = norm d x y + 1 := by
    unfold norm
    exact poly_eq_of_norm (values [x, d, y])
        (var 0*var 0 + 1 - (var 1*(var 2*var 2)))
        (var 0*var 0 - (var 1*(var 2*var 2)) + 1) rfl
  rw [g,h]
  rfl

theorem negative_pell_obstruction (hp : Prime p) (e : p = 4*k+3)
    (hd : p ∣ n) (x y : Int) : norm (.ofNat n) x y ≠ -1 :=
  fun h => negative_pell_mod_prime hp e hd _ _ (negative_pell_magnitudes h)

/-! ### A converse fails at 34

Every possible cofactor of a divisor 4k+3 is checked by a short bounded
enumeration. Multiplying a putative negative unit by 35−6√34 then
strictly reduces the positive second coordinate.
-/

private def through (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | r+1 => through f r && f (r+1)

private theorem through_spec {f : Nat → Bool} (h : through f n = true) (e : m ≤ n) :
    f m = true := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero e]; exact h
  | succ n ih =>
    have t : through f n = true ∧ f (n+1) = true := by
      change (through f n && f (n+1)) = true at h
      cases u : through f n <;> rw [u] at h
      · cases h
      · exact ⟨rfl,h⟩
    cases Nat.lt_or_ge m (n+1) with
    | inl g => exact ih t.1 (Nat.le_of_lt_succ g)
    | inr g => rw [Nat.le_antisymm e g]; exact t.2

theorem no_bad_divisor_34 (k : Nat) : ¬ (4*k+3) ∣ 34 := by
  rintro ⟨r,h⟩
  have h₁ : k ≤ 8 := by
    have e := positive_divisor_bound (show (4*k+3) ∣ 34 from ⟨r,h⟩) (by decide)
    apply Nat.le_of_not_lt
    intro g
    exact Nat.not_le_of_gt (show 34 < 4*9+3 by decide)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 g) 3) e)
  have h₂ : r ≤ 11 := by
    apply Nat.le_of_not_lt
    intro g
    have e := Nat.mul_le_mul (Nat.le_add_left 3 (4*k)) g
    rw [← h] at e
    exact Nat.not_le_of_gt (by decide) e
  have table : through (fun i => through (fun j => decide (34 ≠ (4*i+3)*j)) 11) 8 = true := rfl
  have t : decide (34 ≠ (4*k+3)*r) = true :=
    through_spec (f := fun j => decide (34 ≠ (4*k+3)*j))
      (through_spec (f := fun i => through (fun j => decide (34 ≠ (4*i+3)*j)) 11) table h₁) h₂
  exact (show 34 ≠ (4*k+3)*r from of_decide_eq_true t) h

private theorem compare_square {x y : Nat} (h : x*x < y*y) : x < y :=
  Nat.lt_of_not_le (fun e => Nat.not_le_of_gt h (Nat.mul_le_mul e e))

theorem descent_lower {x y : Nat} (h : x*x+1 = 34*(y*y)) : 34*y < 6*x := by
  have hy : 0 < y := by
    cases y with
    | zero => cases h
    | succ y => exact Nat.succ_pos _
  have ha : 36 < 68*(y*y) :=
    Nat.lt_of_lt_of_le (show 36 < 68*1 by decide) (Nat.mul_le_mul_left 68 (Nat.mul_pos hy hy))
  apply compare_square
  apply Nat.lt_of_add_lt_add_left (n := 36)
  have e : 36+6*x*(6*x) = 36*(x*x+1) := Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat x])
      (36 + (6*var 0*(6*var 0)))
      (36*(var 0*var 0 + 1)) rfl
  have g : 36*(34*(y*y)) = 68*(y*y)+34*y*(34*y) :=
    Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat y])
      (36*(34*(var 0*var 0)))
      (68*(var 0*var 0) + (34*var 0*(34*var 0))) rfl
  rw [e,h,g]
  exact Nat.add_lt_add_right ha _

theorem descent_upper {x y : Nat} (h : x*x+1 = 34*(y*y)) : 6*x < 35*y := by
  apply compare_square
  have ha : x*x < 34*(y*y) := Nat.le_of_eq h
  have e : 6*x*(6*x) = 36*(x*x) := Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat x])
      (6*var 0*(6*var 0))
      (36*(var 0*var 0)) rfl
  have g : 36*(34*(y*y))+(y*y) = 35*y*(35*y) :=
    Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat y])
      (36*(34*(var 0*var 0)) + (var 0*var 0))
      (35*var 0*(35*var 0)) rfl
  rw [e,← g]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (by decide)) (Nat.le_add_right _ _)

theorem pell_34_unit_action (x y : Int) :
    norm 34 (35*x-204*y) (35*y-6*x) = norm 34 x y := by
  unfold norm
  exact poly_eq_of_norm (values [x, y])
      ((35*var 0 - (204*var 1))*(35*var 0 - (204*var 1)) - (34*((35*var 1 - (6*var 0))*(35*var 1 - (6*var
        0)))))
      (var 0*var 0 - (34*(var 1*var 1))) rfl

theorem descent_34 {x y : Nat} (h : x*x+1 = 34*(y*y)) :
    ∃ u v : Nat, v < y ∧ u*u+1 = 34*(v*v) := by
  rcases offset (Nat.le_of_lt (descent_upper h)) with ⟨v,hv⟩
  have hlt : v < y := by
    have g := Nat.add_lt_add_right (descent_lower h) v
    rw [← hv] at g
    have e : 35*y = 34*y+y := Nat.succ_mul 34 y
    rw [e] at g
    exact Nat.lt_of_add_lt_add_left g
  let X := Int.ofNat x
  let Y := Int.ofNat y
  have e : norm 34 X Y = -1 := by
    have f : X*X+1 = 34*(Y*Y) := congrArg Int.ofNat h
    unfold norm
    rw [← f]
    exact poly_eq_of_norm (values [X])
        (var 0*var 0 - (var 0*var 0 + 1))
        (-1) rfl
  have g : 35*Y-6*X = Int.ofNat v := by
    have f : 35*Y = 6*X+Int.ofNat v := congrArg Int.ofNat hv
    rw [f,iadd_comm]
    change Int.ofNat v + 6*X + -(6*X) = Int.ofNat v
    rw [iadd_assoc,iadd_neg_right,iadd_zero]
  have f := (pell_34_unit_action X Y).trans e
  rw [g] at f
  exact ⟨_,v,hlt,negative_pell_magnitudes (n := 34) f⟩

theorem negative_34_impossible (x y : Int) : norm 34 x y ≠ -1 := by
  intro h
  have all (v u : Nat) : u*u+1 ≠ 34*(v*v) := by
    induction v using Nat.strongRecOn generalizing u with
    | ind v ih =>
      intro e
      rcases descent_34 e with ⟨a,b,hb,g⟩
      exact ih b hb a g
  exact all _ _ (negative_pell_magnitudes (n := 34) h)

theorem converse_counterexample :
    ∃ d : Nat, (∀ k, ¬ (4*k+3) ∣ d) ∧ ∀ x y : Int, norm (.ofNat d) x y ≠ -1 :=
  ⟨34,no_bad_divisor_34,negative_34_impossible⟩

/-! ## Exact Legendre recurrence

The quotient is computed by counting multiples crossed when increasing
the numerator. Both defining inequalities are proved explicitly.
-/

def quotient (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if p*(quotient p n+1) ≤ n+1 then quotient p n+1 else quotient p n

theorem quotient_bounds (hp : 0 < p) (n : Nat) :
    p*quotient p n ≤ n ∧ n < p*(quotient p n+1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _,by change 0 < p*1; rw [Nat.mul_one]; exact hp⟩
  | succ n ih =>
    rw [quotient]
    cases Nat.lt_or_ge (n+1) (p*(quotient p n+1)) with
    | inl g =>
      rw [ite_eq_right (Nat.not_le_of_gt g)]
      exact ⟨Nat.le_succ_of_le ih.1,g⟩
    | inr g =>
      rw [ite_eq_left g]
      refine ⟨g,Nat.lt_of_le_of_lt ih.2 ?_⟩
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hp

theorem quotient_unique (hp : 0 < p) (hl : p*k ≤ n) (hu : n < p*(k+1)) :
    quotient p n = k := by
  have h := quotient_bounds hp n
  apply Nat.le_antisymm
  · apply Nat.le_of_not_lt
    intro e
    exact Nat.not_le_of_gt hu (Nat.le_trans (Nat.mul_le_mul_left p e) h.1)
  · apply Nat.le_of_not_lt
    intro e
    exact Nat.not_le_of_gt h.2 (Nat.le_trans (Nat.mul_le_mul_left p e) hl)

theorem quotient_le_iff (hp : 0 < p) : k ≤ quotient p n ↔ p*k ≤ n := by
  constructor
  · intro e
    exact Nat.le_trans (Nat.mul_le_mul_left p e) (quotient_bounds hp n).1
  · intro e
    apply Nat.le_of_not_lt
    intro g
    exact Nat.not_le_of_gt (quotient_bounds hp n).2 (Nat.le_trans (Nat.mul_le_mul_left p g) e)

theorem quotient_mono (hp : 0 < p) (h : m ≤ n) : quotient p m ≤ quotient p n :=
  (quotient_le_iff hp).2 (Nat.le_trans (quotient_bounds hp m).1 h)

theorem quotient_small (hp : 0 < p) : quotient p n = 0 ↔ n < p := by
  constructor
  · intro e
    have h := (quotient_bounds hp n).2
    rw [e,Nat.mul_one] at h
    exact h
  · intro h
    exact quotient_unique hp (Nat.zero_le _) (by rw [Nat.mul_one]; exact h)

theorem quotient_block (h : a < p) (k : Nat) : quotient p (p*k+a) = k := by
  apply quotient_unique (Nat.lt_of_le_of_lt (Nat.zero_le a) h) (Nat.le_add_right _ _)
  exact Nat.add_lt_add_left h _

theorem quotient_multiple (hp : 0 < p) (k : Nat) : quotient p (p*k) = k :=
  quotient_block hp k

theorem quotient_shift (hp : 0 < p) (n k : Nat) :
    quotient p (p*k+n) = k+quotient p n := by
  have h := quotient_bounds hp n
  apply quotient_unique hp
  · rw [Nat.mul_add]
    exact Nat.add_le_add_left h.1 _
  · rw [Nat.add_assoc,Nat.mul_add]
    exact Nat.add_lt_add_left h.2 _

theorem quotient_product (ha : 0 < a) (hb : 0 < b) (n : Nat) :
    quotient (a*b) n = quotient b (quotient a n) := by
  apply quotient_unique (Nat.mul_pos ha hb)
  · rw [assocN]
    exact (quotient_le_iff ha).1 (quotient_bounds hb _).1
  · rw [assocN]
    apply Nat.lt_of_not_le
    intro g
    exact Nat.not_le_of_gt (quotient_bounds hb _).2 ((quotient_le_iff ha).2 g)

theorem quotient_decompose (hp : 0 < p) (n : Nat) :
    ∃ r, n = p*quotient p n+r ∧ r < p := by
  have h := quotient_bounds hp n
  rcases offset h.1 with ⟨r,e⟩
  refine ⟨r,e,Nat.lt_of_add_lt_add_left (n := p*quotient p n) ?_⟩
  rw [← e]
  exact h.2

theorem quotient_reduces (hp : 1 < p) (hn : 0 < n) : quotient p n < n := by
  apply Nat.lt_of_not_le
  intro g
  have e := Nat.mul_lt_mul_of_pos_right hp hn
  rw [Nat.one_mul] at e
  exact Nat.not_le_of_gt e ((quotient_le_iff (Nat.lt_trans (by decide) hp)).1 g)

theorem factorial_tail (hp : Prime p) (hr : a < p) (h : OrderAt p (fact (p*k)) j) :
    OrderAt p (fact (p*k+a)) j := by
  induction a with
  | zero => exact h
  | succ a ih =>
    have g : ¬p ∣ p*k+(a+1) := fun e => no_small_multiple (Nat.succ_pos _) hr
      (multiple_drop (prime_pos hp) e (Nat.dvd_mul_right _ _))
    exact order_mul hp (ih (Nat.lt_of_succ_lt hr)) (order_zero g)

theorem factorial_block (hp : Prime p) (k : Nat) :
    ∃ u, fact (p*k) = p^k*fact k*u ∧ ¬p ∣ u := by
  have tail (i r : Nat) (hr : r < p) :
      ∃ u, fact (p*i+r) = fact (p*i)*u ∧ ¬p ∣ u := by
    induction r with
    | zero => exact ⟨1,(Nat.mul_one _).symm,no_small_multiple (by decide) hp.1⟩
    | succ r ih =>
      rcases ih (Nat.lt_of_succ_lt hr) with ⟨u,hu,h⟩
      have g : ¬p ∣ p*i+(r+1) := fun e => no_small_multiple (Nat.succ_pos _) hr
        (multiple_drop (prime_pos hp) e (Nat.dvd_mul_right _ _))
      exact ⟨u*(p*i+(r+1)),(congrArg (fun b => b*(p*i+(r+1))) hu).trans (assocN _ _ _),
        units_multiply hp h g⟩
  induction k with
  | zero => exact ⟨1,rfl,no_small_multiple (by decide) hp.1⟩
  | succ k ih =>
    rcases ih with ⟨u,hu,h⟩
    have hpos := prime_pos hp
    have prev : ∃ r, p = r+1 := by
      cases p with
      | zero => exact False.elim (Nat.lt_irrefl _ hpos)
      | succ r => exact ⟨r,rfl⟩
    rcases prev with ⟨r,hr⟩
    rcases tail k r (Nat.le_of_eq hr.symm) with ⟨v,hv,g⟩
    have e : fact (p*(k+1)) = fact (p*k+r)*(p*(k+1)) := by
      have he : p*(k+1) = p*k+r+1 := by rw [Nat.mul_succ,hr,Nat.add_assoc]
      rw [he]
      rfl
    have aux (a b c d : Nat) : a*b*u*v*(c*d) = a*c*(b*d)*(u*v) :=
      Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat a, Int.ofNat b, Int.ofNat u,
          Int.ofNat v, Int.ofNat c, Int.ofNat d])
        (var 0*var 1*var 2*var 3*(var 4*var 5))
        (var 0*var 4*(var 1*var 5)*(var 2*var 3)) rfl
    exact ⟨u*v,by rw [e,hv,hu,aux]; rfl,units_multiply hp h g⟩

theorem factorial_lift (hp : Prime p) (h : OrderAt p (fact k) j) :
    OrderAt p (fact (p*k)) (k+j) := by
  rcases factorial_block hp k with ⟨u,e,hu⟩
  rw [e]
  exact order_mul (m := k+j) (n := 0) hp (order_mul hp (order_power hp.1 k) h) (order_zero hu)

theorem legendre_step (hp : Prime p) (h : OrderAt p (fact (quotient p n)) j) :
    OrderAt p (fact n) (quotient p n+j) := by
  rcases quotient_decompose (prime_pos hp) n with ⟨r,e,g⟩
  exact (congrArg fact e).symm ▸ factorial_tail hp g (factorial_lift hp h)

def floors (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, n => quotient p n + floors p k (quotient p n)

def legendre (p n : Nat) := floors p n n

theorem floors_zero (p k : Nat) : floors p k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 0 + floors p k 0 = 0
    rw [ih]

theorem legendre_exact (hp : Prime p) (h : n ≤ k) :
    OrderAt p (fact n) (floors p k n) := by
  induction k generalizing n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact order_one hp.1
  | succ k ih =>
    cases n with
    | zero => rw [floors_zero]; exact order_one hp.1
    | succ n =>
      have g := Nat.lt_of_lt_of_le (quotient_reduces hp.1 (Nat.succ_pos n)) h
      exact legendre_step hp (ih (Nat.le_of_lt_succ g))

theorem legendre_factorial (hp : Prime p) (n : Nat) :
    OrderAt p (fact n) (legendre p n) := legendre_exact hp (Nat.le_refl _)

theorem legendre_divides (hp : Prime p) : p^k ∣ fact n ↔ k ≤ legendre p n :=
  order_bound (prime_pos hp) (legendre_factorial hp n)

theorem legendre_recurrence (hp : Prime p) (n : Nat) :
    legendre p n = quotient p n + legendre p (quotient p n) :=
  order_unique (prime_pos hp) (legendre_factorial hp _)
    (legendre_step hp (legendre_factorial hp _))

theorem legendre_small (hp : Prime p) (h : n < p) : legendre p n = 0 := by
  rw [legendre_recurrence hp, (quotient_small (prime_pos hp)).2 h]
  rfl

theorem legendre_mul (hp : Prime p) (n : Nat) :
    legendre p (p*n) = n + legendre p n := by
  rw [legendre_recurrence hp, quotient_multiple (prime_pos hp)]

theorem legendre_diagonal (hp : Prime p) : legendre p p = 1 := by
  have h := legendre_mul hp 1
  rw [Nat.mul_one,legendre_small hp hp.1] at h
  exact h

theorem legendre_mono (hp : Prime p) (h : m ≤ n) : legendre p m ≤ legendre p n := by
  apply (legendre_divides hp).1
  rcases factorial_multiple h with ⟨r,e⟩
  rw [e]
  exact multiple_scale (order_multiple (legendre_factorial hp m)) r

theorem prime_window (hp : Prime p) (h : p ≤ n) (g : n < p+p) : legendre p n = 1 := by
  have e : quotient p n = 1 :=
    quotient_unique (prime_pos hp) (by rw [Nat.mul_one]; exact h)
      (by rw [Nat.mul_succ, Nat.mul_one]; exact g)
  rw [legendre_recurrence hp,e,legendre_small hp hp.1]

theorem legendre_jump (hp : Prime p) (h : OrderAt p (n+1) k) :
    legendre p (n+1) = legendre p n+k :=
  order_unique (prime_pos hp) (legendre_factorial hp _) (order_mul hp (legendre_factorial hp n) h)

/-! ## Kummer carries and the prime windows in a central binomial coefficient

At each position z is the shifted sum, hence x+y or x+y+1. The
overflow test includes any incoming carry. The next state discards
the low digit of all three registers.
-/

def Adjacent (x y z : Nat) := x+y ≤ z ∧ z ≤ x+y+1

def bit (p x y z : Nat) :=
  if p*(quotient p x+quotient p y+1) ≤ z then 1 else 0

def ripple (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k+1, x, y, z => bit p x y z + ripple p k (quotient p x) (quotient p y) (quotient p z)

def carries (p a b : Nat) := ripple p (a+b) a b (a+b)

theorem carry_lower (hp : 0 < p) (h : a+b ≤ c) :
    quotient p a+quotient p b ≤ quotient p c := by
  apply (quotient_le_iff hp).2
  rw [Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add (quotient_bounds hp a).1 (quotient_bounds hp b).1) h

theorem carry_upper (hp : 0 < p) (h : c ≤ a+b+1) :
    quotient p c ≤ quotient p a+quotient p b+1 := by
  have e := Nat.add_le_add (quotient_bounds hp a).2 (quotient_bounds hp b).2
  change a+1+(b+1) ≤ p*(quotient p a+1)+p*(quotient p b+1) at e
  rw [← Nat.mul_add, ← Nat.add_assoc,Nat.add_right_comm a 1 b,← Nat.add_assoc,
    Nat.add_right_comm (quotient p a) 1 (quotient p b)] at e
  apply Nat.le_of_not_lt
  intro g
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt h e) ((quotient_le_iff hp).1 g)

theorem carry_state (hp : 0 < p) (h : Adjacent a b c) :
    Adjacent (quotient p a) (quotient p b) (quotient p c) :=
  ⟨carry_lower hp h.1,carry_upper hp h.2⟩

theorem carry_bit_exact (hp : 0 < p) (h : Adjacent a b c) :
    quotient p c = quotient p a+quotient p b+bit p a b c := by
  have g := carry_state hp h
  unfold bit
  cases Nat.lt_or_ge c (p*(quotient p a+quotient p b+1)) with
  | inl e =>
    rw [ite_eq_right (Nat.not_le_of_gt e)]
    exact Nat.le_antisymm (Nat.le_of_not_lt
      (fun l => Nat.not_le_of_gt e ((quotient_le_iff hp).1 l))) g.1
  | inr e =>
    rw [ite_eq_left e]
    exact Nat.le_antisymm g.2 ((quotient_le_iff hp).2 e)

theorem carry_digit {x y r s t : Nat} (hr : r < p) (hs : s < p) :
    bit p (p*x+r) (p*y+s) ((p*x+r)+(p*y+s)+t) =
      if p ≤ r+s+t then 1 else 0 := by
  unfold bit
  rw [quotient_block hr,quotient_block hs,Nat.mul_succ,Nat.mul_add,
    nat_four_swap (p*x) r, Nat.add_assoc (p*x+p*y)]
  cases Nat.lt_or_ge (r+s+t) p with
  | inl h => rw [ite_eq_right (Nat.not_le_of_gt h),
      ite_eq_right (Nat.not_le_of_gt (Nat.add_lt_add_left h _))]
  | inr h => rw [ite_eq_left h,ite_eq_left (Nat.add_le_add_left h _)]

theorem ripple_bound (p k a b c : Nat) : ripple p k a b c ≤ k := by
  induction k generalizing a b c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h : bit p a b c ≤ 1 := by
      unfold bit
      split <;> decide
    rw [ripple]
    exact Nat.le_trans (Nat.add_le_add h (ih _ _ _)) (Nat.le_of_eq (Nat.add_comm 1 k))

theorem ripple_symmetry (p k a b c : Nat) : ripple p k a b c = ripple p k b a c := by
  induction k generalizing a b c with
  | zero => rfl
  | succ k ih =>
    rw [ripple,ripple,ih]
    unfold bit
    rw [Nat.add_comm (quotient p a)]

theorem ripple_clear (p k a : Nat) : ripple (p+1) k a 0 a = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change bit (p+1) a 0 a + ripple (p+1) k (quotient (p+1) a) 0 (quotient (p+1) a) = 0
    rw [ih]
    unfold bit
    exact ite_eq_right (Nat.not_le_of_gt (quotient_bounds (Nat.succ_pos p) a).2)

theorem floor_carry_sum (hp : 0 < p) (h : Adjacent a b c) (k : Nat) :
    floors p k c = floors p k a + floors p k b + ripple p k a b c := by
  induction k generalizing a b c with
  | zero => rfl
  | succ k ih =>
    have e (x y r s t u : Nat) : x+y+t+(r+s+u) = (x+r)+(y+s)+(t+u) :=
      Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat x, Int.ofNat y, Int.ofNat t,
          Int.ofNat r, Int.ofNat s, Int.ofNat u])
        (var 0 + var 1 + var 2 + (var 3 + var 4 + var 5))
        (var 0 + var 3 + (var 1 + var 4) + (var 2 + var 5)) rfl
    rw [floors,floors,floors,ripple,ih (carry_state hp h)]
    exact (congrArg (fun z => z+
      (floors p k (quotient p a)+floors p k (quotient p b)+
      ripple p k (quotient p a) (quotient p b) (quotient p c))) (carry_bit_exact hp h)).trans
      (e _ _ _ _ _ _)

theorem floor_precision (hp : Prime p) (h : n ≤ k) : floors p k n = legendre p n :=
  order_unique (prime_pos hp) (legendre_exact hp h) (legendre_factorial hp _)

theorem carry_formula (hp : Prime p) (a b : Nat) :
    legendre p (a+b) = legendre p a+legendre p b+carries p a b := by
  have e := floor_carry_sum (prime_pos hp)
    (show Adjacent a b (a+b) from ⟨Nat.le_refl _,Nat.le_succ _⟩) (a+b)
  rw [floor_precision hp (Nat.le_add_right a b),floor_precision hp (Nat.le_add_left b a)] at e
  exact e

theorem kummer (hp : Prime p) (a b : Nat) :
    OrderAt p (bin (a+b) b) (carries p a b) := by
  apply order_cancel hp (order_mul hp (legendre_factorial hp a) (legendre_factorial hp b))
  rw [bin_factorial,← carry_formula hp]
  exact legendre_factorial hp _

theorem kummer_divisibility (hp : Prime p) : p^k ∣ bin (a+b) b ↔ k ≤ carries p a b :=
  order_bound (prime_pos hp) (kummer hp a b)

theorem kummer_no_carry (hp : Prime p) : ¬p ∣ bin (a+b) b ↔ carries p a b = 0 := by
  have e := kummer_divisibility (a := a) (b := b) (k := 1) hp
  rw [firstPower] at e
  exact ⟨fun h => Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun g => h (e.2 g))),
    fun h g => Nat.not_succ_le_zero _ (h ▸ e.1 g)⟩

theorem carry_association (hp : Prime p) (a b c : Nat) :
    carries p a b+carries p (a+b) c = carries p b c+carries p a (b+c) := by
  have e := congrArg (legendre p) (Nat.add_assoc a b c)
  rw [carry_formula hp (a+b),carry_formula hp a (b+c),carry_formula hp a b,
    carry_formula hp b c,Nat.add_right_comm _ (carries p a b),
    Nat.add_assoc _ (carries p a b),Nat.add_assoc (legendre p a) (legendre p b),
    ← Nat.add_assoc (legendre p a) _ (carries p b c),Nat.add_assoc _ (carries p b c)] at e
  exact eraseAdd e

theorem carry_shift (hp : Prime p) (a b : Nat) : carries p (p*a) (p*b) = carries p a b := by
  have e := carry_formula hp (p*a) (p*b)
  rw [← Nat.mul_add,legendre_mul hp,legendre_mul hp,legendre_mul hp,carry_formula hp,
    nat_four_swap a (legendre p a),Nat.add_assoc (a+b) _ (carries p (p*a) (p*b))] at e
  exact eraseAdd (eraseAdd e.symm)

theorem prime_in_central_binomial (hp : Prime p) (h : n < p) (g : p ≤ n+n) :
    OrderAt p (bin (n+n) n) 1 := by
  have e := carry_formula hp n n
  rw [prime_window hp g (Nat.add_lt_add h h),legendre_small hp h,
    Nat.zero_add] at e
  rw [e]
  exact kummer hp n n

theorem prime_gap_central_binomial (hp : Prime p) (h : p ≤ n) (g : n+n < p+p+p)
    (h₂ : 2 < p) : ¬p ∣ bin (n+n) n := by
  have e : quotient p (n+n) = 2 := by
    apply quotient_unique (prime_pos hp)
    · rw [Nat.mul_succ,Nat.mul_one]
      exact Nat.add_le_add h h
    · rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_one]
      exact g
  have g₁ : n < p+p := by
    apply Nat.lt_of_not_le
    intro t
    exact Nat.not_le_of_gt g (Nat.add_le_add t h)
  have f := carry_formula hp n n
  rw [legendre_recurrence hp (n+n),e,legendre_small hp h₂,prime_window hp h g₁] at f
  exact (kummer_no_carry hp).2 (eraseAdd (a := 2) f.symm)

/-! The discrete Chebyshev difference counts powers in (n,2n].
Each such power forces a carry when adding n to itself. -/

def tally (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => f k + tally f k

def powerWindow (p a b i : Nat) :=
  if a < p^(i+1) then (if p^(i+1) ≤ b then 1 else 0) else 0

def column (p a b i : Nat) := bit (p^(i+1)) a b (a+b)

theorem tally_mono {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) (k : Nat) :
    tally f k ≤ tally g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add (h k) ih

theorem tally_add (f g : Nat → Nat) (k : Nat) :
    tally (fun i => f i+g i) k = tally f k+tally g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tally,tally,tally,ih,nat_four_swap]

theorem tally_shift (f : Nat → Nat) (k : Nat) :
    tally f (k+1) = f 0 + tally (fun i => f (i+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tally,ih]
    change f (k+1) + (f 0 + tally (fun i => f (i+1)) k) =
      f 0 + (f (k+1) + tally (fun i => f (i+1)) k)
    exact Nat.add_left_comm _ _ _

theorem legendre_floors (hp : 0 < p) (k n : Nat) :
    floors p k n = tally (fun i => quotient (p^(i+1)) n) k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have e (m : Nat) :
        tally (fun i => quotient (p^(i+1)) (quotient p n)) m =
        tally (fun i => quotient (p^(i+1+1)) n) m := by
      induction m with
      | zero => rfl
      | succ m h =>
        rw [tally,tally,h, ← quotient_product hp (Nat.pow_pos hp),
          Nat.mul_comm p,Nat.pow_succ p (m+1)]
    rw [floors,ih,e,tally_shift _ k,firstPower]

theorem carry_columns (hp : 0 < p) (a b k : Nat) :
    ripple p k a b (a+b) = tally (column p a b) k := by
  have e := floor_carry_sum hp
    (show Adjacent a b (a+b) from ⟨Nat.le_refl _,Nat.le_succ _⟩) k
  have eq (m : Nat) :
      tally (fun i => quotient (p^(i+1)) (a+b)) m =
      tally (fun i => quotient (p^(i+1)) a+quotient (p^(i+1)) b+column p a b i) m := by
    induction m with
    | zero => rfl
    | succ m h =>
      rw [tally,tally,h]
      exact congrArg (· + _) (carry_bit_exact (Nat.pow_pos hp)
        (show Adjacent a b (a+b) from ⟨Nat.le_refl _,Nat.le_succ _⟩))
  rw [legendre_floors hp,legendre_floors hp,legendre_floors hp,eq,tally_add,tally_add] at e
  exact eraseAdd e.symm

theorem window_carry (hp : 0 < p) (n i : Nat) :
    powerWindow p n (n+n) i ≤ column p n n i := by
  unfold powerWindow column bit
  cases Nat.lt_or_ge n (p^(i+1)) with
  | inl h =>
    rw [ite_eq_left h,(quotient_small (Nat.pow_pos hp)).2 h]
    change (if p^(i+1) ≤ n+n then 1 else 0) ≤ (if p^(i+1)*1 ≤ n+n then 1 else 0)
    rw [Nat.mul_one]
    exact Nat.le_refl _
  | inr h => rw [ite_eq_right (Nat.not_lt_of_ge h)]; exact Nat.zero_le _

theorem chebyshev_window (hp : Prime p) (n : Nat) :
    p^(tally (powerWindow p n (n+n)) (n+n)) ∣ bin (n+n) n := by
  apply (kummer_divisibility hp).2
  unfold carries
  rw [carry_columns (prime_pos hp)]
  exact tally_mono (window_carry (prime_pos hp) n) _

theorem high_column_clear (h : a+b < p^(k+1)) : column p a b k = 0 := by
  have e : 0 < p^(k+1) := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  unfold column bit
  rw [(quotient_small e).2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h),
    (quotient_small e).2 (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)]
  change (if p^(k+1)*1 ≤ a+b then 1 else 0) = 0
  rw [Nat.mul_one,ite_eq_right (Nat.not_le_of_gt h)]

theorem window_composition (p i : Nat) (h : a ≤ b) (g : b ≤ c) :
    powerWindow p a c i = powerWindow p a b i + powerWindow p b c i := by
  unfold powerWindow
  cases Nat.lt_or_ge b (p^(i+1)) with
  | inl e =>
    rw [ite_eq_left e,ite_eq_left (Nat.lt_of_le_of_lt h e),
      ite_eq_right (Nat.not_le_of_gt e),ite_eq_left (Nat.lt_of_le_of_lt h e),Nat.zero_add]
  | inr e =>
    rw [ite_eq_right (Nat.not_lt_of_ge e),ite_eq_left e,ite_eq_left (Nat.le_trans e g)]
    rfl

/-! ## Möbius inversion

Coordinates enumerate divisors of p²q as 1,p,p²,q,pq,p²q.
The two commuting first differences implement μ along each chain.
On a squarefree cube the coordinates are 1,p,q,r,pq,pr,qr,pqr.
-/

def zetaPQ (a b c d : Int) := a + b + c + d

def muPQ (a b c d : Int) := d - b - c + a

def zetaP2Q (a b c d e f : Int) := a + b + c + d + e + f

def muP2Q (b c e f : Int) := f - c - e + b

def zetaCube (a b c d e f g h : Int) := a + b + c + d + e + f + g + h

def muCube (a b c d e f g h : Int) := h - e - f - g + b + c + d - a

theorem mobius_p2 (a b c : Int) :
    a + b + c - (a + b) = c :=
  poly_eq_of_norm (values [a, b, c])
    (var 0 + var 1 + var 2 - (var 0 + var 1))
    (var 2) rfl

theorem mobius_chain_inverse (a b c : Int) :
    a + (b - a) + (c - b) = c :=
  poly_eq_of_norm (values [a, b, c])
    (var 0 + (var 1 - var 0) + (var 2 - var 1))
    (var 2) rfl

theorem mobius_pq (a b c d : Int) :
    muPQ a (a + b) (a + c) (zetaPQ a b c d) = d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + var 1 + var 2 + var 3 - (var 0 + var 1) - (var 0 + var 2) + var 0)
    (var 3) rfl

theorem zeta_pq (a b c d : Int) :
    zetaPQ a (b - a) (c - a) (muPQ a b c d) = d :=
  poly_eq_of_norm (values [a, b, c, d])
    (var 0 + (var 1 - var 0) + (var 2 - var 0) + (var 3 - var 1 - var 2 + var 0))
    (var 3) rfl

theorem mobius_p2q (a b c d e f : Int) :
    muP2Q (a + b) (a + b + c) (zetaPQ a b d e) (zetaP2Q a b c d e f) = f :=
  poly_eq_of_norm (values [a, b, c, d, e, f])
    (var 0 + var 1 + var 2 + var 3 + var 4 + var 5 - (var 0 + var 1 + var 2) - (var 0 + var 1 + var 3 +
      var 4) + (var 0 + var 1))
    (var 5) rfl

theorem zeta_p2q (a b c d e f : Int) :
    zetaP2Q a (b - a) (c - b) (d - a) (muPQ a b d e) (muP2Q b c e f) = f :=
  poly_eq_of_norm (values [a, b, c, d, e, f])
    (var 0 + (var 1 - var 0) + (var 2 - var 1) + (var 3 - var 0) + (var 4 - var 1 - var 3 + var 0) +
      (var 5 - var 2 - var 4 + var 1))
    (var 5) rfl

theorem mobius_cube (a b c d e f g h : Int) :
    muCube a (a + b) (a + c) (a + d) (zetaPQ a b c e) (zetaPQ a b d f) (zetaPQ a c d g) (zetaCube a b c
      d e f g h) = h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0 + var 1 + var 2 + var 3 + var 4 + var 5 + var 6 + var 7 - (var 0 + var 1 + var 2 + var 4) -
      (var 0 + var 1 + var 3 + var 5) - (var 0 + var 2 + var 3 + var 6) + (var 0 + var 1) + (var 0 +
      var 2) + (var 0 + var 3) - var 0)
    (var 7) rfl

theorem zeta_cube (a b c d e f g h : Int) :
    zetaCube a (b - a) (c - a) (d - a) (muPQ a b c e) (muPQ a b d f) (muPQ a c d g) (muCube a b c d e f
      g h) = h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0 + (var 1 - var 0) + (var 2 - var 0) + (var 3 - var 0) + (var 4 - var 1 - var 2 + var 0) +
      (var 5 - var 1 - var 3 + var 0) + (var 6 - var 2 - var 3 + var 0) + (var 7 - var 4 - var 5 -
      var 6 + var 1 + var 2 + var 3 - var 0))
    (var 7) rfl

theorem mobius_layers (a b c d e f g h : Int) :
    muCube a b c d e f g h = muPQ d f g h - muPQ a b c e :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 7 - var 4 - var 5 - var 6 + var 1 + var 2 + var 3 - var 0)
    (var 7 - var 5 - var 6 + var 3 - (var 4 - var 1 - var 2 + var 0)) rfl

theorem mobius_pq_product (a c b d : Int) :
    muPQ (a*c) (b*c) (a*d) (b*d) = (b - a)*(d - c) :=
  poly_eq_of_norm (values [a, c, b, d])
    (var 2*var 3 - (var 2*var 1) - (var 0*var 3) + (var 0*var 1))
    ((var 2 - var 0)*(var 3 - var 1)) rfl

theorem mobius_cube_product (a c e b d f : Int) :
    muCube (a*c*e) (b*c*e) (a*d*e) (a*c*f) (b*d*e) (b*c*f) (a*d*f) (b*d*f) = (b - a)*(d - c)*(f - e) :=
  poly_eq_of_norm (values [a, c, e, b, d, f])
    (var 3*var 4*var 5 - (var 3*var 4*var 2) - (var 3*var 1*var 5) - (var 0*var 4*var 5) + (var 3*var
      1*var 2) + (var 0*var 4*var 2) + (var 0*var 1*var 5) - (var 0*var 1*var 2))
    ((var 3 - var 0)*(var 4 - var 1)*(var 5 - var 2)) rfl

theorem divisor_sum_p2q (p q : Int) :
    zetaP2Q 1 p (p*p) q (p*q) (p*p*q) = (1 + p + (p*p))*(1 + q) :=
  poly_eq_of_norm (values [p, q])
    (1 + var 0 + (var 0*var 0) + var 1 + (var 0*var 1) + (var 0*var 0*var 1))
    ((1 + var 0 + (var 0*var 0))*(1 + var 1)) rfl

theorem totient_pq (p q : Int) :
    muPQ 1 p q (p*q) = (p - 1)*(q - 1) :=
  poly_eq_of_norm (values [p, q])
    (var 0*var 1 - var 0 - var 1 + 1)
    ((var 0 - 1)*(var 1 - 1)) rfl

theorem totient_p2q (p q : Int) :
    muP2Q p (p*p) (p*q) (p*p*q) = p*(p - 1)*(q - 1) :=
  poly_eq_of_norm (values [p, q])
    (var 0*var 0*var 1 - (var 0*var 0) - (var 0*var 1) + var 0)
    (var 0*(var 0 - 1)*(var 1 - 1)) rfl

theorem totient_pqr (p q r : Int) :
    muCube 1 p q r (p*q) (p*r) (q*r) (p*q*r) = (p - 1)*(q - 1)*(r - 1) :=
  poly_eq_of_norm (values [p, q, r])
    (var 0*var 1*var 2 - (var 0*var 1) - (var 0*var 2) - (var 1*var 2) + var 0 + var 1 + var 2 - 1)
    ((var 0 - 1)*(var 1 - 1)*(var 2 - 1)) rfl

/-! ## Continued fractions

A frame contains the current column followed by the preceding column.
Index zero represents [a₀], with fictitious predecessor 1/0. Thus the
determinant at index k+1 is (−1)^k. All partial quotients may be signed.
-/

structure Frame where
  x : Int
  y : Int
  u : Int
  v : Int

def advance (f : Frame) (a : Int) : Frame :=
  ⟨a*f.x+f.u,a*f.y+f.v,f.x,f.y⟩

def convergent (r : Nat → Int) : Nat → Frame
  | 0 => ⟨r 0,1,1,0⟩
  | k+1 => advance (convergent r k) (r (k+1))

def num (r : Nat → Int) (k : Nat) := (convergent r k).x

def den (r : Nat → Int) (k : Nat) := (convergent r k).y

def alternating : Nat → Int
  | 0 => 1
  | k+1 => -alternating k

def Primitive (x y : Int) := ∃ a b : Int, a*x+b*y = 1

def wedge (x y u v : Int) := x*v - (y*u)

def residue (x y a b : Int) := b*x - (a*y)

theorem wedge_step (a x u y v : Int) :
    wedge (a*x + u) (a*y + v) x y = -(wedge x y u v) :=
  poly_eq_of_norm (values [a, x, u, y, v])
    ((var 0*var 1 + var 2)*var 3 - ((var 0*var 3 + var 4)*var 1))
    (-(var 1*var 4 - (var 3*var 2))) rfl

theorem wedge_skip (b a x u y v : Int) :
    wedge (b*(a*x + u) + x) (b*(a*y + v) + y) x y = -b*wedge x y u v :=
  poly_eq_of_norm (values [b, a, x, u, y, v])
    ((var 0*(var 1*var 2 + var 3) + var 2)*var 4 - ((var 0*(var 1*var 4 + var 5) + var 4)*var 2))
    (-var 0*(var 2*var 5 - (var 4*var 3))) rfl

theorem wedge_lattice (a x b u y v c d : Int) :
    wedge (a*x + (b*u)) (a*y + (b*v)) (c*x + (d*u)) (c*y + (d*v)) = wedge a b c d*wedge x y u v :=
  poly_eq_of_norm (values [a, x, b, u, y, v, c, d])
    ((var 0*var 1 + (var 2*var 3))*(var 6*var 4 + (var 7*var 5)) - ((var 0*var 4 + (var 2*var 5))*(var
      6*var 1 + (var 7*var 3))))
    ((var 0*var 7 - (var 2*var 6))*(var 1*var 5 - (var 4*var 3))) rfl

theorem wedge_fan (a x u y v b : Int) :
    wedge (a*x + u) (a*y + v) (b*x + u) (b*y + v) = (a - b)*wedge x y u v :=
  poly_eq_of_norm (values [a, x, u, y, v, b])
    ((var 0*var 1 + var 2)*(var 5*var 3 + var 4) - ((var 0*var 3 + var 4)*(var 5*var 1 + var 2)))
    ((var 0 - var 5)*(var 1*var 4 - (var 3*var 2))) rfl

theorem wedge_error (x y a b v u : Int) :
    residue x y a b*v - (residue u v a b*y) = b*wedge x y u v :=
  poly_eq_of_norm (values [x, y, a, b, v, u])
    ((var 3*var 0 - (var 2*var 1))*var 4 - ((var 3*var 5 - (var 2*var 4))*var 1))
    (var 3*(var 0*var 4 - (var 1*var 5))) rfl

theorem wedge_target (x y a b u v : Int) :
    residue x y a b*u - (residue u v a b*x) = a*wedge x y u v :=
  poly_eq_of_norm (values [x, y, a, b, u, v])
    ((var 3*var 0 - (var 2*var 1))*var 4 - ((var 3*var 4 - (var 2*var 5))*var 0))
    (var 2*(var 0*var 5 - (var 1*var 4))) rfl

theorem wedge_coordinate_x (a b u v x y : Int) :
    wedge a b u v*x + (wedge x y a b*u) = a*wedge x y u v :=
  poly_eq_of_norm (values [a, b, u, v, x, y])
    ((var 0*var 3 - (var 1*var 2))*var 4 + ((var 4*var 1 - (var 5*var 0))*var 2))
    (var 0*(var 4*var 3 - (var 5*var 2))) rfl

theorem wedge_coordinate_y (a b u v y x : Int) :
    wedge a b u v*y + (wedge x y a b*v) = b*wedge x y u v :=
  poly_eq_of_norm (values [a, b, u, v, y, x])
    ((var 0*var 3 - (var 1*var 2))*var 4 + ((var 5*var 1 - (var 4*var 0))*var 3))
    (var 1*(var 5*var 3 - (var 4*var 2))) rfl

theorem error_recurrence (t x u y v a b : Int) :
    residue (t*x + u) (t*y + v) a b = t*residue x y a b + residue u v a b :=
  poly_eq_of_norm (values [t, x, u, y, v, a, b])
    (var 6*(var 0*var 1 + var 2) - (var 5*(var 0*var 3 + var 4)))
    (var 0*(var 6*var 1 - (var 5*var 3)) + (var 6*var 2 - (var 5*var 4))) rfl

theorem terminal_one (t x u y v : Int) :
    wedge (t*x + u + x) (t*y + v + y) ((t + 1)*x + u) ((t + 1)*y + v) = 0 :=
  poly_eq_of_norm (values [t, x, u, y, v])
    ((var 0*var 1 + var 2 + var 1)*((var 0 + 1)*var 3 + var 4) - ((var 0*var 3 + var 4 + var 3)*((var 0
      + 1)*var 1 + var 2)))
    0 rfl

theorem alternating_period (n : Nat) : alternating (n+2) = alternating n :=
  ineg_neg _

theorem alternating_even (n : Nat) : alternating (n+n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.add_right_comm n 1 n,alternating_period,ih]

theorem alternating_odd (n : Nat) : alternating (n+n+1) = -1 :=
  congrArg Neg.neg (alternating_even n)

theorem alternating_square (n : Nat) : alternating n * alternating n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change -alternating n * (-alternating n) = 1
    rw [ineg_mul,imul_neg,ineg_neg,ih]

theorem primitive_wedge {x y u v : Int} (h : wedge x y u v * wedge x y u v = 1) :
    Primitive x y := by
  refine ⟨v*wedge x y u v,-u*wedge x y u v,?_⟩
  rw [← h]
  exact poly_eq_of_norm (values [v, x, y, u])
      (var 0*(var 1*var 0 - (var 2*var 3))*var 1 + (-var 3*(var 1*var 0 - (var 2*var 3))*var 2))
      ((var 1*var 0 - (var 2*var 3))*(var 1*var 0 - (var 2*var 3))) rfl

theorem primitive_divisor {x y z : Int} (h : Primitive x y) (hx : z ∣ x) (hy : z ∣ y) :
    z ∣ 1 := by
  rcases h with ⟨a,b,h⟩
  rcases hx with ⟨r,rfl⟩
  rcases hy with ⟨s,rfl⟩
  refine ⟨a*r+b*s,h.symm.trans ?_⟩
  exact poly_eq_of_norm (values [a, z, r, b, s])
      (var 0*(var 1*var 2) + (var 3*(var 1*var 4)))
      (var 1*(var 0*var 2 + (var 3*var 4))) rfl

theorem primitive_neighbor {x y u v : Int} (h : wedge x y u v * wedge x y u v = 1)
    (a : Int) : Primitive (a*x+u) (a*y+v) := by
  apply primitive_wedge (u := x) (v := y)
  rw [wedge_step,ineg_mul,imul_neg,ineg_neg,h]

variable (r : Nat → Int)

theorem numerator_recurrence (k : Nat) :
    num r (k+2) = r (k+2)*num r (k+1)+num r k := rfl

theorem denominator_recurrence (k : Nat) :
    den r (k+2) = r (k+2)*den r (k+1)+den r k := rfl

theorem determinant_recurrence (k : Nat) :
    wedge (num r (k+2)) (den r (k+2)) (num r (k+1)) (den r (k+1)) =
      -wedge (num r (k+1)) (den r (k+1)) (num r k) (den r k) :=
  wedge_step _ _ _ _ _

theorem convergent_determinant (k : Nat) :
    num r (k+1)*den r k-den r (k+1)*num r k = alternating k := by
  induction k with
  | zero =>
    have h (x a : Int) : (a*x+1)*1-(a*1+0)*x = 1 :=
      poly_eq_of_norm (values [a, x])
        ((var 0*var 1 + 1)*1 - ((var 0*1 + 0)*var 1))
        1 rfl
    exact h _ _
  | succ k ih => exact (determinant_recurrence r k).trans (congrArg Neg.neg ih)

theorem even_bracket (k : Nat) :
    num r (k+k+1)*den r (k+k)-den r (k+k+1)*num r (k+k) = 1 :=
  (convergent_determinant r _).trans (alternating_even k)

theorem odd_bracket (k : Nat) :
    num r (k+k+2)*den r (k+k+1)-den r (k+k+2)*num r (k+k+1) = -1 :=
  (convergent_determinant r _).trans (alternating_odd k)

theorem adjacent_bezout (k : Nat) : Primitive (num r (k+1)) (den r (k+1)) := by
  apply primitive_wedge (u := num r k) (v := den r k)
  unfold wedge
  rw [convergent_determinant,alternating_square]

theorem convergent_coprime (k : Nat) {z : Int} (hx : z ∣ num r k) (hy : z ∣ den r k) :
    z ∣ 1 := by
  cases k with
  | zero => exact hy
  | succ k => exact primitive_divisor (adjacent_bezout r k) hx hy

theorem adjacent_denominators (k : Nat) : Primitive (den r k) (den r (k+1)) := by
  apply primitive_wedge (u := num r k) (v := num r (k+1))
  unfold wedge
  rw [imul_comm (den r k),convergent_determinant,alternating_square]

theorem intermediate_convergent (k : Nat) (t : Int) :
    Primitive (t*num r (k+1)+num r k) (t*den r (k+1)+den r k) := by
  apply primitive_neighbor
  unfold wedge
  rw [convergent_determinant,alternating_square]

theorem skipped_convergents (k : Nat) :
    wedge (num r (k+2)) (den r (k+2)) (num r k) (den r k) = r (k+2)*alternating k := by
  have h (a x y u v : Int) : wedge (a*x+u) (a*y+v) u v = a*wedge x y u v :=
    poly_eq_of_norm (values [a, x, u, y, v])
      ((var 0*var 1 + var 2)*var 4 - ((var 0*var 3 + var 4)*var 2))
      (var 0*(var 1*var 4 - (var 3*var 2))) rfl
  rw [numerator_recurrence,denominator_recurrence,h]
  unfold wedge
  rw [convergent_determinant]

theorem convergent_residual (k : Nat) (a b : Int) :
    residue (num r (k+1)) (den r (k+1)) a b*den r k -
      residue (num r k) (den r k) a b*den r (k+1) = b*alternating k := by
  rw [wedge_error]
  unfold wedge
  rw [convergent_determinant]

theorem denominator_positive (hr : ∀ i, 0 < r (i+1)) (k : Nat) : 0 < den r k := by
  have e (i : Nat) : 0 < den r (i+1) ∧ 0 < den r i := by
    induction i with
    | zero =>
      change 0 < r 1*1+0 ∧ 0 < (1 : Int)
      rw [imul_one,iadd_zero]
      exact ⟨hr 0,by decide⟩
    | succ i ih =>
      rw [denominator_recurrence]
      exact ⟨ilt_add_pos_nonneg (imul_pos_af (hr _) ih.1) (pos_nonneg ih.2),ih.1⟩
  exact (e k).2

theorem denominator_growth (hr : ∀ i, 0 < r (i+1)) (k : Nat) :
    den r (k+1)+den r k ≤ den r (k+2) := by
  rw [denominator_recurrence]
  have e := imul_le_right (pos_nonneg (denominator_positive r hr (k+1)))
    (show 1 ≤ r (k+2) from hr _)
  rw [ione_mul] at e
  exact iadd_le_iadd_af e (ile_refl_af _)

/-! ## Norm composition and unit orbits -/

def realPart (d x y u v : Int) := x*u + (d*y*v)

def radPart (x y u v : Int) := x*v + (y*u)

def pairing (d x y u v : Int) := x*u - (d*y*v)

theorem brahmagupta_fibonacci (d x y u v : Int) :
    norm d x y*norm d u v = norm d (realPart d x y u v) (radPart x y u v) :=
  poly_eq_of_norm (values [d, x, y, u, v])
    ((var 1*var 1 - (var 0*(var 2*var 2)))*(var 3*var 3 - (var 0*(var 4*var 4))))
    ((var 1*var 3 + (var 0*var 2*var 4))*(var 1*var 3 + (var 0*var 2*var 4)) - (var 0*((var 1*var 4 +
      (var 2*var 3))*(var 1*var 4 + (var 2*var 3))))) rfl

theorem gaussian_composition (x y u v : Int) :
    (x*x + (y*y))*(u*u + (v*v)) = (x*u - (y*v))*(x*u - (y*v)) + ((x*v + (y*u))*(x*v + (y*u))) :=
  poly_eq_of_norm (values [x, y, u, v])
    ((var 0*var 0 + (var 1*var 1))*(var 2*var 2 + (var 3*var 3)))
    ((var 0*var 2 - (var 1*var 3))*(var 0*var 2 - (var 1*var 3)) + ((var 0*var 3 + (var 1*var 2))*(var
      0*var 3 + (var 1*var 2)))) rfl

theorem lagrange_pell (d x y u v : Int) :
    pairing d x y u v*pairing d x y u v - (d*wedge x y u v*wedge x y u v) = norm d x y*norm d u v :=
  poly_eq_of_norm (values [d, x, y, u, v])
    ((var 1*var 3 - (var 0*var 2*var 4))*(var 1*var 3 - (var 0*var 2*var 4)) - (var 0*(var 1*var 4 -
      (var 2*var 3))*(var 1*var 4 - (var 2*var 3))))
    ((var 1*var 1 - (var 0*(var 2*var 2)))*(var 3*var 3 - (var 0*(var 4*var 4)))) rfl

theorem pell_polarization (d x u y v : Int) :
    norm d (x + u) (y + v) - norm d (x - u) (y - v) = 4*pairing d x y u v :=
  poly_eq_of_norm (values [d, x, u, y, v])
    ((var 1 + var 2)*(var 1 + var 2) - (var 0*((var 3 + var 4)*(var 3 + var 4))) - ((var 1 - var 2)*(var
      1 - var 2) - (var 0*((var 3 - var 4)*(var 3 - var 4)))))
    (4*(var 1*var 2 - (var 0*var 3*var 4))) rfl

theorem pell_parallelogram (d x u y v : Int) :
    norm d (x + u) (y + v) + norm d (x - u) (y - v) = 2*(norm d x y + norm d u v) :=
  poly_eq_of_norm (values [d, x, u, y, v])
    ((var 1 + var 2)*(var 1 + var 2) - (var 0*((var 3 + var 4)*(var 3 + var 4))) + ((var 1 - var 2)*(var
      1 - var 2) - (var 0*((var 3 - var 4)*(var 3 - var 4)))))
    (2*(var 1*var 1 - (var 0*(var 3*var 3)) + (var 2*var 2 - (var 0*(var 4*var 4))))) rfl

theorem pell_wedge_action (d x y u v s t : Int) :
    wedge (realPart d x y u v) (radPart x y u v) (realPart d x y s t) (radPart x y s t) = norm d x
      y*wedge u v s t :=
  poly_eq_of_norm (values [d, x, y, u, v, s, t])
    ((var 1*var 3 + (var 0*var 2*var 4))*(var 1*var 6 + (var 2*var 5)) - ((var 1*var 4 + (var 2*var
      3))*(var 1*var 5 + (var 0*var 2*var 6))))
    ((var 1*var 1 - (var 0*(var 2*var 2)))*(var 3*var 6 - (var 4*var 5))) rfl

theorem pell_double (d x y : Int) :
    norm d (2*x*x - norm d x y) (2*x*y) = norm d x y*norm d x y :=
  poly_eq_of_norm (values [d, x, y])
    ((2*var 1*var 1 - (var 1*var 1 - (var 0*(var 2*var 2))))*(2*var 1*var 1 - (var 1*var 1 - (var 0*(var
      2*var 2)))) - (var 0*(2*var 1*var 2*(2*var 1*var 2))))
    ((var 1*var 1 - (var 0*(var 2*var 2)))*(var 1*var 1 - (var 0*(var 2*var 2)))) rfl

theorem pell_triple_radical (x y d : Int) :
    radPart x y (realPart d x y x y) (radPart x y x y) = (4*x*x - norm d x y)*y :=
  poly_eq_of_norm (values [x, y, d])
    (var 0*(var 0*var 1 + (var 1*var 0)) + (var 1*(var 0*var 0 + (var 2*var 1*var 1))))
    ((4*var 0*var 0 - (var 0*var 0 - (var 2*(var 1*var 1))))*var 1) rfl

theorem pell_ratio_real (d x y u v : Int) :
    realPart d x y (realPart d x (-y) u v) (radPart x (-y) u v) = norm d x y*u :=
  poly_eq_of_norm (values [d, x, y, u, v])
    (var 1*(var 1*var 3 + (var 0*(-var 2)*var 4)) + (var 0*var 2*(var 1*var 4 + (-var 2*var 3))))
    ((var 1*var 1 - (var 0*(var 2*var 2)))*var 3) rfl

theorem pell_ratio_radical (x y d u v : Int) :
    radPart x y (realPart d x (-y) u v) (radPart x (-y) u v) = norm d x y*v :=
  poly_eq_of_norm (values [x, y, d, u, v])
    (var 0*(var 0*var 4 + (-var 1*var 3)) + (var 1*(var 0*var 3 + (var 2*(-var 1)*var 4))))
    ((var 0*var 0 - (var 2*(var 1*var 1)))*var 4) rfl

theorem pell_trace_real (d x y u v : Int) :
    realPart d x y (realPart d x y u v) (radPart x y u v) = 2*x*realPart d x y u v - (norm d x y*u) :=
  poly_eq_of_norm (values [d, x, y, u, v])
    (var 1*(var 1*var 3 + (var 0*var 2*var 4)) + (var 0*var 2*(var 1*var 4 + (var 2*var 3))))
    (2*var 1*(var 1*var 3 + (var 0*var 2*var 4)) - ((var 1*var 1 - (var 0*(var 2*var 2)))*var 3)) rfl

theorem pell_trace_radical (x y d u v : Int) :
    radPart x y (realPart d x y u v) (radPart x y u v) = 2*x*radPart x y u v - (norm d x y*v) :=
  poly_eq_of_norm (values [x, y, d, u, v])
    (var 0*(var 0*var 4 + (var 1*var 3)) + (var 1*(var 0*var 3 + (var 2*var 1*var 4))))
    (2*var 0*(var 0*var 4 + (var 1*var 3)) - ((var 0*var 0 - (var 2*(var 1*var 1)))*var 4)) rfl

theorem pell_cassini_radical (x y d u v : Int) :
    radPart x y (realPart d x y u v) (radPart x y u v)*v - (radPart x y u v*radPart x y u v) = -y*y*norm
      d u v :=
  poly_eq_of_norm (values [x, y, d, u, v])
    ((var 0*(var 0*var 4 + (var 1*var 3)) + (var 1*(var 0*var 3 + (var 2*var 1*var 4))))*var 4 - ((var
      0*var 4 + (var 1*var 3))*(var 0*var 4 + (var 1*var 3))))
    (-var 1*var 1*(var 3*var 3 - (var 2*(var 4*var 4)))) rfl

variable {d x y u v : Int}

theorem positive_pell_composition (h : norm d x y = 1) (g : norm d u v = 1) :
    norm d (realPart d x y u v) (radPart x y u v) = 1 := by
  rw [← brahmagupta_fibonacci,h,g]
  rfl

theorem negative_pell_pair (h : norm d x y = -1) (g : norm d u v = -1) :
    norm d (realPart d x y u v) (radPart x y u v) = 1 := by
  rw [← brahmagupta_fibonacci,h,g]
  rfl

theorem negative_pell_square (h : norm d x y = -1) :
    norm d (2*x*x+1) (2*x*y) = 1 := by
  have g := pell_double d x y
  rw [h] at g
  exact g

theorem negative_primitive (h : norm d x y = -1) : Primitive x y := by
  refine ⟨-x,d*y,?_⟩
  have e : -x*x+d*y*y = -norm d x y :=
    poly_eq_of_norm (values [x, d, y])
      (-var 0*var 0 + (var 1*var 2*var 2))
      (-(var 0*var 0 - (var 1*(var 2*var 2)))) rfl
  rw [e,h]
  rfl

theorem positive_primitive (h : norm d x y = 1) : Primitive x y := by
  refine ⟨x,-d*y,?_⟩
  rw [← h]
  exact poly_eq_of_norm (values [x, d, y])
      (var 0*var 0 + (-var 1*var 2*var 2))
      (var 0*var 0 - (var 1*(var 2*var 2))) rfl

def orbit (d x y : Int) : Nat → Int × Int
  | 0 => (1,0)
  | k+1 =>
    let a := orbit d x y k
    (realPart d x y a.1 a.2,radPart x y a.1 a.2)

theorem unit_orbit (h : norm d x y = 1) (k : Nat) :
    norm d (orbit d x y k).1 (orbit d x y k).2 = 1 := by
  induction k with
  | zero =>
    change 1*1-d*(0*0) = 1
    rw [imul_zero,imul_zero]
    rfl
  | succ k ih => exact positive_pell_composition h ih

theorem antiunit_orbit (h : norm d x y = -1) (k : Nat) :
    norm d (orbit d x y k).1 (orbit d x y k).2 = alternating k := by
  induction k with
  | zero =>
    change 1*1-d*(0*0) = 1
    rw [imul_zero,imul_zero]
    rfl
  | succ k ih =>
    have e := (brahmagupta_fibonacci d x y (orbit d x y k).1 (orbit d x y k).2).symm
    rw [h,ih,ineg_mul,ione_mul] at e
    exact e

theorem unit_cassini (h : norm d x y = 1) (k : Nat) :
    (orbit d x y (k+2)).2*(orbit d x y k).2 -
    (orbit d x y (k+1)).2*(orbit d x y (k+1)).2 = -y*y := by
  have e := pell_cassini_radical x y d (orbit d x y k).1 (orbit d x y k).2
  rw [unit_orbit h,imul_one] at e
  exact e

theorem pell_34_convergent :
    ∃ a : Nat → Int, num a 3 = 35 ∧ den a 3 = 6 ∧ norm 34 (num a 3) (den a 3) = 1 :=
  ⟨values [5,1,4,1],rfl,rfl,rfl⟩

theorem pell_34_positive_family (k : Nat) :
    norm 34 (orbit 34 35 6 k).1 (orbit 34 35 6 k).2 = 1 :=
  unit_orbit rfl k

end ExactCert10.Arithmetic

namespace ExactCert10.Chains

open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Oriented simplicial chains

Chains are formal integer combinations. Testing against every integral
cochain detects each individual coefficient. Vanishing is always proved
for all tests, including when vertices coincide under gluing.
-/

inductive Chain (A : Type) where
  | basis (a : A)
  | null
  | sum (s t : Chain A)
  | scale (k : Int) (s : Chain A)

open Chain

variable {A B C V : Type}

def read (f : A → Int) : Chain A → Int
  | basis a => f a
  | null => 0
  | sum s t => read f s + read f t
  | scale k s => k * read f s

def Vanishes (s : Chain A) := ∀ f, read f s = 0

def boundary (d : A → Chain B) : Chain A → Chain B
  | basis a => d a
  | null => null
  | sum s t => sum (boundary d s) (boundary d t)
  | scale k s => scale k (boundary d s)

def minus (s t : Chain A) := sum s (scale (-1) t)

theorem read_minus (f : A → Int) (s t : Chain A) :
    read f (minus s t) = read f s - read f t := by
  change read f s + -1 * read f t = read f s - read f t
  rw [ineg_mul,ione_mul]
  rfl

theorem read_zero (s : Chain A) : read (fun _ => 0) s = 0 := by
  induction s with
  | basis a => rfl
  | null => rfl
  | sum s t ih jh => rw [read,ih,jh]; rfl
  | scale k s ih => rw [read,ih,imul_zero]

theorem read_linear (f g : A → Int) (s : Chain A) :
    read (fun a => f a+g a) s = read f s + read g s := by
  induction s with
  | basis a => rfl
  | null => rfl
  | sum s t ih jh => rw [read,ih,jh,iadd_four_swap]; rfl
  | scale k s ih => rw [read,ih,imul_add]; rfl

theorem read_scaling (k : Int) (f : A → Int) (s : Chain A) :
    read (fun a => k*f a) s = k*read f s := by
  induction s with
  | basis a => rfl
  | null => exact (imul_zero _).symm
  | sum s t ih jh => rw [read,ih,jh,← imul_add]; rfl
  | scale l s ih =>
    rw [read,ih,← imul_assoc,imul_comm l,imul_assoc]
    rfl

theorem read_congr {f g : A → Int} (h : ∀ a, f a = g a) (s : Chain A) :
    read f s = read g s := by
  induction s with
  | basis a => exact h a
  | null => rfl
  | sum s t ih jh => rw [read,ih,jh]; rfl
  | scale l s ih => rw [read,ih]; rfl

theorem stokes (d : A → Chain B) (f : B → Int) (s : Chain A) :
    read f (boundary d s) = read (fun a => read f (d a)) s := by
  induction s with
  | basis a => rfl
  | null => rfl
  | sum s t ih jh => rw [boundary,read,ih,jh]; rfl
  | scale l s ih => rw [boundary,read,ih]; rfl

theorem boundary_vanishes {s : Chain A} (h : Vanishes s) (d : A → Chain B) :
    Vanishes (boundary d s) := by
  intro f
  rw [stokes,h]

theorem boundary_sub (d : A → Chain B) (s t : Chain A) (f : B → Int) :
    read f (boundary d (minus s t)) = read f (boundary d s) - read f (boundary d t) :=
  read_minus f _ _

theorem boundary_composition (d : A → Chain B) (e : B → Chain C) (s : Chain A) :
    boundary e (boundary d s) = boundary (fun a => boundary e (d a)) s := by
  induction s with
  | basis a => rfl
  | null => rfl
  | sum s t ih jh => rw [boundary,boundary,ih,jh]; rfl
  | scale l s ih => rw [boundary,boundary,ih]; rfl

theorem boundary_extension {d : A → Chain B} (h : ∀ a, Vanishes (d a)) (s : Chain A) :
    Vanishes (boundary d s) := by
  intro f
  rw [stokes]
  exact (read_congr (g := fun _ => 0) (fun a => h a f) s).trans (read_zero s)

theorem cancel_shared_face (p q r : Chain A) (f : A → Int) :
    read f (sum (minus p q) (minus q r)) = read f (minus p r) := by
  rw [read,read_minus,read_minus,read_minus]
  exact (show ∀ x y z : Int, x-y+(y-z) = x-z from fun x y z =>
    poly_eq_of_norm (values [x, y, z])
      (var 0 - var 1 + (var 1 - var 2))
      (var 0 - var 2) rfl) _ _ _

abbrev Edge (V : Type) := V × V
abbrev Face (V : Type) := V × V × V
abbrev Cell (V : Type) := V × V × V × V

def d1 (e : Edge V) := minus (basis e.2) (basis e.1)

def d2 (f : Face V) : Chain (Edge V) :=
  let (a,b,c) := f
  sum (minus (basis (b,c)) (basis (a,c))) (basis (a,b))

def d3 (s : Cell V) : Chain (Face V) :=
  let (a,b,c,d) := s
  sum (minus (basis (b,c,d)) (basis (a,c,d)))
      (minus (basis (a,b,d)) (basis (a,b,c)))

theorem closed_vertex_count (s : Chain (Edge V)) (z : Int) :
    read (fun _ => z) (boundary d1 s) = 0 := by
  rw [stokes]
  refine (read_congr (g := fun _ => 0) ?_ s).trans (read_zero s)
  intro a
  unfold d1
  rw [read_minus]
  exact isub_self z

theorem triangle_closed (f : Face V) : Vanishes (boundary d1 (d2 f)) := by
  rcases f with ⟨a,b,c⟩
  intro g
  have e (x y z : Int) :
      z+ -1*y + -1*(z+ -1*x) + (y+ -1*x) = 0 :=
    poly_eq_of_norm (values [z, y, x])
      (var 0 + (-1*var 1) + (-1*(var 0 + (-1*var 2))) + (var 1 + (-1*var 2)))
      0 rfl
  exact e (g a) (g b) (g c)

theorem surface_nilpotence (s : Chain (Face V)) : Vanishes (boundary d1 (boundary d2 s)) := by
  rw [boundary_composition]
  exact boundary_extension triangle_closed s

theorem tetrahedron_closed (s : Cell V) : Vanishes (boundary d2 (d3 s)) := by
  rcases s with ⟨a,b,c,d⟩
  intro g
  have e (p q r t u v : Int) :
      v+ -1*u+t + -1*(v+ -1*r+q) + (u+ -1*r+p + -1*(t+ -1*q+p)) = 0 :=
    poly_eq_of_norm (values [v, u, t, r, q, p])
      (var 0 + (-1*var 1) + var 2 + (-1*(var 0 + (-1*var 3) + var 4)) + (var 1 + (-1*var 3) + var 5 +
        (-1*(var 2 + (-1*var 4) + var 5))))
      0 rfl
  exact e (g (a,b)) (g (a,c)) (g (a,d)) (g (b,c)) (g (b,d)) (g (c,d))

theorem volume_nilpotence (s : Chain (Cell V)) : Vanishes (boundary d2 (boundary d3 s)) := by
  rw [boundary_composition]
  exact boundary_extension tetrahedron_closed s

/-! ### A cone fills a closed chain. Eight faces of an octahedron
are obtained by alternating choices from three opposite vertex pairs. -/

def cone (v : V) (f : Face V) : Chain (Cell V) := basis (v,f)

def fan (v : V) (e : Edge V) : Chain (Face V) := basis (v,e)

theorem cone_identity (v : V) (s : Chain (Face V)) (g : Face V → Int) :
    read g (boundary d3 (boundary (cone v) s)) =
      read g s - read g (boundary (fan v) (boundary d2 s)) := by
  have e (x y z t : Int) : x+ -1*y+(z+ -1*t) = x+ -1*(y+ -1*z+t) :=
    poly_eq_of_norm (values [x, y, z, t])
      (var 0 + (-1*var 1) + (var 2 + (-1*var 3)))
      (var 0 + (-1*(var 1 + (-1*var 2) + var 3))) rfl
  have neg (z : Int) : -z = -1*z := by rw [ineg_mul,ione_mul]
  rw [stokes,stokes,stokes,stokes,Int.sub_eq_add_neg,
    neg, ← read_scaling, ← read_linear]
  exact read_congr (fun (a,b,c) => e (g (a,b,c)) (g (v,b,c)) (g (v,a,c)) (g (v,a,b))) s

theorem closed_cone_boundary (v : V) {s : Chain (Face V)}
    (h : Vanishes (boundary d2 s)) (g : Face V → Int) :
    read g (boundary d3 (boundary (cone v) s)) = read g s := by
  rw [cone_identity,boundary_vanishes h,Int.sub_eq_add_neg]
  exact iadd_zero _

def cap (a c d e f : V) : Chain (Face V) :=
  minus (minus (basis (a,c,e)) (basis (a,c,f)))
    (minus (basis (a,d,e)) (basis (a,d,f)))

def octahedron (a b c d e f : V) :=
  minus (cap a c d e f) (cap b c d e f)

theorem cap_boundary (a c d e f : V) (g : Edge V → Int) :
    read g (boundary d2 (cap a c d e f)) = g (c,e)-g (c,f)-(g (d,e)-g (d,f)) := by
  have eq (x y z t p q r s : Int) :
      (x+ -1*r+p + -1*(y+ -1*s+p)) +
      -1*(z+ -1*r+q + -1*(t+ -1*s+q)) = x-y-(z-t) :=
    poly_eq_of_norm (values [x, r, p, y, s, z, q, t])
      (var 0 + (-1*var 1) + var 2 + (-1*(var 3 + (-1*var 4) + var 2)) + (-1*(var 5 + (-1*var 1) + var 6 +
        (-1*(var 7 + (-1*var 4) + var 6)))))
      (var 0 - var 3 - (var 5 - var 7)) rfl
  exact eq _ _ _ _ (g (a,c)) (g (a,d)) (g (a,e)) (g (a,f))

theorem octahedron_closed (a b c d e f : V) : Vanishes (boundary d2 (octahedron a b c d e f)) := by
  intro g
  unfold octahedron
  rw [boundary_sub,cap_boundary,cap_boundary,isub_self]

theorem octahedron_filling (a b c d e f v : V) (g : Face V → Int) :
    read g (boundary d3 (boundary (cone v) (octahedron a b c d e f))) =
    read g (octahedron a b c d e f) :=
  closed_cone_boundary v (octahedron_closed _ _ _ _ _ _) g

/-! ### A periodic 3 × 3 triangulation

Each square has the same diagonal. The signs below keep the same edge
orientation on opposite sides of each patch, including at the seams.
-/

def patch (a b c d : V) : Chain (Face V) :=
  minus (basis (a,b,c)) (basis (a,d,c))

def strip (a b c d e f : V) :=
  sum (sum (patch a b e d) (patch b c f e)) (patch c a d f)

def torus (a b c d e f g h i : V) :=
  sum (sum (strip a b c d e f) (strip d e f g h i)) (strip g h i a b c)

def perimeter (a b c : V) (q : Edge V → Int) := q (a,b)+q (b,c)+q (c,a)

theorem patch_boundary (a b c d : V) (q : Edge V → Int) :
    read q (boundary d2 (patch a b c d)) =
      q (a,b)-q (d,c)+(q (b,c)-q (a,d)) := by
  have e (w x y z r : Int) :
      x+ -1*r+w + -1*(y+ -1*r+z) = w-y+(x-z) :=
    poly_eq_of_norm (values [x, r, w, y, z])
      (var 0 + (-1*var 1) + var 2 + (-1*(var 3 + (-1*var 1) + var 4)))
      (var 2 - var 3 + (var 0 - var 4)) rfl
  exact e _ _ _ _ (q (a,c))

theorem patch_nilpotence (a b c d : V) :
    Vanishes (boundary d1 (boundary d2 (patch a b c d))) :=
  surface_nilpotence _

theorem boundary_add (d : A → Chain B) (s t : Chain A) (g : B → Int) :
    read g (boundary d (sum s t)) = read g (boundary d s) + read g (boundary d t) := rfl

theorem strip_boundary (a b c d e f : V) (q : Edge V → Int) :
    read q (boundary d2 (strip a b c d e f)) = perimeter a b c q - perimeter d e f q := by
  have eq (x y z p r s u v w : Int) :
      x-p+(v-u)+(y-r+(w-v))+(z-s+(u-w)) = x+y+z-(p+r+s) :=
    poly_eq_of_norm (values [x, p, v, u, y, r, w, z, s])
      (var 0 - var 1 + (var 2 - var 3) + (var 4 - var 5 + (var 6 - var 2)) + (var 7 - var 8 + (var 3 - var
        6)))
      (var 0 + var 4 + var 7 - (var 1 + var 5 + var 8)) rfl
  unfold strip perimeter
  rw [boundary_add,boundary_add,patch_boundary,patch_boundary,patch_boundary]
  exact eq _ _ _ _ _ _ _ _ _

theorem torus_closed (a b c d e f g h i : V) :
    Vanishes (boundary d2 (torus a b c d e f g h i)) := by
  intro q
  unfold torus
  rw [boundary_add,boundary_add,strip_boundary,strip_boundary,strip_boundary]
  have eq (x y z : Int) : x-y+(y-z)+(z-x) = 0 :=
    poly_eq_of_norm (values [x, y, z])
      (var 0 - var 1 + (var 1 - var 2) + (var 2 - var 0))
      0 rfl
  exact eq _ _ _

theorem torus_not_zero : ¬ Vanishes (torus 0 1 2 3 4 5 6 7 (8 : Nat)) := by
  intro h
  have e := h (fun f => if f = (0,1,4) then 1 else 0)
  exact (by decide : (1 : Int) ≠ 0) e

theorem strip_periodic (a b c d e f : V) (q : Edge V → Int)
    (h : perimeter a b c q = perimeter d e f q) :
    read (fun t => read q (d2 t)) (strip a b c d e f) = 0 := by
  rw [← stokes,strip_boundary,h,isub_self]

theorem loop_boundary (a b c : V) (q : V → Int) :
    perimeter a b c (fun t => read q (d1 t)) = 0 := by
  have edge (u v : V) : read q (d1 (u,v)) = q v - q u := read_minus q _ _
  change read q (d1 (a,b)) + read q (d1 (b,c)) + read q (d1 (c,a)) = 0
  rw [edge,edge,edge]
  exact poly_eq_of_norm (values [q a, q b, q c])
    (var 1 - var 0 + (var 2 - var 1) + (var 0 - var 2)) 0 rfl

theorem not_gradient {a b c : V} {q : Edge V → Int} (h : perimeter a b c q ≠ 0) :
    ¬ ∃ f : V → Int, ∀ e, q e = read f (d1 e) := by
  rintro ⟨f,hf⟩
  apply h
  unfold perimeter
  rw [hf,hf,hf]
  exact loop_boundary a b c f

end ExactCert10.Chains

namespace ExactCert10.Morse

open PExpr Arithmetic

/-! ## Rank certificates, Euler–Poincaré and the Morse inequalities

A rank certificate gives the dimensions of the three successive pieces
(boundaries, homology and a complement to cycles) in every degree.
An acyclic matching cancels pairs in adjacent degrees. The needed input
from the matching is the number of such pivots in each differential and
a bound by the corresponding rank.
-/

abbrev Profile := Nat → Nat

def Splits (f b r : Profile) := ∀ i, f i = b i + r i + r (i+1)

def Reduction (f c r t : Profile) := Splits f c t ∧ ∀ i, t i ≤ r i

def alt (f : Profile) : Nat → Int
  | 0 => 0
  | n+1 => Int.ofNat (f n)-alt f n

def euler (f : Profile) (n : Nat) := alternating n * alt f (n+1)

def total (f : Profile) : Nat → Nat
  | 0 => 0
  | n+1 => f n + total f n

variable {f c b r t s : Profile}

theorem rank_weak (h : Splits f b r) (i : Nat) : b i ≤ f i := by
  rw [h]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem rank_lower (h : Splits f b r) (i : Nat) : r i ≤ f i := by
  rw [h]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

theorem rank_upper (h : Splits f b r) (i : Nat) : r (i+1) ≤ f i := by
  rw [h]
  exact Nat.le_add_left _ _

theorem alternating_gap (h : Splits f b r) (h₀ : r 0 = 0) (n : Nat) :
    alt f n = alt b n + Int.ofNat (r n) := by
  induction n with
  | zero => rw [h₀]; rfl
  | succ n ih =>
    have e (x y z a : Int) : x+y+z-(a+y) = x-a+z :=
      poly_eq_of_norm (values [x, y, z, a])
        (var 0 + var 1 + var 2 - (var 3 + var 1))
        (var 0 - var 3 + var 2) rfl
    rw [alt,alt,ih,h]
    exact e (.ofNat (b n)) (.ofNat (r n)) (.ofNat (r (n+1))) _

theorem euler_poincare (h : Splits f b r) (h₀ : r 0 = 0)
    {n : Nat} (hn : r (n+1) = 0) : euler f n = euler b n := by
  unfold euler
  rw [alternating_gap h h₀,hn]
  exact congrArg (alternating n * ·) (iadd_zero _)

theorem strong_inequality (h : Splits c b s) (h₀ : s 0 = 0) (n : Nat) :
    alt b n ≤ alt c n :=
  (izdiff_le_iff_nonneg _ _).2 ⟨s n,alternating_gap h h₀ n⟩

theorem strong_equality (h : Splits c b s) (h₀ : s 0 = 0) (n : Nat) :
    alt c n = alt b n ↔ s n = 0 := by
  rw [alternating_gap h h₀]
  constructor
  · intro g
    exact Int.ofNat.inj (iadd_left_cancel (g.trans (iadd_zero _).symm))
  · intro g
    rw [g]
    exact iadd_zero _

theorem rank_recovered (h : Splits f b r) (e : Splits f b s)
    (hr : r 0 = 0) (hs : s 0 = 0) (n : Nat) : r n = s n :=
  Int.ofNat.inj (iadd_left_cancel ((alternating_gap h hr n).symm.trans (alternating_gap e hs n)))

theorem pair_loss (h : Splits f b r) (n : Nat) :
    total f n + r 0 = total b n + 2*total r n + r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e (x y z p q : Nat) : x+y+z+(p+2*q+y) = x+p+2*(y+q)+z :=
      Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat x, Int.ofNat y, Int.ofNat z, Int.ofNat p, Int.ofNat q])
        (var 0 + var 1 + var 2 + (var 3 + (2*var 4) + var 1))
        (var 0 + var 3 + (2*(var 1 + var 4)) + var 2) rfl
    change f n+total f n+r 0 = b n+total b n+2*(r n+total r n)+r (n+1)
    rw [Nat.add_assoc,ih,h,e]

private theorem sub_exact {a b : Nat} (h : a ≤ b) : a+(b-a) = b := by
  have e (p q : Nat) : p+q-p = q := by
    induction p with
    | zero => rw [Nat.zero_add]; rfl
    | succ p ih =>
      rw [Nat.succ_add,Nat.succ_sub_succ]
      exact ih
  rcases offset h with ⟨k,rfl⟩
  rw [e]

def leftOver (r t : Profile) : Profile := fun i => r i-t i

theorem reduced_rank (h : Reduction f c r t) (i : Nat) :
    r i = t i + leftOver r t i :=
  (sub_exact (h.2 i)).symm

theorem reduced_split (h : Splits f b r) (g : Reduction f c r t) :
    Splits c b (leftOver r t) := by
  intro i
  have e := (g.1 i).symm.trans (h i)
  have perm (a b c d e : Nat) : a+(b+c)+(d+e) = b+d+(a+c+e) :=
    Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat a, Int.ofNat b, Int.ofNat c, Int.ofNat d, Int.ofNat e])
      (var 0 + (var 1 + var 2) + (var 3 + var 4))
      (var 1 + var 3 + (var 0 + var 2 + var 4)) rfl
  rw [reduced_rank g i,reduced_rank g (i+1),perm,
    Nat.add_assoc (c i),Nat.add_comm (c i)] at e
  exact eraseAdd e

theorem cancellation_bound (h : Reduction f c r t) (i : Nat) : c i ≤ f i :=
  rank_weak h.1 i

theorem morse_weak (h : Splits f b r) (g : Reduction f c r t) (i : Nat) :
    b i ≤ c i :=
  rank_weak (reduced_split h g) i

theorem reduced_zero (g : Reduction f c r t) {n : Nat} (hn : r n = 0) :
    leftOver r t n = 0 := by
  have e := (reduced_rank g n).symm.trans hn
  exact Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq e))

theorem morse_strong (h : Splits f b r) (g : Reduction f c r t)
    (h₀ : r 0 = 0) (n : Nat) : alt b n ≤ alt c n :=
  strong_inequality (reduced_split h g) (reduced_zero g h₀) _

theorem morse_euler (h : Splits f b r) (g : Reduction f c r t)
    (h₀ : r 0 = 0) {n : Nat} (hn : r (n+1) = 0) : euler c n = euler b n :=
  euler_poincare (reduced_split h g) (reduced_zero g h₀) (reduced_zero g hn)

theorem morse_gap (h : Splits f b r) (g : Reduction f c r t)
    (h₀ : r 0 = 0) (n : Nat) : alt c n = alt b n ↔ t n = r n := by
  apply Iff.trans (strong_equality (reduced_split h g) (reduced_zero g h₀) n)
  constructor
  · intro e
    have q := reduced_rank g n
    rw [e] at q
    exact q.symm
  · intro e
    exact eraseAdd (a := t n) ((reduced_rank g n).symm.trans e.symm)

theorem morse_total (h : Splits f b r) (g : Reduction f c r t)
    (h₀ : r 0 = 0) {n : Nat} (hn : r n = 0) :
    total c n = total b n + 2*total (leftOver r t) n := by
  have e := pair_loss (reduced_split h g) n
  rw [reduced_zero g h₀,reduced_zero g hn] at e
  exact e

theorem perfect_matching (h : Splits f b r) (g : Reduction f c r r) (i : Nat) :
    c i = b i := by
  have q := reduced_split h g i
  have zero (j : Nat) : leftOver r r j = 0 :=
    eraseAdd (a := r j) (reduced_rank g j).symm
  rw [zero,zero] at q
  exact q

theorem critical_obstruction (h : Splits f b r) (g : Reduction f c r t)
    {i : Nat} (hi : 0 < b i) : 0 < c i :=
  Nat.lt_of_lt_of_le hi (morse_weak h g i)

/-- Ranks of the two boundary maps determine the middle Betti number
on a connected closed triangulated surface. -/
theorem surface_betti (v e f r s b : Nat)
    (h₀ : v = 1+r) (h₁ : e = b+r+s) (h₂ : f = 1+s) :
    b+v+f = e+2 := by
  rw [h₀,h₁,h₂]
  exact Int.ofNat.inj <| poly_eq_of_norm (values [Int.ofNat b, Int.ofNat r, Int.ofNat s])
      (var 0 + (1 + var 1) + (1 + var 2))
      (var 0 + var 1 + var 2 + 2) rfl

end ExactCert10.Morse

namespace ExactCert10.Firing

open PExpr Finite

/-! ## Weighted graph Laplacians and principal divisors

The vertex list is the finite summation domain. Symmetry of the weight
function suffices for degree conservation. Nonnegative weights are
required separately for positivity of the energy.
-/

variable {V : Type}

def Symmetric (w : V → V → Int) := ∀ i j, w i j = w j i

def lap (vs : List V) (w : V → V → Int) (u : V → Int) (i : V) :=
  total vs (fun j => w i j*(u i-u j))

def fire (vs : List V) (w : V → V → Int) (D u : V → Int) (i : V) :=
  D i - lap vs w u i

def work (vs : List V) (w : V → V → Int) (u v : V → Int) :=
  total vs (fun i => total vs (fun j => w i j*(u i-u j)*(v i-v j)))

variable (vs : List V) {w : V → V → Int}

theorem total_sub (f g : V → Int) :
    total vs (fun i => f i-g i) = total vs f - total vs g := by
  have e (x y a b : Int) : x-y+(a-b) = x+a-(y+b) :=
    poly_eq_of_norm (values [x, y, a, b])
      (var 0 - var 1 + (var 2 - var 3))
      (var 0 + var 2 - (var 1 + var 3)) rfl
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    change f i-g i+total vs (fun j => f j-g j) = (f i+total vs f)-(g i+total vs g)
    rw [ih,e]

theorem lap_constant (w : V → V → Int) (a : Int) (i : V) :
    lap vs w (fun _ => a) i = 0 := by
  unfold lap
  change total vs (fun j => w i j*(a-a)) = 0
  rw [isub_self]
  exact (total_congr vs (g := fun _ => 0) (fun j => imul_zero (w i j))).trans (total_zero vs)

theorem lap_shift (w : V → V → Int) (u : V → Int) (t : Int) (i : V) :
    lap vs w (fun j => u j+t) i = lap vs w u i := by
  have e (x y : Int) : x+t-(y+t) = x-y := poly_eq_of_norm (values [x, t, y])
      (var 0 + var 1 - (var 2 + var 1))
      (var 0 - var 2) rfl
  exact total_congr vs (fun j => congrArg (w i j * ·) (e (u i) (u j)))

theorem lap_add (w : V → V → Int) (u v : V → Int) (i : V) :
    lap vs w (fun j => u j+v j) i = lap vs w u i + lap vs w v i := by
  have e (x y z t : Int) : x+y-(z+t) = x-z+(y-t) :=
    poly_eq_of_norm (values [x, y, z, t])
      (var 0 + var 1 - (var 2 + var 3))
      (var 0 - var 2 + (var 1 - var 3)) rfl
  unfold lap
  rw [← total_add]
  apply total_congr
  intro j
  rw [e,imul_add]

theorem lap_homogeneous (w : V → V → Int) (u : V → Int) (t : Int) (i : V) :
    lap vs w (fun j => t*u j) i = t*lap vs w u i := by
  unfold lap
  rw [← total_scale]
  apply total_congr
  intro j
  rw [← imul_sub,← imul_assoc,imul_comm _ t,imul_assoc]

theorem lap_parallel_edges (w z : V → V → Int) (u : V → Int) (i : V) :
    lap vs (fun a b => w a b+z a b) u i = lap vs w u i + lap vs z u i := by
  unfold lap
  rw [← total_add]
  exact total_congr vs (fun _ => iadd_mul _ _ _)

theorem principal_degree (h : Symmetric w) (u : V → Int) : total vs (lap vs w u) = 0 := by
  have e (i : V) :
      lap vs w u i = total vs (fun j => w i j*u i) - total vs (fun j => w j i*u j) := by
    rw [← total_sub]
    apply total_congr
    intro j
    rw [imul_sub,h i j]
  rw [total_congr vs e,total_sub,exchange vs vs (fun i j => w i j*u i),isub_self]

theorem degree_conservation (h : Symmetric w) (D u : V → Int) :
    total vs (fire vs w D u) = total vs D := by
  unfold fire
  rw [total_sub,principal_degree vs h,Int.sub_eq_add_neg]
  exact iadd_zero _

theorem firing_constant (w : V → V → Int) (D : V → Int) (t : Int) (i : V) :
    fire vs w D (fun _ => t) i = D i := by
  unfold fire
  rw [lap_constant,Int.sub_eq_add_neg]
  exact iadd_zero _

theorem firing_composition (w : V → V → Int) (D u v : V → Int) (i : V) :
    fire vs w (fire vs w D u) v i = fire vs w D (fun j => u j+v j) i := by
  have e (x y z : Int) : x-y-z = x-(y+z) := poly_eq_of_norm (values [x, y, z])
      (var 0 - var 1 - var 2)
      (var 0 - (var 1 + var 2)) rfl
  unfold fire
  rw [lap_add,e]

theorem firing_commutes (w : V → V → Int) (D u v : V → Int) (i : V) :
    fire vs w (fire vs w D u) v i = fire vs w (fire vs w D v) u i := by
  have e (x y z : Int) : x-y-z = x-z-y := poly_eq_of_norm (values [x, y, z])
      (var 0 - var 1 - var 2)
      (var 0 - var 2 - var 1) rfl
  exact e _ _ _

theorem firing_inverse (w : V → V → Int) (D u : V → Int) (i : V) :
    fire vs w (fire vs w D u) (fun j => -1*u j) i = D i := by
  have e (x y : Int) : x-y- -1*y = x := poly_eq_of_norm (values [x, y])
      (var 0 - var 1 - (-1*var 1))
      (var 0) rfl
  unfold fire
  rw [lap_homogeneous,e]

theorem work_symmetric (w : V → V → Int) (u v : V → Int) :
    work vs w u v = work vs w v u := by
  unfold work
  apply total_congr
  intro i
  apply total_congr
  intro j
  rw [imul_assoc,imul_comm (u i-u j),imul_assoc]

theorem green_formula (h : Symmetric w) (u v : V → Int) :
    work vs w u v = 2*dot vs v (lap vs w u) := by
  let f := fun i j => v i * (w i j*(u i-u j))
  have e (i j : V) : w i j*(u i-u j)*(v i-v j) = f i j+f j i := by
    unfold f
    rw [h j i]
    have eq (a b c d t : Int) : t*(a-b)*(c-d) = c*(t*(a-b))+d*(t*(b-a)) :=
      poly_eq_of_norm (values [t, a, b, c, d])
        (var 0*(var 1 - var 2)*(var 3 - var 4))
        (var 3*(var 0*(var 1 - var 2)) + (var 4*(var 0*(var 2 - var 1)))) rfl
    exact eq _ _ _ _ _
  have g (i : V) : total vs (f i) = v i*lap vs w u i :=
    total_scale vs (v i) (fun j => w i j*(u i-u j))
  have r (i : V) :
      total vs (fun j => w i j*(u i-u j)*(v i-v j)) =
        total vs (f i)+total vs (fun j => f j i) :=
    (total_congr vs (e i)).trans (total_add vs (f i) (fun j => f j i))
  unfold work dot
  rw [total_congr vs r,total_add,← exchange vs vs f,total_congr vs g,itwo_mul]

theorem lap_self_adjoint (h : Symmetric w) (u v : V → Int) :
    dot vs v (lap vs w u) = dot vs u (lap vs w v) := by
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [← green_formula vs h,← green_formula vs h,work_symmetric]

theorem work_nonnegative (h : ∀ i j, 0 ≤ w i j) (u : V → Int) :
    0 ≤ work vs w u u := by
  unfold work
  rw [← total_zero vs]
  apply total_mono
  intro i
  rw [← total_zero vs]
  apply total_mono
  intro j
  rw [imul_assoc]
  exact imul_nonneg_af (h i j) (isq_nonneg_af _)

theorem harmonic_zero_energy (h : Symmetric w) {u : V → Int}
    (g : ∀ i, lap vs w u i = 0) : work vs w u u = 0 := by
  rw [green_formula vs h]
  unfold dot
  have e (i : V) : u i*lap vs w u i = 0 := by rw [g,imul_zero]
  rw [total_congr vs e,total_zero,imul_zero]

/-! ### Baker–Norine rank on the two-vertex tree

With one edge, subtracting a principal divisor transports any integer
number of chips between its endpoints. Rank is characterized by testing
every effective subtraction of a given degree. The canonical divisor
has coefficient −1 at each endpoint.
-/

abbrev Divisor := Int × Int

def degree (D : Divisor) := D.1 + D.2

def effective (D : Divisor) := 0 ≤ D.1 ∧ 0 ≤ D.2

def transport (D : Divisor) (z : Int) : Divisor := (D.1-z,D.2+z)

def remove (D E : Divisor) : Divisor := (D.1-E.1,D.2-E.2)

def movable (D : Divisor) := ∃ z : Int, effective (transport D z)

def chips (E : Nat × Nat) : Divisor := (.ofNat E.1,.ofNat E.2)

def survives (D : Divisor) (k : Nat) :=
  ∀ E, degree (chips E) = Int.ofNat k → movable (remove D (chips E))

def positivePart (a : Int) := if 0 ≤ a then a else 0

def rank (D : Divisor) := positivePart (degree D+1)-1

theorem transport_degree (D : Divisor) (z : Int) : degree (transport D z) = degree D := by
  rcases D with ⟨x,y⟩
  exact poly_eq_of_norm (values [x, z, y])
      (var 0 - var 1 + (var 2 + var 1))
      (var 0 + var 2) rfl

theorem transport_firing (x y a b : Int) :
    let D := fun i => if i = true then x else y
    let u := fun i => if i = true then a else b
    let f := fire [true,false] (fun _ _ => 1) D u
    (f true,f false) = transport (x,y) (a-b) := by
  have h : x-(1*(a-a)+(1*(a-b)+0)) = x-(a-b) :=
    poly_eq_of_norm (values [x, a, b])
      (var 0 - (1*(var 1 - var 1) + (1*(var 1 - var 2) + 0)))
      (var 0 - (var 1 - var 2)) rfl
  have g : y-(1*(b-a)+(1*(b-b)+0)) = y+(a-b) :=
    poly_eq_of_norm (values [y, b, a])
      (var 0 - (1*(var 1 - var 2) + (1*(var 1 - var 1) + 0)))
      (var 0 + (var 2 - var 1)) rfl
  exact Prod.ext h g

theorem transport_class (D E : Divisor) :
    (∃ z, transport D z = E) ↔ degree D = degree E := by
  constructor
  · rintro ⟨z,rfl⟩
    exact (transport_degree _ _).symm
  · rcases D with ⟨x,y⟩
    rcases E with ⟨u,v⟩
    intro e
    change x+y = u+v at e
    have h : x-(x-u) = u := poly_eq_of_norm (values [x, u])
        (var 0 - (var 0 - var 1))
        (var 1) rfl
    have g : y+(x-u) = v := by
      have a : y+(x-u) = x+y-u := poly_eq_of_norm (values [y, x, u])
          (var 0 + (var 1 - var 2))
          (var 1 + var 0 - var 2) rfl
      rw [a,e]
      exact poly_eq_of_norm (values [u, v])
          (var 0 + var 1 - var 0)
          (var 1) rfl
    exact ⟨x-u,Prod.ext h g⟩

theorem removal_degree (D E : Divisor) : degree (remove D E) = degree D - degree E := by
  rcases D with ⟨x,y⟩
  rcases E with ⟨u,v⟩
  exact poly_eq_of_norm (values [x, u, y, v])
      (var 0 - var 1 + (var 2 - var 3))
      (var 0 + var 2 - (var 1 + var 3)) rfl

theorem movable_degree (D : Divisor) : movable D ↔ 0 ≤ degree D := by
  constructor
  · rintro ⟨z,h,g⟩
    rw [← transport_degree D z]
    exact ile_add_nonneg h g
  · intro h
    rcases (transport_class D (degree D,0)).2 (iadd_zero _).symm with ⟨z,e⟩
    exact ⟨z,by rw [e]; exact ⟨h,ile_refl_af _⟩⟩

theorem subtraction_test (D : Divisor) (k : Nat) :
    survives D k ↔ Int.ofNat k ≤ degree D := by
  constructor
  · intro h
    have e := (movable_degree _).1
      (h (k,0) (iadd_zero _))
    rw [removal_degree,show degree (chips (k,0)) = Int.ofNat k from iadd_zero _] at e
    exact ile_of_sub_nonneg e
  · intro h E g
    apply (movable_degree _).2
    rw [removal_degree,g]
    exact isub_nonneg_of_le h

private theorem positivePart_neg {x : Int} (h : x ≤ 0) : positivePart x = 0 := by
  unfold positivePart
  split
  · exact ile_antisymm h (by assumption)
  · rfl

theorem positive_part_difference (x : Int) : positivePart x - positivePart (-x) = x := by
  cases ile_total 0 x with
  | inl h =>
    have e : -x ≤ 0 := by
      apply ile_of_sub_nonneg
      rw [Int.sub_eq_add_neg,ineg_neg,izero_add]
      exact h
    rw [positivePart_neg e,show positivePart x = x from ite_eq_left h,Int.sub_eq_add_neg]
    exact iadd_zero _
  | inr h =>
    have e := isub_nonneg_of_le h
    rw [Int.sub_eq_add_neg,izero_add] at e
    rw [positivePart_neg h,show positivePart (-x) = -x from ite_eq_left e,
      Int.sub_eq_add_neg,ineg_neg,izero_add]

theorem rank_test (D : Divisor) (k : Nat) : survives D k ↔ Int.ofNat k ≤ rank D := by
  apply Iff.trans (subtraction_test D k)
  unfold rank
  cases ile_total 0 (degree D+1) with
  | inl h =>
    rw [show positivePart (degree D+1) = degree D+1 from ite_eq_left h,
      Int.sub_eq_add_neg,iadd_assoc,iadd_neg_right,iadd_zero]
  | inr h =>
    rw [positivePart_neg h]
    have e := ile_nonneg_ofNat k
    have g : ¬ (1 : Int) ≤ 0 := fun t => exclude_le (by decide) t
    constructor
    · intro q
      have f := iadd_le_iadd_af (ile_trans_af e q) (ile_refl_af 1)
      rw [izero_add] at f
      exact False.elim (g (ile_trans_af f h))
    · intro q
      have f := iadd_le_iadd_af (ile_trans_af e q) (ile_refl_af 1)
      rw [izero_add] at f
      exact False.elim (g f)

theorem tree_riemann_roch (D : Divisor) :
    rank D - rank (remove (-1,-1) D) = degree D+1 := by
  have e : degree (remove (-1,-1) D)+1 = -(degree D+1) := by
    rw [removal_degree]
    have eq (x : Int) : -1 + -1 - x + 1 = -(x+1) :=
      poly_eq_of_norm (values [x])
        (-1 + (-1) - var 0 + 1)
        (-(var 0 + 1)) rfl
    exact eq _
  have f (x y : Int) : x-1-(y-1) = x-y :=
    poly_eq_of_norm (values [x, y])
      (var 0 - 1 - (var 1 - 1))
      (var 0 - var 1) rfl
  unfold rank
  rw [e,f,positive_part_difference]

end ExactCert10.Firing
