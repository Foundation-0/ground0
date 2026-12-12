-- SPDX-License-Identifier: Apache-2.0
import ArakawaCoriolisFluidCore

/-!
# Fourier analysis on binary cubes

The first bit selects a half of a table. Summing, translating and taking
a Walsh transform recurse on that bit, including the one-point cube.
A Boolean table is represented by its signs. The transform is unnormalised.
-/

namespace ExactCert5.BooleanFourier
open PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def Cube : Nat → Type := Nat.rec Unit (fun _ I => Bool × I)
abbrev Table (n : Nat) := Cube n → Int
def size (n : Nat) := Int.ofNat (2^n)

variable {n m : Nat}

def slice (f : Table (n+1)) (b : Bool) : Table n := fun x => f (b,x)

def sum : {n : Nat} → Table n → Int :=
  @Nat.rec (fun k => Table k → Int) (fun f => f ())
    (fun _ s f => s (slice f false) + s (slice f true))

theorem size_double (n : Nat) : size (n+1) = 2 * size n := imul_comm (size n) 2

theorem size_nonzero (n : Nat) : size n ≠ 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [size_double]
    intro h
    exact ih (imul_cancel_ne_zero_af (by decide : (2:Int) ≠ 0) (h.trans (imul_zero 2).symm))

theorem size_nonneg (n : Nat) : 0 ≤ size n := ile_nonneg_ofNat _

theorem size_add (m n : Nat) : size (m+n) = size m * size n := by
  induction n with
  | zero => exact (imul_one _).symm
  | succ n ih =>
    rw [Nat.add_succ, size_double, ih, size_double, ← imul_assoc, imul_comm 2, imul_assoc]

theorem sum_halves (f : Table (n+1)) :
    sum f = sum (slice f false) + sum (slice f true) := rfl

theorem sum_congr {f g : Table n} (h : ∀ i, f i = g i) : sum f = sum g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    rw [sum_halves, sum_halves g,
      ih (f := slice f false) (g := slice g false) (fun i => h (false,i)),
      ih (f := slice f true) (g := slice g true) (fun i => h (true,i))]

theorem sum_add (f g : Table n) : sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_halves, sum_halves f, sum_halves g, iadd_four_swap (sum (slice f false))]
    exact congr (congrArg (· + ·) (ih (slice f false) (slice g false)))
      (ih (slice f true) (slice g true))

theorem sum_scale (s : Int) (f : Table n) :
    sum (fun i => s * f i) = s * sum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_halves, sum_halves f, imul_add]
    exact congr (congrArg (· + ·) (ih (slice f false))) (ih (slice f true))

theorem sum_right (s : Int) (f : Table n) :
    sum (fun i => f i * s) = sum f * s := by
  rw [imul_comm, ← sum_scale]
  exact sum_congr (fun _ => imul_comm _ _)

theorem sum_neg (f : Table n) : sum (fun i => -f i) = -sum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_halves, sum_halves f, ineg_add]
    exact congr (congrArg (· + ·) (ih (slice f false))) (ih (slice f true))

theorem sum_sub (f g : Table n) : sum (fun i => f i - g i) = sum f - sum g :=
  (sum_add f (fun i => -g i)).trans (congrArg (sum f + ·) (sum_neg g))

theorem sum_constant (c : Int) : sum (n := n) (fun _ => c) = size n * c := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [size_double, imul_assoc, itwo_mul, ← ih]
    rfl

theorem sum_zero : sum (n := n) (fun _ => 0) = 0 :=
  (sum_constant _).trans (imul_zero _)

theorem sum_commute (f : Cube m → Cube n → Int) :
    sum (fun i => sum (f i)) = sum (fun j => sum (fun i => f i j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_halves]
    exact (congr (congrArg (· + ·) (ih (fun i => f (false,i)))) (ih (fun i => f (true,i)))).trans
      (sum_add (fun j => sum (fun i => f (false,i) j))
        (fun j => sum (fun i => f (true,i) j))).symm

theorem sum_mono {f g : Table n} (h : ∀ i, f i ≤ g i) : sum f ≤ sum g := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact iadd_le_iadd_af
      (ih (f := slice f false) (g := slice g false) (fun i => h (false,i)))
      (ih (f := slice f true) (g := slice g true) (fun i => h (true,i)))

theorem sum_nonneg {f : Table n} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f :=
  (sum_zero (n := n)) ▸ sum_mono (f := fun _ => 0) h

theorem term_le_sum {f : Table n} (h : ∀ i, 0 ≤ f i) (x : Cube n) : f x ≤ sum f := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    obtain ⟨b,x⟩ := x
    have l (i : Cube n) := h (false,i)
    have r (i : Cube n) := h (true,i)
    cases b
    · have t := iadd_le_iadd_af (ih (f := slice f false) l x) (sum_nonneg (f := slice f true) r)
      rw [iadd_zero] at t
      exact t
    · have t := iadd_le_iadd_af (sum_nonneg (f := slice f false) l) (ih (f := slice f true) r x)
      rw [izero_add] at t
      exact t

theorem sum_rigid {f g : Table n} (h : ∀ i, f i ≤ g i) (e : sum f = sum g)
    (x : Cube n) : f x = g x := by
  have t := term_le_sum (f := fun i => g i - f i) (fun i => isub_nonneg_of_le (h i)) x
  rw [sum_sub, e, isub_self] at t
  exact (isub_eq_zero_iff.mp (ile_antisymm t (isub_nonneg_of_le (h x)))).symm

/-! ## Translations and characters of the binary group -/

def origin (n : Nat) : Cube n := Nat.rec (motive := Cube) () (fun _ z => (false,z)) n

def shift : {n : Nat} → Cube n → Cube n → Cube n :=
  @Nat.rec (fun k => Cube k → Cube k → Cube k) (fun _ _ => ())
    (fun _ tr a x => (a.1 ^^ x.1, tr a.2 x.2))

theorem shift_comm (a b : Cube n) : shift a b = shift b a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := congr (congrArg (@Prod.mk Bool (Cube n)) (Bool.xor_comm a.1 b.1)) (ih a.2 b.2)
    exact e

theorem shift_zero (a : Cube n) : shift (origin n) a = a := by
  induction n with
  | zero => rfl
  | succ n ih => exact congr (congrArg (@Prod.mk Bool (Cube n)) (Bool.false_xor a.1)) (ih a.2)

theorem shift_self (a : Cube n) : shift a a = origin n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congr (congrArg (@Prod.mk Bool (Cube n)) (Bool.xor_self a.1)) (ih a.2)

theorem shift_assoc (a b x : Cube n) :
    shift a (shift b x) = shift (shift a b) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := congr (congrArg (@Prod.mk Bool (Cube n)) (Bool.xor_assoc a.1 b.1 x.1).symm) (ih a.2 b.2 x.2)
    exact e

theorem shift_involutive (a x : Cube n) : shift a (shift a x) = x := by
  rw [shift_assoc, shift_self, shift_zero]

theorem shift_injective {a x y : Cube n} (h : shift a x = shift a y) : x = y := by
  have e := congrArg (shift a) h
  rw [shift_involutive, shift_involutive] at e
  exact e

theorem shift_eq_zero {a b : Cube n} : shift a b = origin n ↔ a = b := by
  constructor
  · intro h
    exact shift_injective ((shift_self a).trans h.symm)
  · intro h
    rw [h, shift_self]

def translate (a : Cube n) (f : Table n) : Table n := fun x => f (shift a x)

theorem sum_translate (a : Cube n) (f : Table n) : sum (translate a f) = sum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    cases b
    · have e := congr (congrArg (· + ·) (ih a (slice f false))) (ih a (slice f true))
      exact e
    · exact (congr (congrArg (· + ·) (ih a (slice f true))) (ih a (slice f false))).trans
        (iadd_comm _ _)

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_product (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> rfl

theorem sign_square (b : Bool) : sign b * sign b = 1 := by cases b <;> rfl

theorem sign_complement (b : Bool) : sign (!b) = -sign b := by cases b <;> rfl

def Signs (f : Table n) := ∀ x, f x * f x = 1
def encode (f : Cube n → Bool) : Table n := fun x => sign (f x)

theorem encode_signs (f : Cube n → Bool) : Signs (encode f) := fun _ => sign_square _

theorem signs_product {f g : Table n} (hf : Signs f) (hg : Signs g) :
    Signs (fun x => f x * g x) := by
  intro x
  rw [imul_four_swap, hf, hg, imul_one]

def chi : {n : Nat} → Cube n → Table n :=
  @Nat.rec (fun k => Cube k → Table k) (fun _ _ => 1)
    (fun _ c a x => sign (a.1 && x.1) * c a.2 x.2)

theorem chi_symm (a x : Cube n) : chi a x = chi x a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := congr (congrArg (· * ·) (congrArg sign (Bool.and_comm a.1 x.1))) (ih a.2 x.2)
    exact e

theorem chi_zero (x : Cube n) : chi (origin n) x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (ione_mul _).trans (ih x.2)

theorem chi_origin (a : Cube n) : chi a (origin n) = 1 := (chi_symm _ _).trans (chi_zero _)

theorem chi_translate (a b x : Cube n) : chi a (shift b x) = chi a b * chi a x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d (u v w : Bool) : (u && (v ^^ w)) = ((u && v) ^^ (u && w)) := by
      cases u <;> rfl
    exact (congr (congrArg (· * ·) ((congrArg sign (d a.1 b.1 x.1)).trans (sign_product _ _)))
      (ih a.2 b.2 x.2)).trans (imul_four_swap _ _ _ _)

theorem chi_modulate (a b x : Cube n) : chi (shift a b) x = chi a x * chi b x := by
  rw [chi_symm, chi_translate, chi_symm x a, chi_symm x b]

theorem chi_signs (a : Cube n) : Signs (chi a) := by
  intro x
  rw [← chi_translate, shift_self, chi_origin]

theorem chi_lower (b : Bool) (a x : Cube n) :
    chi (n := n+1) (b,a) (false,x) = chi a x := by
  cases b <;> exact ione_mul _

theorem chi_upper (b : Bool) (a x : Cube n) :
    chi (n := n+1) (b,a) (true,x) = sign b * chi a x := by
  cases b <;> rfl

/-! ## Walsh matrix and recursive butterfly -/

def walsh (f : Table n) : Table n := fun a => sum (fun x => chi a x * f x)
def inner (f g : Table n) := sum (fun x => f x * g x)
def power (f : Table n) := inner f f

theorem inner_symm (f g : Table n) : inner f g = inner g f :=
  sum_congr (fun _ => imul_comm _ _)

theorem power_nonneg (f : Table n) : 0 ≤ power f :=
  sum_nonneg (fun _ => isq_nonneg_af _)

theorem power_signs {f : Table n} (h : Signs f) : power f = size n :=
  (sum_congr h).trans ((sum_constant _).trans (imul_one _))

theorem walsh_congr {f g : Table n} (h : ∀ i, f i = g i) (a : Cube n) :
    walsh f a = walsh g a := sum_congr (fun i => congrArg (chi a i * ·) (h i))

theorem walsh_dc (f : Table n) : walsh f (origin n) = sum f := by
  apply sum_congr
  intro i
  rw [chi_zero, ione_mul]

theorem walsh_add (f g : Table n) (a : Cube n) :
    walsh (fun x => f x + g x) a = walsh f a + walsh g a := by
  unfold walsh
  rw [← sum_add]
  exact sum_congr (fun _ => imul_add _ _ _)

theorem walsh_sub (f g : Table n) (a : Cube n) :
    walsh (fun x => f x - g x) a = walsh f a - walsh g a := by
  unfold walsh
  rw [← sum_sub]
  exact sum_congr (fun _ => imul_sub _ _ _)

theorem walsh_neg (f : Table n) (a : Cube n) :
    walsh (fun x => -f x) a = -walsh f a := by
  unfold walsh
  rw [← sum_neg]
  exact sum_congr (fun _ => imul_neg _ _)

theorem walsh_scale (s : Int) (f : Table n) (a : Cube n) :
    walsh (fun x => s * f x) a = s * walsh f a := by
  unfold walsh
  rw [← sum_scale]
  apply sum_congr
  intro i
  rw [← imul_assoc, imul_comm _ s, imul_assoc]

theorem walsh_self_adjoint (f g : Table n) :
    inner (walsh f) g = inner f (walsh g) := by
  unfold inner walsh
  have t (a : Cube n) :
      sum (fun x => chi a x * f x) * g a = sum (fun x => f x * (chi x a * g a)) := by
    rw [← sum_right]
    apply sum_congr
    intro x
    rw [chi_symm, imul_comm _ (f x), imul_assoc]
  rw [sum_congr t, sum_commute]
  exact sum_congr (fun _ => sum_scale _ _)

theorem butterfly (f : Table (n+1)) (b : Bool) (a : Cube n) :
    walsh f (b,a) = walsh (slice f false) a + sign b * walsh (slice f true) a := by
  unfold walsh
  rw [sum_halves, ← sum_scale]
  apply congr
  · apply congrArg (fun a b : Int => a + b)
    apply sum_congr
    intro i
    dsimp only [slice]
    erw [chi_lower]
  · apply sum_congr
    intro i
    dsimp only [slice]
    erw [chi_upper, imul_assoc]

theorem butterfly_sum (f : Table (n+1)) (a : Cube n) :
    walsh f (false,a) = walsh (slice f false) a + walsh (slice f true) a := by
  rw [butterfly, show sign false = 1 from rfl, ione_mul]

theorem butterfly_difference (f : Table (n+1)) (a : Cube n) :
    walsh f (true,a) = walsh (slice f false) a - walsh (slice f true) a := by
  rw [butterfly, show sign true = -1 from rfl, ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem butterfly_recover_left (f : Table (n+1)) (a : Cube n) :
    walsh f (false,a) + walsh f (true,a) = 2 * walsh (slice f false) a := by
  rw [butterfly_sum, butterfly_difference, Int.sub_eq_add_neg, iadd_four_swap,
    iadd_neg_right, iadd_zero, itwo_mul]

theorem butterfly_recover_right (f : Table (n+1)) (a : Cube n) :
    walsh f (false,a) - walsh f (true,a) = 2 * walsh (slice f true) a := by
  rw [butterfly_sum, butterfly_difference, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
    ineg_add, ineg_neg, iadd_four_swap, iadd_neg_right, izero_add, itwo_mul]

theorem walsh_involution (f : Table n) (a : Cube n) :
    walsh (walsh f) a = size n * f a := by
  induction n with
  | zero =>
    change 1 * (1 * f ()) = 1 * f ()
    rw [ione_mul]
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    cases b
    · erw [butterfly_sum, ← walsh_add, walsh_congr (butterfly_recover_left f), walsh_scale,
        ih, size_double, imul_assoc]
      rfl
    · erw [butterfly_difference, ← walsh_sub, walsh_congr (butterfly_recover_right f), walsh_scale,
        ih, size_double, imul_assoc]
      rfl

theorem walsh_injective {f g : Table n} (h : ∀ a, walsh f a = walsh g a)
    (x : Cube n) : f x = g x := by
  have e := walsh_congr h x
  rw [walsh_involution, walsh_involution] at e
  exact imul_cancel_ne_zero_af (size_nonzero _) e

theorem walsh_sum (f : Table n) : sum (walsh f) = size n * f (origin n) := by
  rw [← walsh_dc, walsh_involution]

theorem plancherel (f g : Table n) : inner (walsh f) (walsh g) = size n * inner f g := by
  rw [walsh_self_adjoint]
  unfold inner
  rw [← sum_scale]
  apply sum_congr
  intro i
  rw [walsh_involution, ← imul_assoc, imul_comm _ (size n), imul_assoc]

theorem parseval (f : Table n) : power (walsh f) = size n * power f := plancherel f f

theorem parseval_signs {f : Table n} (h : Signs f) :
    power (walsh f) = size n * size n := by rw [parseval, power_signs h]

theorem parseval_boolean (f : Cube n → Bool) :
    power (walsh (encode f)) = Int.ofNat (2^(2*n)) := by
  rw [parseval_signs (encode_signs f), ← size_add, Nat.two_mul]
  rfl

theorem walsh_translate (f : Table n) (b a : Cube n) :
    walsh (translate b f) a = chi a b * walsh f a := by
  unfold walsh
  rw [← sum_translate b, ← sum_scale]
  apply sum_congr
  intro x
  dsimp only [translate]
  rw [shift_involutive, chi_translate, imul_assoc]

theorem walsh_modulate (f : Table n) (b a : Cube n) :
    walsh (fun x => chi b x * f x) a = walsh f (shift a b) := by
  apply sum_congr
  intro x
  rw [chi_modulate, imul_assoc]

theorem walsh_translate_square (f : Table n) (b a : Cube n) :
    walsh (translate b f) a * walsh (translate b f) a = walsh f a * walsh f a := by
  rw [walsh_translate, imul_four_swap, chi_signs, ione_mul]

/-! ## Orthogonality, convolution and autocorrelation -/

theorem sum_character_zero : sum (chi (origin n)) = size n :=
  (sum_congr chi_zero).trans ((sum_constant _).trans (imul_one _))

theorem sum_character_off {a : Cube n} (h : a ≠ origin n) : sum (chi a) = 0 := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    obtain ⟨b,a⟩ := a
    have e : sum (chi (n := n+1) (b,a)) = sum (chi (n := n) a) + sign b * sum (chi a) := by
      rw [sum_halves, ← sum_scale]
      exact congr (congrArg (· + ·) (sum_congr (chi_lower b a))) (sum_congr (chi_upper b a))
    rw [e]
    cases b
    · have hn : a ≠ origin n := fun he => h (congrArg (Prod.mk false) he)
      erw [ih hn, imul_zero, iadd_zero]
    · rw [show sign true = -1 from rfl, ineg_mul, ione_mul, iadd_neg_right]

theorem walsh_character (a b : Cube n) : walsh (chi a) b = sum (chi (shift b a)) :=
  sum_congr (fun i => (chi_modulate b a i).symm)

theorem walsh_character_diagonal (a : Cube n) : walsh (chi a) a = size n := by
  rw [walsh_character, shift_self, sum_character_zero]

theorem walsh_character_off {a b : Cube n} (h : a ≠ b) : walsh (chi a) b = 0 := by
  rw [walsh_character]
  exact sum_character_off (fun e => h (shift_eq_zero.mp e).symm)

theorem walsh_constant_off {a : Cube n} (h : a ≠ origin n) (c : Int) :
    walsh (fun _ => c) a = 0 := by
  unfold walsh
  rw [sum_right, sum_character_off h, izero_mul]

theorem walsh_constant_dc (c : Int) :
    walsh (fun _ => c) (origin n) = size n * c := (walsh_dc _).trans (sum_constant _)

def conv (f g : Table n) : Table n := fun b => sum (fun x => f x * g (shift x b))
def auto (f : Table n) := conv f f

theorem walsh_conv (f g : Table n) (a : Cube n) :
    walsh (conv f g) a = walsh f a * walsh g a := by
  unfold walsh conv
  have t (b : Cube n) := (sum_scale (chi a b) (fun x => f x * g (shift x b))).symm
  rw [sum_congr t, sum_commute, ← sum_right]
  apply sum_congr
  intro x
  have e := walsh_translate g x a
  unfold walsh translate at e
  rw [imul_comm _ (f x), imul_assoc, ← e, ← sum_scale]
  apply sum_congr
  intro b
  rw [← imul_assoc, imul_comm _ (f x), imul_assoc]

theorem wiener_khinchin (f : Table n) (a : Cube n) :
    walsh (auto f) a = walsh f a * walsh f a := walsh_conv f f a

theorem conv_symm (f g : Table n) (x : Cube n) : conv f g x = conv g f x := by
  apply walsh_injective _ x
  intro a
  rw [walsh_conv, walsh_conv, imul_comm]

theorem conv_assoc (f g h : Table n) (x : Cube n) :
    conv (conv f g) h x = conv f (conv g h) x := by
  apply walsh_injective _ x
  intro a
  rw [walsh_conv, walsh_conv, walsh_conv, walsh_conv, imul_assoc]

theorem conv_add (f g h : Table n) (x : Cube n) :
    conv f (fun i => g i + h i) x = conv f g x + conv f h x := by
  unfold conv
  rw [← sum_add]
  exact sum_congr (fun _ => imul_add _ _ _)

theorem conv_mass (f g : Table n) : sum (conv f g) = sum f * sum g := by
  rw [← walsh_dc, walsh_conv, walsh_dc, walsh_dc]

theorem conv_origin (f g : Table n) : conv f g (origin n) = inner f g := by
  apply sum_congr
  intro x
  rw [shift_comm, shift_zero]

theorem conv_spectral (f g : Table n) (x : Cube n) :
    walsh (fun a => walsh f a * walsh g a) x = size n * conv f g x := by
  rw [← walsh_involution]
  exact walsh_congr (fun i => (walsh_conv f g i).symm) _

theorem walsh_pointwise (f g : Table n) (a : Cube n) :
    conv (walsh f) (walsh g) a = size n * walsh (fun x => f x * g x) a := by
  apply walsh_injective (g := fun i => size n * walsh (fun x => f x * g x) i) _ a
  intro x
  rw [walsh_conv, walsh_involution, walsh_involution, walsh_scale, walsh_involution,
    imul_four_swap, imul_assoc]

theorem autocorrelation_dc (f : Table n) : sum (auto f) = sum f * sum f := conv_mass f f

theorem autocorrelation_origin (f : Table n) : auto f (origin n) = power f := conv_origin f f

theorem autocorrelation_boolean {f : Table n} (h : Signs f) :
    auto f (origin n) = size n := (autocorrelation_origin _).trans (power_signs h)

theorem autocorrelation_translate (f : Table n) (b x : Cube n) :
    auto (translate b f) x = auto f x := by
  apply walsh_injective _ x
  intro i
  rw [wiener_khinchin, wiener_khinchin, walsh_translate_square]

theorem autocorrelation_modulate (f : Table n) (b x : Cube n) :
    auto (fun i => chi b i * f i) x = chi b x * auto f x := by
  apply walsh_injective (g := fun i => chi b i * auto f i) _ x
  intro i
  rw [wiener_khinchin, walsh_modulate, walsh_modulate, wiener_khinchin]

theorem autocorrelation_inverse (f : Table n) (x : Cube n) :
    walsh (fun a => walsh f a * walsh f a) x = size n * auto f x := conv_spectral f f x

theorem autocorrelation_fourth_moment (f : Table n) :
    power (fun a => walsh f a * walsh f a) = size n * power (auto f) := by
  rw [← parseval]
  apply sum_congr
  intro x
  rw [wiener_khinchin]

def derivative (f : Table n) (a : Cube n) : Table n := fun x => f x * f (shift a x)

theorem derivative_signs {f : Table n} (h : Signs f) (a : Cube n) :
    Signs (derivative f a) := signs_product h (fun _ => h _)

theorem derivative_translate (f : Table n) (a x : Cube n) :
    derivative f a (shift a x) = derivative f a x := by
  unfold derivative
  rw [shift_involutive, imul_comm]

theorem derivative_mass (f : Table n) (a : Cube n) : sum (derivative f a) = auto f a := by
  apply sum_congr
  intro x
  rw [derivative, shift_comm a x]

/-! ## Dirichlet energy and total influence

For signs, `roughness` counts each directed sign change with weight four.
The total influence is therefore `roughness / (4N)`, and the variance is
`dispersion / N²` for `N = size n`. All formulas keep these factors.
-/

def roughness : {n : Nat} → Table n → Int :=
  @Nat.rec (fun k => Table k → Int) (fun _ => 0)
    (fun _ r f => r (slice f false) + r (slice f true) +
      2 * power (fun i => slice f false i - slice f true i))

def weight : (n : Nat) → Table n :=
  Nat.rec (motive := Table) (fun _ => 0)
    (fun _ w x => w x.2 + if x.1 then 1 else 0)

def moment (f : Table n) := sum (fun i => weight n i * (f i * f i))

def dispersion (f : Table n) := size n * power f - sum f * sum f

theorem power_congr {f g : Table n} (h : ∀ i, f i = g i) : power f = power g :=
  sum_congr (fun i => congr (congrArg (· * ·) (h i)) (h i))

theorem power_split (f : Table (n+1)) :
    power f = power (slice f false) + power (slice f true) := rfl

theorem power_translate (a : Cube n) (f : Table n) : power (translate a f) = power f :=
  sum_translate a (fun i => f i * f i)

theorem power_constant (c : Int) :
    power (n := n) (fun _ => c) = size n * (c * c) := sum_constant _

theorem power_at_most (f : Table n) (a : Cube n) : f a * f a ≤ power f :=
  term_le_sum (f := fun i => f i * f i) (fun _ => isq_nonneg_af _) a

theorem dispersion_nonneg (f : Table n) : 0 ≤ dispersion f := by
  apply isub_nonneg_of_le
  have t := power_at_most (walsh f) (origin n)
  rw [walsh_dc, parseval] at t
  exact t

theorem dispersion_signs {f : Table n} (h : Signs f) :
    dispersion f = size n * size n - sum f * sum f := by
  rw [dispersion, power_signs h]

theorem dispersion_translate (f : Table n) (a : Cube n) :
    dispersion (translate a f) = dispersion f := by
  unfold dispersion
  rw [power_translate, sum_translate]

theorem weight_nonneg (x : Cube n) : 0 ≤ weight n x := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    apply ile_add_nonneg (ih x.2)
    cases x.1 <;> decide

theorem weight_zero (n : Nat) : weight n (origin n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (iadd_zero _).trans ih

theorem moment_nonneg (f : Table n) : 0 ≤ moment f :=
  sum_nonneg (fun i => imul_nonneg_af (weight_nonneg i) (isq_nonneg_af _))

theorem moment_congr {f g : Table n} (h : ∀ i, f i = g i) : moment f = moment g :=
  sum_congr (fun i => congrArg (fun a => weight n i * (a * a)) (h i))

theorem moment_split (f : Table (n+1)) :
    moment f = moment (slice f false) + (moment (slice f true) + power (slice f true)) := by
  unfold moment power inner
  rw [← sum_add, sum_halves]
  apply congr
  · apply congrArg (fun a b : Int => a+b)
    apply sum_congr
    intro i
    change (weight n i + 0) * _ = _
    rw [iadd_zero]
    rfl
  · apply sum_congr
    intro i
    change (weight n i + 1) * _ = _
    rw [iadd_mul, ione_mul]
    rfl

theorem moment_parallelogram (f g : Table n) :
    moment (fun i => f i + g i) + moment (fun i => f i - g i) =
      2 * (moment f + moment g) := by
  unfold moment
  rw [← sum_add, ← sum_add, ← sum_scale]
  apply sum_congr
  intro i
  exact poly_eq_of_norm (values [weight n i, f i, g i])
    (var 0*((var 1+var 2)*(var 1+var 2)) + var 0*((var 1-var 2)*(var 1-var 2)))
    (2*(var 0*(var 1*var 1)+var 0*(var 2*var 2))) rfl

theorem moment_bound (f : Table n) : power f ≤ moment f + f (origin n) * f (origin n) := by
  induction n with
  | zero =>
    change f () * f () ≤ 0 * _ + f () * f ()
    rw [izero_mul, izero_add]
    exact ile_refl_af _
  | succ n ih =>
    have h := iadd_le_iadd_af (ih (slice f false))
      (iadd_le_iadd_af (moment_nonneg (slice f true)) (ile_refl_af (power (slice f true))))
    rw [izero_add, iadd_assoc, iadd_comm (slice f false _ * _), ← iadd_assoc] at h
    rw [moment_split]
    exact h

theorem roughness_rec (f : Table (n+1)) :
    roughness f = roughness (slice f false) + roughness (slice f true) +
      2 * power (fun i => slice f false i - slice f true i) := rfl

theorem roughness_nonneg (f : Table n) : 0 ≤ roughness f := by
  induction n with
  | zero => exact ile_refl_af _
  | succ n ih =>
    rw [roughness_rec]
    exact ile_add_nonneg (ile_add_nonneg (ih _) (ih _))
      (imul_nonneg_af (by decide) (power_nonneg _))

theorem roughness_constant (c : Int) : roughness (n := n) (fun _ => c) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change roughness (n := n) (fun _ => c) + roughness (n := n) (fun _ => c) +
      2 * power (n := n) (fun _ => c-c) = 0
    rw [ih, isub_self, power_constant, imul_zero, imul_zero, imul_zero, iadd_zero, iadd_zero]

theorem spectral_split (f : Table (n+1)) :
    moment (walsh f) = 2 * (moment (walsh (slice f false)) + moment (walsh (slice f true))) +
      size n * power (fun i => slice f false i - slice f true i) := by
  have l (a : Cube n) : slice (walsh f) false a =
      walsh (slice f false) a + walsh (slice f true) a := butterfly_sum f a
  have r (a : Cube n) : slice (walsh f) true a =
      walsh (slice f false) a - walsh (slice f true) a := butterfly_difference f a
  rw [moment_split, ← iadd_assoc, moment_congr l, moment_congr r, moment_parallelogram,
    ← parseval, power_congr r]
  exact congrArg (_ + ·) (power_congr (fun i => (walsh_sub _ _ i).symm))

theorem influence_spectral (f : Table n) :
    size n * roughness f = 4 * moment (walsh f) := by
  induction n with
  | zero =>
    change 1 * 0 = 4 * (0 * _)
    rw [izero_mul, imul_zero, imul_zero]
  | succ n ih =>
    rw [spectral_split, roughness_rec, size_double, imul_assoc,
      imul_add (size n), imul_add (size n), ih, ih]
    exact poly_eq_of_norm (values [moment (walsh (slice f false)), moment (walsh (slice f true)),
        size n, power (fun i => slice f false i - slice f true i)])
      (2 * (4*var 0 + 4*var 1 + var 2 * (2*var 3)))
      (4 * (2*(var 0+var 1) + var 2*var 3)) rfl

theorem poincare (f : Table n) :
    4 * dispersion f ≤ size n * roughness f := by
  have h := moment_bound (walsh f)
  rw [parseval, walsh_dc] at h
  have t := iadd_le_iadd_af h (ile_refl_af (-(sum f * sum f)))
  rw [iadd_assoc, iadd_neg_right, iadd_zero] at t
  rw [influence_spectral]
  exact imul_le_left (by decide) t

theorem boolean_poincare (f : Cube n → Bool) :
    4 * (size n * size n - sum (encode f) * sum (encode f)) ≤
      size n * roughness (encode f) := by
  rw [← dispersion_signs (encode_signs f)]
  exact poincare _

def Balanced (f : Table n) := sum f = 0

theorem balanced_iff_zero_dc (f : Table n) : Balanced f ↔ walsh f (origin n) = 0 := by
  rw [walsh_dc]
  exact Iff.rfl

theorem balanced_translate {f : Table n} (h : Balanced f) (a : Cube n) :
    Balanced (translate a f) := (sum_translate _ _).trans h

theorem balanced_variance {f : Table n} (h : Signs f) (b : Balanced f) :
    dispersion f = size n * size n := by
  unfold Balanced at b
  rw [dispersion_signs h, b, imul_zero, Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero]

private theorem cube_cases (a b : Cube n) : a = b ∨ a ≠ b := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    cases ih a.2 b.2 with
    | inr h => exact .inr (fun e => h (congrArg Prod.snd e))
    | inl h =>
      by_cases e : a.1 = b.1
      · have t := congr (congrArg (@Prod.mk Bool (Cube n)) e) h
        exact .inl t
      · exact .inr (fun t => e (congrArg Prod.fst t))

theorem character_moment (a : Cube n) : moment (walsh (chi a)) = weight n a * (size n * size n) := by
  have h : moment (walsh (chi a)) = weight n a * power (walsh (chi a)) := by
    unfold moment power inner
    rw [← sum_scale]
    apply sum_congr
    intro i
    rcases cube_cases a i with e|e
    · rw [e]
    · rw [walsh_character_off e, imul_zero, imul_zero, imul_zero]
  rw [h, parseval_signs (chi_signs a)]

theorem character_influence (a : Cube n) :
    roughness (chi a) = 4 * weight n a * size n := by
  apply imul_cancel_ne_zero_af (size_nonzero n)
  rw [influence_spectral, character_moment, imul_comm (size n) (4 * weight n a * size n),
    imul_assoc, imul_assoc]

theorem dictator_balanced {a : Cube n} (h : weight n a = 1) : Balanced (chi a) := by
  apply sum_character_off
  intro e
  rw [e, weight_zero] at h
  exact (by decide : (0:Int) ≠ 1) h

theorem dictator_poincare {a : Cube n} (h : weight n a = 1) :
    4 * dispersion (chi a) = size n * roughness (chi a) := by
  rw [balanced_variance (chi_signs a) (dictator_balanced h), influence_spectral,
    character_moment, h, ione_mul]

theorem first_bit_weight (n : Nat) :
    weight (n+1) (true,origin n) = 1 :=
  (congrArg (· + 1) (weight_zero n)).trans (izero_add _)

/-! ## Bent spectra

Parseval forces every coefficient to attain the common upper bound when
the peak squared amplitude is at most the size of the cube.
-/

def Bent (f : Table n) := Signs f ∧ ∀ a, walsh f a * walsh f a = size n

theorem flat_from_bound {f : Table n} (h : Signs f)
    (b : ∀ a, walsh f a * walsh f a ≤ size n) : Bent f := by
  refine ⟨h, sum_rigid (g := fun _ => size n) b ?_⟩
  exact (parseval_signs h).trans (sum_constant _).symm

theorem flat_from_floor {f : Table n} (h : Signs f)
    (b : ∀ a, size n ≤ walsh f a * walsh f a) : Bent f := by
  refine ⟨h, fun a => (sum_rigid (f := fun _ => size n) b ?_ a).symm⟩
  exact (sum_constant _).trans (parseval_signs h).symm

theorem peak_lower_bound {f : Table n} {b : Int} (h : Signs f)
    (u : ∀ a, walsh f a * walsh f a ≤ b) : size n ≤ b := by
  have t := sum_mono (g := fun _ => b) u
  change power (walsh f) ≤ _ at t
  rw [parseval_signs h, sum_constant] at t
  cases ile_total (size n) b with
  | inl e => exact e
  | inr e =>
    have eq := imul_cancel_ne_zero_af (size_nonzero n) (ile_antisymm t (imul_le_left (size_nonneg n) e))
    rw [eq]
    exact ile_refl_af _

theorem bent_nonzero {f : Table n} (h : Bent f) (a : Cube n) : walsh f a ≠ 0 := by
  intro e
  have t := h.2 a
  rw [e, imul_zero] at t
  exact size_nonzero n t.symm

theorem bent_unbalanced {f : Table n} (h : Bent f) : ¬ Balanced f :=
  fun b => bent_nonzero h (origin n) ((balanced_iff_zero_dc _).mp b)

theorem bent_dispersion {f : Table n} (h : Bent f) :
    dispersion f = size n * size n - size n := by
  rw [dispersion_signs h.1, ← walsh_dc, h.2]

theorem bent_translate {f : Table n} (h : Bent f) (a : Cube n) : Bent (translate a f) :=
  ⟨fun _ => h.1 _, fun b => (walsh_translate_square f a b).trans (h.2 b)⟩

theorem bent_modulate {f : Table n} (h : Bent f) (a : Cube n) :
    Bent (fun x => chi a x * f x) := by
  refine ⟨signs_product (chi_signs a) h.1, ?_⟩
  intro b
  rw [walsh_modulate, h.2]

theorem bent_complement {f : Table n} (h : Bent f) : Bent (fun x => -f x) := by
  constructor
  · intro i
    rw [ineg_mul, imul_neg, ineg_neg, h.1]
  · intro i
    rw [walsh_neg, ineg_mul, imul_neg, ineg_neg, h.2]

theorem bent_autocorrelation {f : Table n} (h : Bent f) {a : Cube n} (e : a ≠ origin n) :
    auto f a = 0 := by
  apply imul_cancel_ne_zero_af (size_nonzero n)
  rw [← autocorrelation_inverse, walsh_congr h.2, walsh_constant_off e, imul_zero]

theorem bent_derivative {f : Table n} (h : Bent f) {a : Cube n} (e : a ≠ origin n) :
    Balanced (derivative f a) := (derivative_mass f a).trans (bent_autocorrelation h e)

theorem bent_of_derivatives {f : Table n} (h : Signs f)
    (b : ∀ a, a ≠ origin n → Balanced (derivative f a)) : Bent f := by
  refine ⟨h, ?_⟩
  intro a
  have e (x : Cube n) : auto f x = walsh (fun _ => 1) x := by
    rcases cube_cases x (origin n) with t|t
    · rw [t, autocorrelation_boolean h, walsh_constant_dc, imul_one]
    · rw [walsh_constant_off t, ← derivative_mass]
      exact b x t
  rw [← wiener_khinchin, walsh_congr e, walsh_involution, imul_one]

/-! ## Integral amplitudes

Removing two powers of two from a square removes one from its root.
The last step would give an integer whose double is one.
-/

private theorem nat_parity (k : Nat) :
    ∃ z : Int, Int.ofNat k = 2*z ∨ Int.ofNat k = 2*z + 1 := by
  induction k with
  | zero => exact ⟨0,.inl rfl⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih
    change ∃ w : Int, Int.ofNat k + 1 = 2*w ∨ Int.ofNat k + 1 = 2*w + 1
    rcases h with e|e
    · exact ⟨z,.inr (congrArg (· + 1) e)⟩
    · refine ⟨z+1,.inl ?_⟩
      rw [e, iadd_assoc, imul_add, imul_one]
      rfl

private theorem int_parity (x : Int) : ∃ z : Int, x = 2*z ∨ x = 2*z + 1 := by
  cases x with
  | ofNat k => exact nat_parity k
  | negSucc k =>
    change ∃ z : Int, -(Int.ofNat k + 1) = 2*z ∨ -(Int.ofNat k + 1) = 2*z + 1
    obtain ⟨z,h⟩ := nat_parity k
    refine ⟨-(z+1), ?_⟩
    rcases h with e|e
    · right
      rw [e]
      exact poly_eq_of_norm (values [z]) (-(2*var 0+1)) (2*(-(var 0+1))+1) rfl
    · left
      rw [e, imul_neg, imul_add, imul_one, iadd_assoc]
      rfl

private theorem double_ne_one (x : Int) : 2*x ≠ 1 := by
  rw [itwo_mul]
  cases x with
  | negSucc k => intro h; cases h
  | ofNat k =>
    cases k with
    | zero => decide
    | succ k =>
      intro h
      have e : k.succ + k.succ = 1 := Int.ofNat.inj h
      rw [Nat.succ_add] at e
      exact Nat.noConfusion (Nat.succ.inj e)

theorem even_square_root {x y : Int} (h : x*x = 2*y) : ∃ z : Int, x = 2*z := by
  obtain ⟨z,t⟩ := int_parity x
  rcases t with e|e
  · exact ⟨z,e⟩
  · rw [e] at h
    apply False.elim
    apply double_ne_one (y - 2*z*z - 2*z)
    rw [imul_sub, imul_sub, ← h]
    exact poly_eq_of_norm (values [z])
      ((2*var 0+1)*(2*var 0+1)-2*(2*var 0*var 0)-2*(2*var 0)) 1 rfl

theorem square_descent {x y : Int} (h : x*x = 2*(2*y)) : ∃ z : Int, z*z = y := by
  obtain ⟨z,hz⟩ := even_square_root h
  rw [hz, imul_four_swap, imul_assoc] at h
  have two : (2:Int) ≠ 0 := by decide
  exact ⟨z, imul_cancel_ne_zero_af two (imul_cancel_ne_zero_af two h)⟩

theorem two_not_square (x : Int) : x*x ≠ 2 := by
  intro h
  obtain ⟨z,hz⟩ := even_square_root (y := 1) h
  rw [hz, imul_four_swap, imul_assoc] at h
  exact double_ne_one (z*z) (imul_cancel_ne_zero_af (by decide : (2:Int) ≠ 0)
    (h.trans (imul_one 2).symm))

theorem odd_not_square (k : Nat) (x : Int) : x*x ≠ Int.ofNat (2^(2*k+1)) := by
  change x*x ≠ size (2*k+1)
  induction k generalizing x with
  | zero => exact two_not_square x
  | succ k ih =>
    intro h
    change x*x = size ((2*k+1)+2) at h
    rw [size_double, size_double] at h
    obtain ⟨z,hz⟩ := square_descent h
    exact ih z hz

theorem odd_not_square_nat (k x : Nat) : x*x ≠ 2^(2*k+1) :=
  fun h => odd_not_square k (Int.ofNat x) (congrArg Int.ofNat h)

theorem odd_not_bent (k : Nat) (f : Table (2*k+1)) : ¬ Bent f :=
  fun h => odd_not_square k _ (h.2 (origin _))

/-! ## Even cubes and duality -/

theorem even_size (k : Nat) : size (2*k) = size k * size k := by
  rw [Nat.two_mul, size_add]

theorem amplitude_split {x d : Int} (h : x*x = d*d) : x = d ∨ x = -d := by
  by_cases e : x = d
  · exact .inl e
  · have nz : x-d ≠ 0 := fun t => e (isub_eq_zero_iff.mp t)
    have t : (x-d)*(x+d) = 0 := by
      rw [isub_mul, imul_add, imul_add, h, imul_comm d x, iadd_comm (d*d), isub_self]
    have z := imul_cancel_ne_zero_af nz (t.trans (imul_zero (x-d)).symm)
    right
    exact iadd_right_cancel (z.trans (iadd_neg_left d).symm)

theorem bent_amplitude {k : Nat} {f : Table (2*k)} (h : Bent f) (a : Cube (2*k)) :
    walsh f a = size k ∨ walsh f a = -size k :=
  amplitude_split ((h.2 a).trans (even_size k))

theorem bent_bias {k : Nat} {f : Table (2*k)} (h : Bent f) :
    sum f = size k ∨ sum f = -size k := by
  rw [← walsh_dc]
  exact bent_amplitude h _

def dual (k : Nat) (f : Table (2*k)) : Table (2*k) :=
  fun a => if walsh f a = size k then 1 else -1

theorem dual_signs (k : Nat) (f : Table (2*k)) : Signs (dual k f) := by
  intro a
  unfold dual
  split <;> rfl

theorem dual_spec {k : Nat} {f : Table (2*k)} (h : Bent f) (a : Cube (2*k)) :
    walsh f a = size k * dual k f a := by
  unfold dual
  split
  · rw [imul_one]
    assumption
  · rw [imul_neg, imul_one]
    exact (bent_amplitude h a).resolve_left (by assumption)

theorem dual_walsh {k : Nat} {f : Table (2*k)} (h : Bent f) (a : Cube (2*k)) :
    walsh (dual k f) a = size k * f a := by
  have e := walsh_congr (dual_spec h) a
  rw [walsh_involution, walsh_scale, even_size, imul_assoc] at e
  exact imul_cancel_ne_zero_af (size_nonzero k) e.symm

theorem dual_bent {k : Nat} {f : Table (2*k)} (h : Bent f) : Bent (dual k f) := by
  refine ⟨dual_signs k f, ?_⟩
  intro a
  rw [dual_walsh h, imul_four_swap, h.1, imul_one, even_size]

theorem dual_involution {k : Nat} {f : Table (2*k)} (h : Bent f) (a : Cube (2*k)) :
    dual k (dual k f) a = f a :=
  imul_cancel_ne_zero_af (size_nonzero k) ((dual_spec (dual_bent h) a).symm.trans (dual_walsh h a))

theorem dual_translate {k : Nat} {f : Table (2*k)} (h : Bent f) (a x : Cube (2*k)) :
    dual k (translate a f) x = chi x a * dual k f x := by
  apply imul_cancel_ne_zero_af (size_nonzero k)
  rw [← dual_spec (bent_translate h a), walsh_translate, dual_spec h, ← imul_assoc,
    imul_comm _ (size k), imul_assoc]

theorem dual_modulate {k : Nat} {f : Table (2*k)} (h : Bent f) (a x : Cube (2*k)) :
    dual k (fun i => chi a i * f i) x = dual k f (shift x a) := by
  apply imul_cancel_ne_zero_af (size_nonzero k)
  rw [← dual_spec (bent_modulate h a), walsh_modulate, dual_spec h]

theorem dual_bias {k : Nat} {f : Table (2*k)} (h : Bent f) :
    sum (dual k f) = size k * f (origin (2*k)) := by
  rw [← walsh_dc, dual_walsh h]

/-! ## Quadratic bent functions on paired coordinates

Multiplication by the sign of the AND of two fresh bits doubles every
amplitude. Iterating gives the self-dual quadratic forms on even cubes.
-/

def pairLift (f : Table n) : Table (n+2) :=
  fun x => sign (x.1 && x.2.1) * f x.2.2

theorem pair_signs {f : Table n} (h : Signs f) : Signs (pairLift f) :=
  signs_product (fun _ => sign_square _) (fun _ => h _)

private theorem pair_factor (b c : Bool) (v : Int) :
    1*v + sign c * (1*v) + sign b * (1*v + sign c * (-1*v)) =
      2 * (sign (b && c) * v) := by
  cases b <;> cases c <;> dsimp only [Bool.and, sign] <;>
    repeat first | rw [ite_eq_left (Eq.refl true)] | rw [ite_eq_right (by decide : false ≠ true)]
  all_goals
    repeat first
      | rw [ione_mul]
      | rw [ineg_mul]
      | rw [ineg_neg]
      | rw [iadd_neg_right]
      | rw [iadd_zero]
      | rw [izero_add]
      | rw [itwo_mul]
      | rw [ineg_add]
      | rw [show -(0:Int) = 0 from rfl]

theorem walsh_pair (f : Table n) (x : Cube (n+2)) :
    walsh (pairLift f) x = 2 * pairLift (walsh f) x := by
  have e (b c : Bool) (a : Cube n) : walsh (pairLift f) (b,c,a) =
      2 * (sign (b && c) * walsh f a) := by
    have s (u v : Bool) :
        walsh (slice (slice (pairLift f) u) v) a = sign (u && v) * walsh f a :=
      walsh_scale (sign (u && v)) f a
    erw [butterfly, butterfly, butterfly, s, s]
    exact pair_factor b c (walsh f a)
  exact e x.1 x.2.1 x.2.2

theorem pair_bent {f : Table n} (h : Bent f) : Bent (pairLift f) := by
  refine ⟨pair_signs h.1, ?_⟩
  intro a
  rw [walsh_pair, imul_four_swap]
  unfold pairLift
  erw [imul_four_swap (sign _), sign_square, ione_mul, h.2, size_double, size_double, imul_assoc]

def quadratic (k : Nat) : Table (2*k) :=
  Nat.rec (motive := fun j => Table (2*j)) (fun _ => 1) (fun _ f => pairLift f) k

theorem quadratic_bent (k : Nat) : Bent (quadratic k) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ k ih => exact pair_bent ih

theorem quadratic_spectrum (k : Nat) (x : Cube (2*k)) :
    walsh (quadratic k) x = size k * quadratic k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change walsh (pairLift (quadratic k)) x = size (k+1) * pairLift (quadratic k) x
    rw [walsh_pair, size_double, imul_assoc]
    unfold pairLift
    erw [ih, ← imul_assoc (sign _), imul_comm _ (size k), imul_assoc (size k)]

theorem quadratic_self_dual (k : Nat) (x : Cube (2*k)) :
    dual k (quadratic k) x = quadratic k x :=
  imul_cancel_ne_zero_af (size_nonzero k)
    ((dual_spec (quadratic_bent k) x).symm.trans (quadratic_spectrum k x))

theorem bent_two_bit (x : Cube 2) :
    walsh (quadratic 1) x = 2 ∨ walsh (quadratic 1) x = -2 :=
  bent_amplitude (quadratic_bent 1) x

theorem bent_four_bit (x : Cube 4) :
    walsh (quadratic 2) x = 4 ∨ walsh (quadratic 2) x = -4 :=
  bent_amplitude (quadratic_bent 2) x

/-! ## Evaluation by butterflies

A stage uses only integer sums and differences. The three concrete
operators below act on four, eight and sixteen table entries respectively.
-/

def stage (l r : Table n) : Table (n+1) := fun x =>
  if x.1 then l x.2 - r x.2 else l x.2 + r x.2

def hadamard : {n : Nat} → Table n → Table n :=
  @Nat.rec (fun k => Table k → Table k) (fun f => f)
    (fun _ w f => stage (w (slice f false)) (w (slice f true)))

abbrev W4 : Table 2 → Table 2 := hadamard
abbrev W8 : Table 3 → Table 3 := hadamard
abbrev W16 : Table 4 → Table 4 := hadamard

theorem stage_power (l r : Table n) : power (stage l r) = 2 * (power l + power r) := by
  rw [power_split]
  unfold power inner
  rw [← sum_add, ← sum_add, ← sum_scale]
  apply sum_congr
  intro i
  exact poly_eq_of_norm (values [l i,r i])
    ((var 0+var 1)*(var 0+var 1)+(var 0-var 1)*(var 0-var 1))
    (2*(var 0*var 0+var 1*var 1)) rfl

theorem hadamard_correct (f : Table n) (x : Cube n) : hadamard f x = walsh f x := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    obtain ⟨b,a⟩ := x
    have l := ih (slice f false) a
    have r := ih (slice f true) a
    cases b
    · exact (congr (congrArg (· + ·) l) r).trans (butterfly_sum f a).symm
    · exact (congr (congrArg (· - ·) l) r).trans (butterfly_difference f a).symm

theorem hadamard_involution (f : Table n) (x : Cube n) :
    hadamard (hadamard f) x = size n * f x := by
  rw [hadamard_correct, walsh_congr (hadamard_correct f), walsh_involution]

theorem hadamard_parseval (f : Cube n → Bool) :
    power (hadamard (encode f)) = Int.ofNat (2^(2*n)) :=
  (power_congr (hadamard_correct _)).trans (parseval_boolean f)

theorem hadamard_autocorrelation (f : Table n) (x : Cube n) :
    hadamard (auto f) x = hadamard f x * hadamard f x := by
  rw [hadamard_correct, wiener_khinchin, hadamard_correct]

theorem hadamard_influence (f : Table n) :
    size n * roughness f = 4 * moment (hadamard f) := by
  rw [influence_spectral, moment_congr (hadamard_correct f)]

/-! ## Counting sign-changing edges

Each cut edge is counted once, from its endpoint with the changed bit
equal to zero. Thus the numerator of the total influence over the common
denominator `size n` is twice the cut count.
-/

def mismatch (a b : Bool) : Int := if a ^^ b then 1 else 0

def cuts : {n : Nat} → (Cube n → Bool) → Int :=
  @Nat.rec (fun k => (Cube k → Bool) → Int) (fun _ => 0)
    (fun _ c f => c (fun x => f (false,x)) + c (fun x => f (true,x)) +
      sum (fun x => mismatch (f (false,x)) (f (true,x))))

theorem sign_mismatch (a b : Bool) :
    (sign a - sign b) * (sign a - sign b) = 4 * mismatch a b := by
  cases a <;> cases b <;> rfl

theorem roughness_cuts (f : Cube n → Bool) : roughness (encode f) = 8 * cuts f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let l : Cube n → Bool := fun i => f (false,i)
    let r : Cube n → Bool := fun i => f (true,i)
    have e : power (fun i => encode l i - encode r i) =
        4 * sum (fun i => mismatch (l i) (r i)) :=
      (sum_congr (fun i => sign_mismatch (l i) (r i))).trans (sum_scale _ _)
    change roughness (encode l) + roughness (encode r) +
      2 * power (fun i => encode l i - encode r i) =
      8 * (cuts l + cuts r + sum (fun i => mismatch (l i) (r i)))
    rw [ih, ih, e, ← imul_assoc, ← imul_add]
    exact (imul_add 8 _ _).symm

theorem influence_cuts (f : Cube n → Bool) :
    size n * (2 * cuts f) = moment (walsh (encode f)) := by
  apply imul_cancel_ne_zero_af (by decide : (4:Int) ≠ 0)
  rw [← influence_spectral, roughness_cuts, ← imul_assoc, imul_comm 4, imul_assoc,
    ← imul_assoc 4]
  rfl

theorem cuts_poincare (f : Cube n → Bool) :
    size n * size n - sum (encode f) * sum (encode f) ≤ size n * (2 * cuts f) := by
  have h := moment_bound (walsh (encode f))
  rw [parseval_signs (encode_signs f), walsh_dc] at h
  have t := iadd_le_iadd_af h (ile_refl_af (-(sum (encode f) * sum (encode f))))
  rw [iadd_assoc, iadd_neg_right, iadd_zero] at t
  rw [influence_cuts]
  exact t

theorem dictator_cuts (f : Cube n → Bool) {a : Cube n} (h : weight n a = 1)
    (e : ∀ x, encode f x = chi a x) : 2 * cuts f = size n := by
  apply imul_cancel_ne_zero_af (size_nonzero n)
  rw [influence_cuts, moment_congr (walsh_congr e), character_moment, h, ione_mul]

end ExactCert5.BooleanFourier
