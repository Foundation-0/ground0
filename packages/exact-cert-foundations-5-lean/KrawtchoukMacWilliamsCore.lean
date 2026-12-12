-- SPDX-License-Identifier: Apache-2.0
import ArakawaCoriolisFluidCore

/-!
# Hamming schemes and integer bounds

Write t for q − 1. A column of the transform counts the signed choices of
symbols inside and outside a support. The homogeneous enumerator and the
adjoint action use the same matrix, with the distance index running across
columns. All the polynomial identities also hold at t = 0.
-/
namespace ExactCert5.Coding
open PExpr Finite

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-! ## Lift a single symbol through a distance profile

A profile takes the counts of agreements and disagreements. Every layer
has fixed total degree. Its coordinates therefore need no truncated
subtraction. The two choices of step parameter are q−1 and −1.
-/

abbrev Profile := Nat → Nat → Int

def power (a : Int) : Nat → Int
  | 0 => 1
  | n+1 => a * power a n

def acquire (a : Int) (f : Profile) : Profile :=
  fun x y => f (x+1) y + a*f x (y+1)

def sweep (a : Int) : Nat → Profile → Profile
  | 0, f => f
  | n+1, f => sweep a n (acquire a f)

/-- This is the action on test functions. Its transpose acts on distributions. -/
def transform (t : Int) (f : Profile) : Profile :=
  fun x y => sweep t x (sweep (-1) y f) 0 0

def monomial (u v : Int) : Profile := fun x y => power u x * power v y

variable (a b t : Int) (f g : Profile) (m n x y : Nat)

theorem power_sum (m n : Nat) : power a (m+n) = power a m * power a n := by
  induction m with
  | zero => rw [Nat.zero_add, power, ione_mul]
  | succ m ih => rw [Nat.succ_add, power, ih, power, imul_assoc]

theorem power_product : power (a*b) n = power a n * power b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, power, power, imul_four_swap]

theorem power_positive (h : 0 < a) : 0 < power a n := by
  induction n with
  | zero => exact (ilt_iff_exists_succ _ _).mpr ⟨0, rfl⟩
  | succ n ih => exact imul_pos_af h ih

theorem power_one : power 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih]; rfl

theorem monomial_scale (c : Int) :
    monomial (c*a) (c*b) x y = power c (x+y) * monomial a b x y := by
  unfold monomial
  rw [power_product, power_product, power_sum, imul_four_swap]

theorem acquire_commute : acquire a (acquire b f) x y = acquire b (acquire a f) x y := by
  unfold acquire
  rw [imul_add, imul_add, iadd_assoc, iadd_assoc, ← iadd_assoc (b * _),
    ← iadd_assoc (a * f (x+1) (y+1)), iadd_comm (b * _), ← imul_assoc a b,
    ← imul_assoc b a, imul_comm a b]

theorem acquire_add :
    acquire a (fun i j => f i j + g i j) x y = acquire a f x y + acquire a g x y := by
  unfold acquire
  rw [imul_add, iadd_four_swap]

theorem acquire_scale :
    acquire a (fun i j => b * f i j) x y = b * acquire a f x y := by
  unfold acquire
  rw [imul_add, ← imul_assoc a, imul_comm a b, imul_assoc]

theorem acquire_monomial (u v : Int) :
    acquire a (monomial u v) x y = (u+a*v) * monomial u v x y := by
  unfold acquire monomial
  rw [power, power, iadd_mul, imul_assoc u, imul_comm (power u x) (v * _),
    imul_assoc a v, imul_assoc v, imul_comm (power v y)]

theorem acquire_minus :
    acquire (-1) f x y = f (x+1) y - f x (y+1) := by
  unfold acquire
  rw [ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem sweep_congr {f g : Profile} (h : ∀ i j, f i j = g i j) :
    sweep a n f x y = sweep a n g x y := by
  induction n generalizing f g with
  | zero => exact h _ _
  | succ n ih =>
    apply ih
    intro i j
    unfold acquire
    rw [h, h]

theorem sweep_layer {f g : Profile} (h : ∀ i j, i+j = x+y+n → f i j = g i j) :
    sweep a n f x y = sweep a n g x y := by
  induction n generalizing f g with
  | zero => exact h _ _ rfl
  | succ n ih =>
    apply ih
    intro i j e
    unfold acquire
    rw [h (i+1) j (by rw [Nat.succ_add, e]; rfl), h i (j+1) (by rw [Nat.add_succ, e]; rfl)]

theorem sweep_front :
    sweep a (n+1) f x y = acquire a (sweep a n f) x y := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change sweep a (n+1) (acquire a f) x y = _
    exact ih (f := acquire a f)

theorem sweep_commute :
    sweep a n (acquire b f) x y = acquire b (sweep a n f) x y := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    exact (sweep_congr a n x y (acquire_commute a b f)).trans (ih (acquire a f))

theorem sweep_add :
    sweep a n (fun i j => f i j + g i j) x y = sweep a n f x y + sweep a n g x y := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    exact (sweep_congr a n x y (acquire_add a f g)).trans (ih _ _)

theorem sweep_scale :
    sweep a n (fun i j => b * f i j) x y = b * sweep a n f x y := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    exact (sweep_congr a n x y (acquire_scale a b f)).trans (ih _)

theorem sweep_monomial (u v : Int) :
    sweep a n (monomial u v) x y = power (u+a*v) n * monomial u v x y := by
  induction n with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [sweep, sweep_congr a n x y (fun i j => acquire_monomial a i j u v), sweep_scale, ih,
      power, imul_assoc]

/-! ## The transform on all homogeneous layers -/

theorem transform_layer {f g : Profile} (h : ∀ i j, i+j = x+y → f i j = g i j) :
    transform t f x y = transform t g x y := by
  apply sweep_layer
  intro i j e
  apply sweep_layer
  intro r s w
  apply h
  rw [w, e, Nat.zero_add]

theorem transform_congr {f g : Profile} (h : ∀ i j, f i j = g i j) :
    transform t f x y = transform t g x y :=
  transform_layer t x y (fun i j _ => h i j)

theorem transform_agree :
    transform t f (x+1) y = transform t (acquire t f) x y :=
  sweep_congr t x 0 0 (fun i j => (sweep_commute (-1) t f y i j).symm)

theorem transform_differ :
    transform t f x (y+1) = transform t (acquire (-1) f) x y := rfl

theorem transform_add :
    transform t (fun i j => f i j + g i j) x y =
    transform t f x y + transform t g x y :=
  (sweep_congr t x 0 0 (sweep_add (-1) f g y)).trans (sweep_add t _ _ _ _ _)

theorem transform_scale :
    transform t (fun i j => a * f i j) x y = a * transform t f x y :=
  (sweep_congr t x 0 0 (sweep_scale (-1) a f y)).trans (sweep_scale t _ _ _ _ _)

theorem transform_zero : transform t (fun _ _ => 0) x y = 0 := by
  have h := transform_scale 0 t (fun _ _ => 0) x y
  rw [izero_mul, izero_mul] at h
  exact h

theorem transform_linear :
    transform t (fun i j => f i j + a*g i j) x y =
      transform t f x y + a*transform t g x y := by
  rw [transform_add, transform_scale]

theorem transform_difference :
    transform t (fun i j => f i j - g i j) x y =
      transform t f x y - transform t g x y := by
  have h := transform_linear (-1) t f g x y
  rw [ineg_mul, ione_mul] at h
  refine Eq.trans (transform_congr t x y ?_) (h.trans Int.sub_eq_add_neg.symm)
  intro i j
  rw [ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem transform_monomial :
    transform t (monomial a b) x y = monomial (a+t*b) (a-b) x y := by
  unfold transform
  rw [sweep_congr t x 0 0 (fun i j => sweep_monomial (-1) y i j a b),
    sweep_scale, sweep_monomial, ineg_mul, ione_mul, ← Int.sub_eq_add_neg]
  change _ * (_ * (1*1)) = _
  rw [imul_one, imul_one, imul_comm]
  rfl

theorem transform_constant :
    transform t (fun _ _ => 1) x y = monomial (1+t) 0 x y := by
  have h := transform_monomial 1 1 t x y
  rw [imul_one, isub_self] at h
  refine Eq.trans (transform_congr t x y ?_) h
  intro i j
  unfold monomial
  rw [power_one, power_one, imul_one]

theorem transform_constant_origin :
    transform t (fun _ _ => 1) x 0 = power (1+t) x := by
  rw [transform_constant]
  exact imul_one _

theorem transform_constant_vanish :
    transform t (fun _ _ => 1) x (y+1) = 0 := by
  rw [transform_constant]
  unfold monomial
  rw [power, izero_mul, imul_zero]

theorem contract_agreement :
    acquire t (transform t f) x y =
      (1+t) * transform t (fun i j => f (i+1) j) x y := by
  unfold acquire
  rw [transform_agree, transform_differ, ← transform_linear, ← transform_scale]
  apply transform_congr
  intro i j
  rw [acquire_minus]
  unfold acquire
  exact poly_eq_of_norm (values [t, f (i+1) j, f i (j+1)])
    (var 1 + var 0*var 2 + var 0*(var 1 - var 2)) ((1+var 0)*var 1) rfl

theorem contract_disagreement :
    acquire (-1) (transform t f) x y =
      (1+t) * transform t (fun i j => f i (j+1)) x y := by
  rw [acquire_minus, transform_agree, transform_differ, ← transform_difference,
    ← transform_scale]
  apply transform_congr
  intro i j
  rw [acquire_minus]
  unfold acquire
  exact poly_eq_of_norm (values [t, f (i+1) j, f i (j+1)])
    (var 1 + var 0*var 2 - (var 1 - var 2)) ((1+var 0)*var 2) rfl

theorem square_agree :
    transform t (transform t f) (x+1) y =
      (1+t) * transform t (transform t (fun i j => f (i+1) j)) x y := by
  rw [transform_agree, transform_congr t x y (contract_agreement t f), transform_scale]

theorem square_differ :
    transform t (transform t f) x (y+1) =
      (1+t) * transform t (transform t (fun i j => f i (j+1))) x y := by
  rw [transform_differ, transform_congr t x y (contract_disagreement t f), transform_scale]

/-- On the layer x + y = n, the Krawtchouk matrix squares to qⁿ I. -/
theorem involution :
    transform t (transform t f) x y = power (1+t) (x+y) * f x y := by
  induction x generalizing f with
  | zero =>
    induction y generalizing f with
    | zero => exact (ione_mul _).symm
    | succ y ih =>
      rw [square_differ, ih, ← imul_assoc]; rfl
  | succ x ih =>
    rw [square_agree, ih, Nat.succ_add, ← imul_assoc]; rfl

theorem involution_layer (h : x+y = n) :
    transform t (transform t f) x y = power (1+t) n * f x y := by
  rw [involution, h]

theorem transform_injective (ht : power (1+t) n ≠ 0)
    (h : ∀ i j, i+j = n → transform t f i j = transform t g i j)
    (e : x+y = n) : f x y = g x y := by
  have r := transform_layer t x y (fun i j s => h i j (s.trans e))
  rw [involution_layer t f n x y e, involution_layer t g n x y e] at r
  exact imul_cancel_ne_zero_af ht r

/-! ## The binomial measure and weighted orthogonality -/

def measure (t : Int) (n : Nat) (f : Profile) := transform t f n 0

def pairing (t : Int) (n : Nat) (f g : Profile) :=
  measure t n (fun i j => f i j * g i j)

def left (f : Profile) : Profile := fun i j => f (i+1) j
def right (f : Profile) : Profile := fun i j => f i (j+1)

theorem measure_total : measure t n (fun _ _ => 1) = power (1+t) n :=
  transform_constant_origin t n

theorem measure_monomial :
    measure t n (monomial a b) = power (a+t*b) n :=
  (transform_monomial a b t n 0).trans (imul_one _)

theorem measure_linear :
    measure t n (fun i j => f i j + a*g i j) = measure t n f + a*measure t n g :=
  transform_linear a t f g n 0

theorem measure_split :
    measure t (n+1) f = measure t n (left f) + t*measure t n (right f) :=
  (transform_agree t f n 0).trans (measure_linear t t (left f) (right f) n)

theorem measure_nonnegative (ht : 0 ≤ t) (h : ∀ i j, i+j = n → 0 ≤ f i j) :
    0 ≤ measure t n f := by
  induction n generalizing f with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [measure_split]
    apply ile_add_nonneg
    · exact ih (left f) (fun i j e => h (i+1) j (by rw [Nat.succ_add, e]))
    · exact imul_nonneg_af ht (ih (right f)
        (fun i j e => h i (j+1) (by rw [Nat.add_succ, e])))

theorem pairing_comm : pairing t n f g = pairing t n g f :=
  transform_congr t n 0 (fun i j => imul_comm (f i j) (g i j))

theorem pairing_scale :
    pairing t n (fun i j => a*f i j) g = a*pairing t n f g := by
  unfold pairing measure
  rw [← transform_scale]
  exact transform_congr t n 0 (fun _ _ => imul_assoc _ _ _)

theorem pairing_positive (ht : 0 ≤ t) : 0 ≤ pairing t n f f :=
  measure_nonnegative t _ n ht (fun _ _ _ => isq_nonneg_af _)

theorem pairing_split :
    pairing t (n+1) f g =
      pairing t n (left f) (left g) + t*pairing t n (right f) (right g) :=
  measure_split t _ n

theorem transformed_split :
    pairing t (n+1) (transform t f) (transform t g) =
      pairing t n (transform t (acquire t f)) (transform t (acquire t g)) +
        t * pairing t n (transform t (acquire (-1) f)) (transform t (acquire (-1) g)) := by
  unfold pairing measure
  rw [transform_agree, ← transform_linear]
  apply transform_congr
  intro i j
  dsimp only [acquire]
  rw [transform_agree, transform_agree]; rfl

theorem single_orthogonality (u v r s : Int) :
    (u+t*v)*(r+t*s) + t*((u-v)*(r-s)) = (1+t)*(u*r+t*(v*s)) :=
  poly_eq_of_norm (values [t,u,v,r,s])
    ((var 1 + var 0*var 2)*(var 3 + var 0*var 4) + var 0*((var 1-var 2)*(var 3-var 4)))
    ((1+var 0)*(var 1*var 3+var 0*(var 2*var 4))) rfl

theorem pairing_acquire :
    pairing t n (acquire t f) (acquire t g) +
      t*pairing t n (acquire (-1) f) (acquire (-1) g) =
        (1+t)*pairing t (n+1) f g := by
  unfold pairing measure
  rw [← transform_linear, transform_agree, ← transform_scale]
  apply transform_congr
  intro i j
  rw [acquire_minus, acquire_minus]
  exact single_orthogonality t _ _ _ _

theorem weighted_orthogonality :
    pairing t n (transform t f) (transform t g) = power (1+t) n * pairing t n f g := by
  induction n generalizing f g with
  | zero => exact (ione_mul _).symm
  | succ n ih =>
    rw [transformed_split, ih, ih, ← imul_assoc t, imul_comm t (power _ _), imul_assoc,
      ← imul_add, pairing_acquire, power, ← imul_assoc, imul_comm (power _ _)]

theorem transform_acquire :
    transform t (acquire a f) x y =
      transform t (left f) x y + a*transform t (right f) x y :=
  transform_linear a t (left f) (right f) x y

theorem transform_minus :
    transform t (acquire (-1) f) x y =
      transform t (left f) x y - transform t (right f) x y := by
  rw [transform_acquire, ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem weighted_adjoint :
    pairing t n (transform t f) g = pairing t n f (transform t g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hh : ∀ u v, pairing t (n+1) (transform t u) v =
        pairing t n (transform t (left u)) (acquire t v) +
        t*pairing t n (transform t (right u)) (acquire (-1) v) := by
      intro u v
      unfold pairing measure
      rw [transform_agree, ← transform_linear]
      apply transform_congr
      intro i j
      rw [acquire_minus]
      change transform t u (i+1) j * v (i+1) j + t*(transform t u i (j+1) * v i (j+1)) = _
      rw [transform_agree, transform_differ,
        transform_minus, transform_acquire]
      exact poly_eq_of_norm (values [t, transform t (left u) i j, transform t (right u) i j,
          v (i+1) j, v i (j+1)])
        ((var 1+var 0*var 2)*var 3+var 0*((var 1-var 2)*var 4))
        (var 1*(var 3+var 0*var 4)+var 0*(var 2*(var 3-var 4))) rfl
    rw [hh, ih, ih]
    unfold pairing measure
    rw [← transform_linear, transform_agree]
    apply transform_congr
    intro i j
    dsimp only [acquire]
    rw [transform_agree]; rfl

/-! ## Coefficients in the distance basis

With j selected coordinates, the polynomial is the coefficient of zʲ
in (1+t z)ˣ (1−z)ʸ. Thus the block on degree n consists of exactly
the n+1 rows (x,y) with x+y=n. -/

def delta : Nat → Nat → Int
  | 0, 0 => 1
  | _+1, 0 => 0
  | 0, _+1 => 0
  | i+1, j+1 => delta i j

def basis (j : Nat) : Profile := fun _ y => delta j y

def K (t : Int) (j : Nat) := transform t (basis j)

variable (j k : Nat)

theorem delta_self : delta j j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact ih

theorem delta_ne (h : j ≠ k) : delta j k = 0 := by
  induction j generalizing k with
  | zero => cases k with
    | zero => exact False.elim (h rfl)
    | succ k => rfl
  | succ j ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (fun e => h (congrArg Nat.succ e))

theorem coefficient_step :
    transform t (acquire a (basis (j+1))) x y = K t (j+1) x y + a*K t j x y :=
  transform_linear a t (basis (j+1)) (basis j) x y

theorem coefficient_origin :
    transform t (acquire a (basis 0)) x y = K t 0 x y := by
  rw [transform_acquire]
  change _ + a*transform t (fun _ _ => 0) x y = _
  rw [transform_zero, imul_zero, iadd_zero]
  rfl

theorem K_zero : K t 0 x y = 1 := by
  induction x with
  | zero =>
    induction y with
    | zero => rfl
    | succ y ih => exact (coefficient_origin (-1) t _ _).trans ih
  | succ x ih =>
    exact (transform_agree t (basis 0) x y).trans ((coefficient_origin t t _ _).trans ih)

theorem K_agree :
    K t (j+1) (x+1) y = K t (j+1) x y + t*K t j x y :=
  (transform_agree t _ _ _).trans (coefficient_step t t x y j)

theorem K_differ :
    K t (j+1) x (y+1) = K t (j+1) x y - K t j x y := by
  change transform t (acquire (-1) (basis (j+1))) x y = _
  rw [coefficient_step, ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem K_forward_difference :
    K t (j+1) (x+1) y - K t (j+1) x (y+1) = (1+t)*K t j x y := by
  rw [K_agree, K_differ]
  exact poly_eq_of_norm (values [K t (j+1) x y,K t j x y,t])
    ((var 0+var 2*var 1)-(var 0-var 1)) ((1+var 2)*var 1) rfl

theorem K_above_degree (h : x+y < j) : K t j x y = 0 := by
  refine Eq.trans (transform_layer t x y ?_) (transform_zero t x y)
  intro r s e
  apply delta_ne
  intro hj
  have hl : j ≤ x+y := by rw [hj, ← e, Nat.add_comm]; exact Nat.le_add_right _ _
  exact Nat.not_le_of_gt h hl

theorem K_top : K t (x+y) x y = monomial t (-1) x y := by
  induction x with
  | zero =>
    induction y with
    | zero => rfl
    | succ y ih =>
      rw [Nat.add_succ, K_differ, K_above_degree _ _ _ _ (Nat.lt_succ_self _), ih]
      unfold monomial
      rw [power, power, ione_mul, ione_mul, ineg_mul, ione_mul, Int.sub_eq_add_neg, izero_add]
  | succ x ih =>
    rw [Nat.succ_add, K_agree, K_above_degree _ _ _ _ (Nat.lt_succ_self _), ih, izero_add]
    unfold monomial
    rw [power, imul_assoc]

def eigen (t : Int) (x y : Nat) := t*Int.ofNat x - Int.ofNat y

theorem eigen_agree : eigen t (x+1) y = eigen t x y + t := by
  change t*(Int.ofNat x+1) - Int.ofNat y = _
  unfold eigen
  rw [imul_add, imul_one, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc,
    iadd_comm t, iadd_assoc]

theorem eigen_differ : eigen t x (y+1) = eigen t x y - 1 := by
  change t*Int.ofNat x - (Int.ofNat y+1) = _
  unfold eigen
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg, ineg_add, iadd_assoc]

theorem K_one : K t 1 x y = eigen t x y := by
  induction x with
  | zero =>
    induction y with
    | zero => unfold eigen; rw [show Int.ofNat 0 = (0:Int) from rfl, imul_zero]; rfl
    | succ y ih => rw [K_differ, K_zero, ih, eigen_differ]
  | succ x ih => rw [K_agree, K_zero, imul_one, ih, eigen_agree]

theorem eigen_distance :
    eigen t x y = t*Int.ofNat (x+y) - (1+t)*Int.ofNat y := by
  change t*Int.ofNat x-Int.ofNat y = t*(Int.ofNat x+Int.ofNat y) - (1+t)*Int.ofNat y
  exact poly_eq_of_norm (values [t,Int.ofNat x,Int.ofNat y])
    (var 0*var 1-var 2) (var 0*(var 1+var 2)-(1+var 0)*var 2) rfl

/-! ## Three-term recurrence

C pads the coefficients with a zero at degree −1. The two roots of
e² = (t−1)e+t are the factors used to append a coordinate. -/

def C (t : Int) (x y : Nat) : Nat → Int
  | 0 => 0
  | j+1 => K t j x y

theorem C_agree : C t (x+1) y (j+1) = C t x y (j+1) + t*C t x y j := by
  cases j with
  | zero => rw [C, C, C, K_zero, K_zero, imul_zero, iadd_zero]
  | succ j => exact K_agree t x y j

theorem C_differ : C t x (y+1) (j+1) = C t x y (j+1) + (-1)*C t x y j := by
  cases j with
  | zero => rw [C, C, C, K_zero, K_zero, imul_zero, iadd_zero]
  | succ j =>
    change K t (j+1) x (y+1) = K t (j+1) x y + (-1)*K t j x y
    rw [K_differ, ineg_mul, ione_mul, Int.sub_eq_add_neg]

def relation (t L d : Int) (v : Nat → Int) (j : Nat) :=
  (Int.ofNat j+1) * v (j+2) = (L-(t-1)*Int.ofNat j) * v (j+1) -
    t*(d-Int.ofNat j+1) * v j

theorem recurrence_start :
    relation t (eigen t x y) (Int.ofNat x + Int.ofNat y) (C t x y) 0 := by
  change 1 * K t 1 x y = (eigen t x y - (t-1)*0) * K t 0 x y - _ * 0
  rw [K_one, K_zero, ione_mul, imul_zero, imul_zero, imul_one, Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, show -(0:Int) = 0 from rfl, iadd_zero, iadd_zero]

private theorem preserve_relation {L d e : Int} {v w : Nat → Int}
    (he : e*e = (t-1)*e+t) (hw : ∀ i, w (i+1) = v (i+1) + e*v i)
    (h : ∀ i, relation t L d v i) :
    relation t (L+e) (d+1) w (j+1) := by
  have g := h (j+1)
  have r := h j
  unfold relation at g r ⊢
  rw [hw (j+2), hw (j+1), hw j, imul_add, g]
  have e1 : Int.ofNat (j+1) = Int.ofNat j+1 := rfl
  have e2 : d+1-(Int.ofNat j+1)+1 = d-Int.ofNat j+1 :=
    poly_eq_of_norm (values [d, Int.ofNat j])
      (var 0+1-(var 1+1)+1) (var 0-var 1+1) rfl
  rw [e1, e2, imul_comm (Int.ofNat j+1+1), imul_assoc e,
    imul_comm (v (j+2)), iadd_mul (Int.ofNat j+1), r, ione_mul]
  let A := L-(t-1)*Int.ofNat j
  let B := d-Int.ofNat j
  have hA : L-(t-1)*(Int.ofNat j+1) = A-(t-1) :=
    poly_eq_of_norm (values [L,t,Int.ofNat j])
      (var 0-(var 1-1)*(var 2+1)) (var 0-(var 1-1)*var 2-(var 1-1)) rfl
  have hB : d-(Int.ofNat j+1)+1 = B :=
    poly_eq_of_norm (values [d,Int.ofNat j]) (var 0-(var 1+1)+1) (var 0-var 1) rfl
  have hC : L+e-(t-1)*(Int.ofNat j+1) = A-(t-1)+e := by
    rw [← hA, Int.sub_eq_add_neg, Int.sub_eq_add_neg, iadd_assoc, iadd_comm e, ← iadd_assoc]; rfl
  rw [hA, hB, hC]
  have e3 : (A-(t-1)+e)*e = A*e+t := by
    rw [iadd_mul, isub_mul, he, Int.sub_eq_add_neg, iadd_assoc, ← iadd_assoc (- _),
      iadd_neg_left, izero_add]
  rw [imul_add (A-(t-1)+e), ← imul_assoc _ e (v (j+1)), e3]
  exact poly_eq_of_norm (values [A,B,t,e,v j,v (j+1),v (j+2)])
    ((var 0-(var 2-1))*var 6-var 2*var 1*var 5 +
      var 3*(var 0*var 5-var 2*(var 1+1)*var 4+var 6))
    ((var 0-(var 2-1)+var 3)*var 6+(var 0*var 3+var 2)*var 5-
      var 2*(var 1+1)*(var 5+var 3*var 4)) rfl

theorem recurrence :
    relation t (eigen t x y) (Int.ofNat x + Int.ofNat y) (C t x y) j := by
  induction x generalizing j with
  | zero =>
    induction y generalizing j with
    | zero =>
      cases j with
      | zero => exact recurrence_start t _ _
      | succ j =>
        unfold relation
        have h : ∀ k, C t 0 0 (k+1+1) = 0 := fun _ => rfl
        rw [h, h, imul_zero, imul_zero]
        cases j with
        | zero =>
          change 0 = 0 - t*(0-1+1)*1
          rw [show (0:Int)-1+1 = 0 from rfl, imul_zero]; rfl
        | succ j => rw [h, imul_zero]; rfl
    | succ y ih =>
      cases j with
      | zero => exact recurrence_start t _ _
      | succ j =>
        rw [eigen_differ, Int.sub_eq_add_neg, show Int.ofNat (y+1) = Int.ofNat y+1 from rfl,
          ← iadd_assoc]
        apply preserve_relation t j _ (C_differ t 0 y) ih
        exact poly_eq_of_norm (values [t]) ((-1)*(-1)) ((var 0-1)*(-1)+var 0) rfl
  | succ x ih =>
    cases j with
    | zero => exact recurrence_start t _ _
    | succ j =>
      rw [eigen_agree, show Int.ofNat (x+1) = Int.ofNat x+1 from rfl,
        iadd_assoc, iadd_comm 1, ← iadd_assoc]
      apply preserve_relation t j _ (C_agree t x y) ih
      exact poly_eq_of_norm (values [t]) (var 0*var 0) ((var 0-1)*var 0+var 0) rfl

theorem three_term :
    (Int.ofNat j+2) * K t (j+2) x y =
      (eigen t x y - (t-1)*(Int.ofNat j+1)) * K t (j+1) x y -
        t*(Int.ofNat x+Int.ofNat y-Int.ofNat j) * K t j x y := by
  have h := recurrence t x y (j+1)
  unfold relation at h
  rw [show Int.ofNat (j+1) = Int.ofNat j+1 from rfl,
    show Int.ofNat x+Int.ofNat y-(Int.ofNat j+1)+1 = Int.ofNat x+Int.ofNat y-Int.ofNat j from
      poly_eq_of_norm (values [Int.ofNat x+Int.ofNat y, Int.ofNat j])
        (var 0-(var 1+1)+1) (var 0-var 1) rfl,
    iadd_assoc (Int.ofNat j)] at h
  exact h

theorem K_two :
    2*K t 2 x y = (eigen t x y - (t-1))*eigen t x y - t*Int.ofNat (x+y) := by
  have h := three_term t x y 0
  change 2*K t 2 x y = (eigen t x y - (t-1)*1)*K t 1 x y -
      t*(Int.ofNat (x+y)-0)*K t 0 x y at h
  rw [K_one, K_zero, imul_one, imul_one, show Int.ofNat (x+y)-0 = Int.ofNat (x+y) from
    iadd_zero (Int.ofNat (x+y))] at h
  exact h

theorem K_three :
    6*K t 3 x y =
      (eigen t x y - (t-1)*2)*((eigen t x y - (t-1))*eigen t x y - t*Int.ofNat (x+y)) -
        2*(t*(Int.ofNat (x+y)-1)*eigen t x y) := by
  have h := three_term t x y 1
  change 3*K t 3 x y = (eigen t x y - (t-1)*2)*K t 2 x y -
    t*(Int.ofNat (x+y)-1)*K t 1 x y at h
  rw [show (6:Int) = 2*3 from rfl, imul_assoc, h, imul_sub, ← imul_assoc,
    imul_comm 2 (eigen _ _ _ - _), imul_assoc, K_two, K_one]

theorem binary_two :
    2*K 1 2 x y = (Int.ofNat x-Int.ofNat y)*(Int.ofNat x-Int.ofNat y)-Int.ofNat (x+y) := by
  rw [K_two]
  unfold eigen
  rw [ione_mul, ione_mul, isub_self, show Int.ofNat x-Int.ofNat y-0 =
    Int.ofNat x-Int.ofNat y from iadd_zero _]

theorem binary_three_term :
    (Int.ofNat j+2)*K 1 (j+2) x y = (Int.ofNat x-Int.ofNat y)*K 1 (j+1) x y -
      (Int.ofNat (x+y)-Int.ofNat j)*K 1 j x y := by
  rw [three_term, isub_self, izero_mul, ione_mul,
    show eigen 1 x y-0 = eigen 1 x y from iadd_zero _]
  unfold eigen
  rw [ione_mul]; rfl

theorem binary_reflection :
    K 1 j y x = power (-1) j * K 1 j x y := by
  induction x generalizing y j with
  | zero =>
    induction y generalizing j with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => rw [K_above_degree _ _ _ _ (Nat.succ_pos j), imul_zero]
    | succ y ih =>
      cases j with
      | zero => rw [K_zero, K_zero]; rfl
      | succ j =>
        rw [K_agree, K_differ, ih, ih, ione_mul, power, ineg_mul, ione_mul,
          imul_sub, ineg_mul, ineg_mul, Int.sub_eq_add_neg, ineg_neg]
  | succ x ih =>
    cases j with
    | zero => rw [K_zero, K_zero]; rfl
    | succ j =>
      rw [K_differ, K_agree, ih, ih, ione_mul, power, ineg_mul, ione_mul,
        imul_add, ineg_mul, ineg_mul, Int.sub_eq_add_neg]

/-! ## Expanding an arbitrary profile on its homogeneous layer -/

abbrev Point := Nat × Nat

def next (p : Point) : Point := (p.1,p.2+1)

def layer : Nat → List Point
  | 0 => [(0,0)]
  | n+1 => (n+1,0) :: (layer n).map next

theorem layer_sum (F : Point → Int) :
    total (layer (n+1)) F = F (n+1,0) + total (layer n) (fun p => F (next p)) := by
  have h : ∀ l : List Point, total (l.map next) F = total l (fun p => F (next p)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => exact congrArg (F (next i) + ·) ih
  exact congrArg (F (n+1,0) + ·) (h _)

theorem layer_congr {F G : Point → Int} (h : ∀ r s, r+s = n → F (r,s) = G (r,s)) :
    total (layer n) F = total (layer n) G := by
  induction n generalizing F G with
  | zero => exact congrArg (· + 0) (h 0 0 rfl)
  | succ n ih =>
    rw [layer_sum, layer_sum, h (n+1) 0 rfl]
    apply congrArg
    apply ih
    intro r s e
    exact h r (s+1) (by rw [Nat.add_succ, e])

theorem basis_recovery (e : x+y = n) :
    total (layer n) (fun p => f p.1 p.2 * basis p.2 x y) = f x y := by
  induction n generalizing x y f with
  | zero =>
    cases y with
    | zero => change x = 0 at e; subst x; exact (iadd_zero _).trans (imul_one _)
    | succ y => exact False.elim (Nat.noConfusion e)
  | succ n ih =>
    rw [layer_sum]
    cases y with
    | zero =>
      change x = n+1 at e
      subst x
      change f (n+1) 0*1 + total (layer n) (fun p => f p.1 (p.2+1)*0) = _
      rw [imul_one, total_congr (layer n) (fun p => imul_zero (f p.1 (p.2+1))),
        total_zero, iadd_zero]
    | succ y =>
      change f (n+1) 0*0 + total (layer n) (fun p => f p.1 (p.2+1)*basis p.2 x y) = _
      rw [imul_zero, izero_add]
      exact ih (right f) x y (Nat.succ.inj e)

theorem transform_total {I : Type} (is : List I) (F : I → Profile) :
    transform t (fun i j => total is (fun p => F p i j)) x y =
      total is (fun p => transform t (F p) x y) := by
  induction is with
  | nil => exact transform_zero _ _ _
  | cons p l ih =>
    change transform t (fun i j => F p i j + total l (fun q => F q i j)) x y =
      transform t (F p) x y + _
    rw [transform_add, ih]

def action (t : Int) (n : Nat) (f : Profile) : Profile :=
  fun x y => total (layer n) (fun p => f p.1 p.2 * K t p.2 x y)

theorem matrix_action (h : x+y = n) : action t n f x y = transform t f x y := by
  unfold action
  let z : Point → Profile := fun p i j => f p.1 p.2 * basis p.2 i j
  refine Eq.trans (total_congr _ (fun p =>
    (transform_scale (f p.1 p.2) t (basis p.2) x y).symm)) ?_
  refine Eq.trans (transform_total t x y (layer n) z).symm ?_
  exact transform_layer t x y (fun i j e => basis_recovery f n i j (e.trans h))

/-- This covers the 2×2, 3×3, 4×4 and 5×5 blocks at n = 1, 2, 3 and 4,
and every higher degree by the same argument. -/
theorem matrix_square (h : x+y = n) :
    action t n (action t n f) x y = power (1+t) n * f x y := by
  rw [matrix_action _ _ _ _ _ h, transform_layer t x y
    (fun i j e => matrix_action t f n i j (e.trans h)), involution_layer _ _ _ _ _ h]

def choose : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n (j+1) + choose n j

def valency (t : Int) (n j : Nat) := choose n j * power t j

theorem valency_step :
    valency t (n+1) (j+1) = valency t n (j+1) + t * valency t n j := by
  unfold valency
  rw [choose, iadd_mul, power, ← imul_assoc _ t, ← imul_assoc _ t,
    imul_comm (choose n j), imul_assoc t]

theorem K_origin : K t j n 0 = valency t n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (izero_mul _).symm
  | succ n ih =>
    cases j with
    | zero => exact K_zero _ _ _
    | succ j => rw [K_agree, ih, ih, valency_step]

theorem K_endpoint : K t j 0 n = valency (-1) n j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact (izero_mul _).symm
  | succ n ih =>
    cases j with
    | zero => exact K_zero _ _ _
    | succ j =>
      rw [K_differ, ih, ih, valency_step, ineg_mul, ione_mul, Int.sub_eq_add_neg]

theorem K_generating_function :
    total (layer (x+y)) (fun p => monomial a b p.1 p.2 * K t p.2 x y) =
      monomial (a+t*b) (a-b) x y :=
  (matrix_action t (monomial a b) _ x y rfl).trans (transform_monomial _ _ _ _ _)

theorem weighted_sum :
    total (layer n) (fun p => f p.1 p.2 * valency t n p.2) = measure t n f := by
  refine Eq.trans (total_congr _ (fun p => congrArg (f p.1 p.2 * ·)
    (K_origin t n p.2).symm)) ?_
  exact matrix_action t f n n 0 rfl

theorem shifted_sweep :
    sweep t n f x y = measure t n (fun i j => f (x+i) (y+j)) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [sweep_front, measure_split]
    unfold acquire left right
    rw [ih, ih]
    have h : measure t n (fun i j => f (x+1+i) (y+j)) =
        measure t n (fun i j => f (x+(i+1)) (y+j)) := by
      apply transform_congr
      intro i j
      rw [Nat.succ_add, Nat.add_succ]
    rw [h]
    apply congrArg (_ + ·)
    apply congrArg (t * ·)
    apply transform_congr
    intro i j
    rw [Nat.succ_add, Nat.add_succ]; rfl

/-- Choose r positions among x agreements and s among y disagreements.
Only r+s=j survives, with sign (−1)ˢ and multiplicity (q−1)ʳ. -/
theorem K_binomial :
    K t j x y =
      total (layer x) (fun p =>
        total (layer y) (fun q =>
          delta j (p.2+q.2) * (choose y q.2 * power (-1) q.2)) *
            (choose x p.2 * power t p.2)) := by
  change measure t x (sweep (-1) y (basis j)) = _
  rw [← weighted_sum]
  apply total_congr
  intro p
  rw [shifted_sweep, ← weighted_sum]
  rfl

theorem binomial_theorem :
    total (layer n) (fun p => monomial a b p.1 p.2 * valency t n p.2) =
      power (a+t*b) n :=
  (weighted_sum t (monomial a b) n).trans (measure_monomial _ _ _ _)

theorem valency_mass :
    total (layer n) (fun p => valency t n p.2) = power (1+t) n := by
  have h := weighted_sum t (fun _ _ => 1) n
  rw [total_congr (layer n) (fun p => ione_mul (valency t n p.2)), measure_total] at h
  exact h

theorem basis_product :
    pairing t n (basis j) (basis k) = delta j k * valency t n j := by
  rw [← K_origin]
  unfold pairing measure K
  rw [← transform_scale]
  apply transform_congr
  intro r s
  unfold basis
  by_cases e : j = s
  · subst s
    rw [delta_self, ione_mul, imul_one]
    by_cases h : j = k
    · subst k; rfl
    · rw [delta_ne _ _ h, delta_ne _ _ (fun u => h u.symm)]
  · rw [delta_ne _ _ e, izero_mul, imul_zero]

theorem orthogonality :
    pairing t n (K t j) (K t k) = power (1+t) n * (delta j k * valency t n j) := by
  unfold K
  rw [weighted_orthogonality, basis_product]

theorem K_norm :
    total (layer n) (fun p => (K t j p.1 p.2 * K t j p.1 p.2) * valency t n p.2) =
      power (1+t) n * valency t n j := by
  refine Eq.trans (weighted_sum t (fun r s => K t j r s * K t j r s) n) ?_
  change pairing t n (K t j) (K t j) = _
  rw [orthogonality, delta_self, ione_mul]

theorem K_orthogonal (h : j ≠ k) :
    total (layer n) (fun p => (K t j p.1 p.2 * K t k p.1 p.2) * valency t n p.2) = 0 := by
  refine Eq.trans (weighted_sum t (fun r s => K t j r s * K t k r s) n) ?_
  change pairing t n (K t j) (K t k) = _
  rw [orthogonality, delta_ne _ _ h, izero_mul, imul_zero]

/-! ## MacWilliams duality

The matrix entries Kⱼ(i) act on a distribution A by summing over i.
The raw dual has the scale factor |C| still in it. -/

def integrate (n : Nat) (A f : Profile) :=
  total (layer n) (fun p => A p.1 p.2 * f p.1 p.2)

def dual (t : Int) (n : Nat) (A : Profile) : Profile :=
  fun _ j => integrate n A (K t j)

def weightEnumerator (n : Nat) (A : Profile) (u v : Int) :=
  integrate n A (monomial u v)

def mass (n : Nat) (A : Profile) := total (layer n) (fun p => A p.1 p.2)

variable (A B : Profile)

theorem integrate_comm : integrate n A f = integrate n f A :=
  total_congr _ (fun _ => imul_comm _ _)

theorem integrate_scale :
    integrate n (fun i j => a*A i j) f = a*integrate n A f := by
  unfold integrate
  rw [← total_scale]
  exact total_congr _ (fun _ => imul_assoc _ _ _)

theorem integrate_congr {f g : Profile} (h : ∀ i j, i+j=n → f i j = g i j) :
    integrate n A f = integrate n A g :=
  layer_congr n (fun i j e => congrArg (A i j * ·) (h i j e))

theorem integrate_basis (h : x+y=n) : integrate n A (basis y) = A x y := by
  unfold integrate
  refine Eq.trans (total_congr _ (fun p => congrArg (A p.1 p.2 * ·)
    (show basis y p.1 p.2 = basis p.2 x y from ?_))) (basis_recovery A n x y h)
  by_cases e : y = p.2
  · rw [e]; rfl
  · exact (delta_ne _ _ e).trans (delta_ne _ _ (fun r => e r.symm)).symm

theorem integrate_constant :
    integrate n A (fun _ _ => 1) = mass n A :=
  total_congr _ (fun _ => imul_one _)

theorem dual_at_zero : dual t n A x 0 = mass n A := by
  unfold dual
  exact (integrate_congr n A (fun i j _ => K_zero t i j)).trans (integrate_constant _ _)

theorem dual_scale :
    dual t n (fun i j => a*A i j) x y = a*dual t n A x y :=
  integrate_scale a _ n A

theorem dual_add :
    dual t n (fun i j => A i j + B i j) x y = dual t n A x y + dual t n B x y := by
  unfold dual integrate
  rw [← total_add]
  exact total_congr _ (fun _ => iadd_mul _ _ _)

theorem total_exchange {I J : Type} (is : List I) (js : List J) (F : I → J → Int) :
    total is (fun i => total js (F i)) = total js (fun j => total is (fun i => F i j)) := by
  induction is with
  | nil => exact (total_zero js).symm
  | cons i l ih =>
    change total js (F i) + total l (fun r => total js (F r)) =
      total js (fun j => F i j + total l (fun r => F r j))
    rw [ih, total_add]

theorem dual_adjoint :
    integrate n (dual t n A) f = integrate n A (transform t f) := by
  refine Eq.trans ?_ (integrate_congr n A (fun i j e => matrix_action t f n i j e))
  unfold integrate dual action
  rw [total_congr (layer n) (fun p => imul_comm (integrate n A (K t p.2)) (f p.1 p.2))]
  unfold integrate
  let F (p q : Point) := f p.1 p.2 * (A q.1 q.2 * K t p.2 q.1 q.2)
  refine Eq.trans (total_congr _ (fun p => (total_scale _ _ _).symm)) ?_
  refine Eq.trans (total_exchange (layer n) (layer n) F) ?_
  apply total_congr
  intro q
  rw [← total_scale]
  apply total_congr
  intro p
  unfold F
  rw [← imul_assoc, imul_comm (f _ _), imul_assoc]

theorem dual_involution (h : x+y=n) :
    dual t n (dual t n A) x y = power (1+t) n * A x y := by
  change integrate n (dual t n A) (transform t (basis y)) = _
  rw [dual_adjoint, integrate_congr n A (fun i j e =>
    involution_layer t (basis y) n i j e), integrate_comm, integrate_scale,
    integrate_comm _ n (basis y), integrate_basis n x y A h]

theorem dual_mass : mass n (dual t n A) = power (1+t) n * A n 0 :=
  (dual_at_zero t n n (dual t n A)).symm.trans (dual_involution t n n 0 A rfl)

theorem dual_neutral :
    dual t n (basis 0) x y = valency t n y := by
  unfold dual
  rw [integrate_comm, integrate_basis n n 0 _ rfl, K_origin]

theorem dual_full_space (h : x+y=n) :
    dual t n (fun _ k => valency t n k) x y = power (1+t) n * basis 0 x y := by
  refine Eq.trans ?_ (dual_involution t n x y (basis 0) h)
  unfold dual integrate
  exact total_congr _ (fun p => congrArg (· * K t y p.1 p.2) (dual_neutral t n p.1 p.2).symm)

theorem shell_reciprocity (e : x+y=n) (r : m+j=n) :
    K t j x y * valency t n y = K t y m j * valency t n j := by
  have h := weighted_adjoint t (basis j) (basis y) n
  rw [pairing_comm] at h
  have d : ∀ u v (g : Profile), u+v=n →
      pairing t n (basis v) g = g u v * valency t n v := by
    intro u v g hu
    change measure t n (fun i k => basis v i k * g i k) = _
    rw [← weighted_sum]
    refine Eq.trans ?_ (integrate_basis n u v (fun i k => g i k * valency t n k) hu)
    exact total_congr _ (fun p => (imul_assoc _ _ _).trans (imul_comm _ _))
  rw [d x y _ e, d m j _ r] at h
  exact h

theorem enumerator_scale :
    weightEnumerator n (fun i j => t*A i j) a b = t*weightEnumerator n A a b :=
  integrate_scale _ _ _ _

theorem enumerator_homogeneous :
    weightEnumerator n A (t*a) (t*b) = power t n * weightEnumerator n A a b := by
  unfold weightEnumerator
  rw [integrate_congr n A (g := fun i j => power t n * monomial a b i j)
    (fun i j e => by rw [monomial_scale, e]), integrate_comm, integrate_scale, integrate_comm]

theorem enumerator_mass : weightEnumerator n A 1 1 = mass n A := by
  refine Eq.trans (integrate_congr n A ?_) (integrate_constant n A)
  intro i j _
  unfold monomial
  rw [power_one, power_one, imul_one]

theorem enumerator_dual :
    weightEnumerator n (dual t n A) a b = weightEnumerator n A (a+t*b) (a-b) := by
  unfold weightEnumerator
  rw [dual_adjoint]
  exact integrate_congr n A (fun i j _ => transform_monomial a b t i j)

/-- A coefficient certificate at scale M = |C| implies the homogeneous
MacWilliams identity at every pair of integer arguments. -/
def DualPair (t M : Int) (n : Nat) (A B : Profile) :=
  ∀ r s, r+s=n → dual t n A r s = M*B r s

variable (M N : Int)

theorem dual_evaluation (h : DualPair t M n A B) :
    integrate n A (transform t f) = M*integrate n B f := by
  rw [← dual_adjoint, ← integrate_scale, integrate_comm, integrate_comm _ n (fun i j => M*B i j)]
  exact integrate_congr n f h

theorem macWilliams (h : DualPair t M n A B) :
    M * weightEnumerator n B a b = weightEnumerator n A (a+t*b) (a-b) := by
  rw [← enumerator_dual]
  exact (dual_evaluation t (monomial a b) n A B M h).symm.trans (dual_adjoint _ _ _ _).symm

theorem dual_cardinality (h : DualPair t M n A B) (unit : A n 0 = 1) :
    M * mass n B = power (1+t) n := by
  have e := dual_evaluation t (fun _ _ => 1) n A B M h
  rw [← dual_adjoint, integrate_constant, integrate_constant, dual_mass, unit, imul_one] at e
  exact e.symm

theorem dual_reverse (h : DualPair t M n A B) (size : M*N = power (1+t) n)
    (nz : M ≠ 0) : DualPair t N n B A := by
  intro i j e
  apply imul_cancel_ne_zero_af nz
  rw [← imul_assoc, size, ← dual_involution t n i j A e, ← dual_scale]
  change integrate n (fun r s => M*B r s) (K t j) = integrate n (dual t n A) (K t j)
  rw [integrate_comm, integrate_comm _ n (dual t n A)]
  exact integrate_congr n _ (fun r s w => (h r s w).symm)

/-! ## MacWilliams from translation closure for binary linear codes

A character is the sign of the mod-two dot product. Summing over
all test words factors by coordinates. Summing over the code first
isolates its orthogonal complement.
-/

abbrev Word := List Bool

def wordsOf : Nat → List Word
  | 0 => [[]]
  | n+1 => (wordsOf n).map (false :: ·) ++ (wordsOf n).map (true :: ·)

def wordWeight (a b : Int) : Word → Int
  | [] => 1
  | false :: w => a * wordWeight a b w
  | true :: w => b * wordWeight a b w

def character : Word → Word → Int
  | [], _ => 1
  | _ :: _, [] => 1
  | false :: w, _ :: v => character w v
  | true :: w, false :: v => character w v
  | true :: w, true :: v => -character w v

def translate : Word → Word → Word
  | [], v => v
  | w, [] => w
  | i :: w, j :: v => (i ^^ j) :: translate w v

variable (u v w : Word) (code : List Word)

theorem character_sign : character u v = 1 ∨ character u v = -1 := by
  induction u generalizing v with
  | nil => exact Or.inl rfl
  | cons i u ih =>
    cases v with
    | nil => exact Or.inl rfl
    | cons j v =>
      cases i with
      | false => exact ih v
      | true =>
        cases j with
        | false => exact ih v
        | true =>
          change -character u v = 1 ∨ -character u v = -1
          cases ih v with
          | inl h => exact Or.inr (congrArg Neg.neg h)
          | inr h => exact Or.inl ((congrArg Neg.neg h).trans (ineg_neg _))

theorem character_translate :
    character (translate u v) w = character u w * character v w := by
  induction u generalizing v w with
  | nil => exact (ione_mul _).symm
  | cons i u ih =>
    cases v with
    | nil => exact (imul_one _).symm
    | cons j v =>
      cases w with
      | nil => rfl
      | cons k w =>
        have h := ih v w
        cases k with
        | false => cases i <;> cases j <;> exact h
        | true =>
          cases i <;> cases j
          · exact h
          · exact (congrArg Neg.neg h).trans (imul_neg _ _).symm
          · exact (congrArg Neg.neg h).trans (ineg_mul _ _).symm
          · change character (translate u v) w = -character u w * -character v w
            rw [h, ineg_mul, imul_neg, ineg_neg]

theorem words_split (F : Word → Int) :
    total (wordsOf (n+1)) F =
      total (wordsOf n) (fun v => F (false :: v)) +
      total (wordsOf n) (fun v => F (true :: v)) := by
  have append : ∀ l m : List Word, total (l++m) F = total l F + total m F := by
    intro l m
    induction l with
    | nil => exact (izero_add _).symm
    | cons w l ih =>
      exact (congrArg (F w + ·) ih).trans (iadd_assoc _ _ _).symm
  have prepend : ∀ (b : Bool) (l : List Word),
      total (l.map (b :: ·)) F = total l (fun v => F (b :: v)) := by
    intro b l
    induction l with
    | nil => rfl
    | cons w l ih => exact congrArg (F (b :: w) + ·) ih
  rw [wordsOf, append, prepend, prepend]

private theorem add_pair {a b c d : Int} (h : a = b) (g : c = d) : a+c = b+d := by
  rw [h,g]

theorem character_enumerator :
    total (wordsOf u.length) (fun v => character u v * wordWeight a b v) =
      wordWeight (a+b) (a-b) u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.length_cons, words_split]
    have h : ∀ c : Int, total (wordsOf u.length)
        (fun v => character u v * (c * wordWeight a b v)) =
          c * wordWeight (a+b) (a-b) u := by
      intro c
      rw [← ih, ← total_scale]
      apply total_congr
      intro v
      rw [← imul_assoc, imul_comm (character _ _), imul_assoc]
    cases i with
    | false =>
      rw [wordWeight, iadd_mul]
      exact add_pair (h a) (h b)
    | true =>
      rw [wordWeight, isub_mul, Int.sub_eq_add_neg]
      refine add_pair (h a) ?_
      have r := h (-b)
      rw [ineg_mul] at r
      refine Eq.trans (total_congr _ ?_) r
      intro v
      change -character u v * (b*wordWeight a b v) =
        character u v * (-b*wordWeight a b v)
      rw [ineg_mul, ineg_mul, imul_neg]

def orthogonal : List Word → Word → Bool
  | [], _ => true
  | c :: cs, v => if character c v = 1 then orthogonal cs v else false

def restrictTo (p : Word → Bool) : List Word → List Word
  | [] => []
  | w :: ws => if p w then w :: restrictTo p ws else restrictTo p ws

def annihilator (n : Nat) (code : List Word) := restrictTo (orthogonal code) (wordsOf n)

/-- Every codeword acts as a permutation of the code. -/
def TranslationClosed (code : List Word) := ∀ u, u ∈ code → ∀ F : Word → Int,
  total code (fun w => F (translate u w)) = total code F

theorem in_annihilator (h : orthogonal code v = true) :
    total code (fun u => character u v) = Int.ofNat code.length := by
  induction code with
  | nil => rfl
  | cons u l ih =>
    rw [orthogonal] at h
    by_cases e : character u v = 1
    · rw [ite_eq_left e] at h
      change character u v + total l _ = Int.ofNat l.length + 1
      rw [e, ih h, iadd_comm]
    · rw [ite_eq_right e] at h
      exact False.elim (Bool.noConfusion h)

theorem negative_witness (h : orthogonal code v = false) :
    ∃ u, u ∈ code ∧ character u v = -1 := by
  induction code with
  | nil => exact False.elim (Bool.noConfusion h)
  | cons u l ih =>
    rw [orthogonal] at h
    by_cases e : character u v = 1
    · rw [ite_eq_left e] at h
      obtain ⟨w, hw, ew⟩ := ih h
      exact ⟨w,.tail _ hw,ew⟩
    · exact ⟨u,.head _,(character_sign u v).resolve_left e⟩

theorem character_cancellation (closed : TranslationClosed code)
    (h : orthogonal code v = false) :
    total code (fun u => character u v) = 0 := by
  obtain ⟨c,hc,e⟩ := negative_witness v code h
  have r := closed c hc (fun u => character u v)
  rw [total_congr code (fun u => character_translate c u v), total_scale, e,
    ineg_mul, ione_mul] at r
  apply imul_cancel_ne_zero_af (k := 2) (by decide)
  rw [itwo_mul, imul_zero]
  exact (congrArg (· + total code (fun u => character u v)) r.symm).trans (iadd_neg_left _)

theorem code_projector (closed : TranslationClosed code) (space : List Word)
    (F : Word → Int) :
    total space (fun v => F v * total code (fun u => character u v)) =
      Int.ofNat code.length * total (restrictTo (orthogonal code) space) F := by
  induction space with
  | nil => exact (imul_zero _).symm
  | cons v l ih =>
    change F v * total code (fun u => character u v) + total l _ = _
    rw [ih, restrictTo]
    cases e : orthogonal code v with
    | true =>
      rw [ite_eq_left rfl, in_annihilator v code e, imul_comm (F v)]
      exact (imul_add _ _ _).symm
    | false =>
      rw [ite_eq_right (by decide), character_cancellation v code closed e, imul_zero, izero_add]

theorem binary_macWilliams (closed : TranslationClosed code)
    (lengths : ∀ u, u ∈ code → u.length = n) :
    Int.ofNat code.length * total (annihilator n code) (wordWeight a b) =
      total code (wordWeight (a+b) (a-b)) := by
  unfold annihilator
  rw [← code_projector code closed]
  let F (v u : Word) := wordWeight a b v * character u v
  refine Eq.trans (total_congr _ (fun v => (total_scale _ _ _).symm)) ?_
  refine Eq.trans (total_exchange (wordsOf n) code F) ?_
  clear closed
  induction code with
  | nil => rfl
  | cons u l ih =>
    refine add_pair ?_ (ih (fun w hw => lengths w (.tail _ hw)))
    rw [← lengths u (.head _), ← character_enumerator a b u]
    exact total_congr _ (fun _ => imul_comm _ _)

/-! ## Delsarte's linear program

Integrating the test polynomial against A can only lower its value at
distance zero. Passing to the dual makes every nonconstant contribution
nonnegative. Both inequalities use the same finite index set.
-/

theorem layer_le {F G : Point → Int} (h : ∀ r s, r+s=n → F (r,s) ≤ G (r,s)) :
    total (layer n) F ≤ total (layer n) G := by
  induction n generalizing F G with
  | zero => exact iadd_le_iadd_af (h 0 0 rfl) (ile_refl_af _)
  | succ n ih =>
    rw [layer_sum, layer_sum]
    apply iadd_le_iadd_af (h (n+1) 0 rfl)
    apply ih
    intro r s e
    exact h r (s+1) (by rw [Nat.add_succ, e])

theorem integrate_nonnegative
    (h : ∀ i j, i+j=n → 0 ≤ A i j * f i j) : 0 ≤ integrate n A f := by
  rw [← total_zero (layer n)]
  exact layer_le n h

theorem integrate_le {f g : Profile} (h : ∀ i j, i+j=n → A i j*f i j ≤ A i j*g i j) :
    integrate n A f ≤ integrate n A g :=
  layer_le n h

theorem origin_only :
    integrate n (basis 0) f = f n 0 :=
  (integrate_comm _ _ _).trans (integrate_basis n n 0 f rfl)

theorem integrate_lower (h : ∀ i j, i+j=n → 0<j → 0 ≤ A i j*f i j) :
    A n 0*f n 0 ≤ integrate n A f := by
  rw [← origin_only (fun i j => A i j*f i j) n]
  apply layer_le
  intro i j e
  cases j with
  | zero => rw [show basis 0 i 0 = 1 from rfl, ione_mul]; exact ile_refl_af _
  | succ j =>
    rw [show basis 0 i (j+1) = 0 from rfl, izero_mul]
    exact h i _ e (Nat.succ_pos _)

theorem integrate_upper (h : ∀ i j, i+j=n → 0<j → A i j*f i j ≤ 0) :
    integrate n A f ≤ A n 0*f n 0 := by
  rw [← origin_only (fun i j => A i j*f i j) n]
  apply layer_le
  intro i j e
  cases j with
  | zero => rw [show basis 0 i 0 = 1 from rfl, ione_mul]; exact ile_refl_af _
  | succ j =>
    rw [show basis 0 i (j+1) = 0 from rfl, izero_mul]
    exact h i _ e (Nat.succ_pos _)

theorem mass_at_least_one (unit : A n 0=1) (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j) :
    1 ≤ mass n A := by
  have e := integrate_lower (fun _ _ => 1) n A (fun i j w z => by
    rw [imul_one]; exact ha i j w z)
  rw [integrate_constant, unit, imul_one] at e
  exact e

variable (d : Nat)

def MinDistance (n d : Nat) (A : Profile) :=
  ∀ i j, i+j=n → 0<j → j<d → A i j=0

theorem forbidden_support (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j)
    (hf : ∀ i j, i+j=n → d≤j → f i j ≤ 0)
    (e : x+y=n) (hy : 0<y) : A x y * f x y ≤ 0 := by
  cases Nat.lt_or_ge y d with
  | inl h => rw [gap x y e hy h, izero_mul]; exact ile_refl_af _
  | inr h =>
    have r := imul_le_left (ha x y e hy) (hf x y e h)
    rw [imul_zero] at r
    exact r

theorem delsarte_primal (unit : A n 0=1) (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j)
    (hf : ∀ i j, i+j=n → d≤j → transform t f i j ≤ 0) :
    integrate n A (transform t f) ≤ transform t f n 0 := by
  have e := integrate_upper (transform t f) n A
    (fun i j => forbidden_support (transform t f) n i j A d gap ha hf)
  rw [unit, ione_mul] at e
  exact e

theorem delsarte_dual (hb : ∀ i j, i+j=n → 0<j → 0 ≤ dual t n A i j)
    (hc : ∀ i j, i+j=n → 0<j → 0 ≤ f i j) :
    f n 0 * mass n A ≤ integrate n A (transform t f) := by
  have e := integrate_lower f n (dual t n A)
    (fun i j w z => imul_nonneg_af (hb i j w z) (hc i j w z))
  rw [dual_at_zero, imul_comm, dual_adjoint] at e
  exact e

theorem delsarte_bound (unit : A n 0=1) (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j)
    (hf : ∀ i j, i+j=n → d≤j → transform t f i j ≤ 0)
    (hb : ∀ i j, i+j=n → 0<j → 0 ≤ dual t n A i j)
    (hc : ∀ i j, i+j=n → 0<j → 0 ≤ f i j) :
    f n 0 * mass n A ≤ transform t f n 0 :=
  ile_trans_af (delsarte_dual t f n A hb hc) (delsarte_primal t f n A d unit gap ha hf)

private theorem positive_from_one {a : Int} (h : 1 ≤ a) : 0 < a := by
  obtain ⟨m,e⟩ := (izdiff_le_iff_nonneg _ _).mp h
  rw [e]
  exact ilt_add_pos_nonneg ((ilt_iff_exists_succ _ _).mpr ⟨0,rfl⟩) (ile_nonneg_ofNat _)

theorem delsarte_lp (h₀ : 0 < f n 0) (unit : A n 0=1) (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j)
    (hf : ∀ i j, i+j=n → d≤j → transform t f i j ≤ 0)
    (hb : ∀ i j, i+j=n → 0<j → 0 ≤ dual t n A i j)
    (hc : ∀ i j, i+j=n → 0<j → 0 ≤ f i j) :
    0 < f n 0 * mass n A ∧ f n 0 * mass n A ≤ transform t f n 0 :=
  ⟨imul_pos_af h₀ (positive_from_one (mass_at_least_one n A unit ha)),
   delsarte_bound t f n A d unit gap ha hf hb hc⟩

theorem delsarte_equality (unit : A n 0=1) (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j)
    (hf : ∀ i j, i+j=n → d≤j → transform t f i j ≤ 0)
    (hb : ∀ i j, i+j=n → 0<j → 0 ≤ dual t n A i j)
    (hc : ∀ i j, i+j=n → 0<j → 0 ≤ f i j)
    (tight : f n 0 * mass n A = transform t f n 0) :
    integrate n A (transform t f) = f n 0 * mass n A := by
  have p := delsarte_primal t f n A d unit gap ha hf
  rw [← tight] at p
  exact ile_antisymm p (delsarte_dual t f n A hb hc)

/-! ## Plotkin's bound from the first dual coordinate -/

def moment (n : Nat) (A : Profile) := integrate n A (fun _ j => Int.ofNat j)

theorem integrate_difference :
    integrate n A (fun i j => f i j - g i j) = integrate n A f - integrate n A g := by
  rw [integrate_comm, integrate_comm f n A, integrate_comm g n A]
  unfold integrate
  generalize layer n = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (f p.1 p.2 - g p.1 p.2) * A p.1 p.2 + total l _ =
      (f p.1 p.2 * A p.1 p.2 + total l _) - (g p.1 p.2 * A p.1 p.2 + total l _)
    rw [ih, isub_mul, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      ineg_add, iadd_four_swap]

theorem dual_first :
    dual t n A x 1 = t*Int.ofNat n*mass n A - (1+t)*moment n A := by
  unfold dual
  rw [integrate_congr n A (g := fun _ j => t*Int.ofNat n-(1+t)*Int.ofNat j)
    (fun i j e => by rw [K_one, eigen_distance, e]), integrate_difference,
    integrate_comm (fun _ _ => t*Int.ofNat n), integrate_comm (fun _ j => (1+t)*Int.ofNat j),
    integrate_scale (1+t)]
  have h : integrate n (fun _ _ => t*Int.ofNat n) A = t*Int.ofNat n * mass n A := by
    exact total_scale (layer n) _ _
  rw [h, integrate_comm]
  rfl

private theorem cast_le {i j : Nat} (h : i ≤ j) : Int.ofNat i ≤ Int.ofNat j := by
  induction h with
  | refl => exact ile_refl_af _
  | step h ih =>
    apply ile_trans_af ih
    exact (izdiff_le_iff_nonneg _ _).mpr ⟨1,rfl⟩

theorem moment_floor (unit : A n 0=1) (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j) :
    Int.ofNat d * (mass n A - 1) ≤ moment n A := by
  have E : integrate n A (fun _ j => Int.ofNat j - Int.ofNat d) =
      moment n A - Int.ofNat d*mass n A := by
    rw [integrate_difference, integrate_comm (fun _ _ => Int.ofNat d)]
    exact congrArg (moment n A - ·) (total_scale (layer n) _ _)
  have p := integrate_lower (fun _ j => Int.ofNat j - Int.ofNat d) n A
    (fun i j e z => by
      cases Nat.lt_or_ge j d with
      | inl h => rw [gap i j e z h, izero_mul]; exact ile_refl_af _
      | inr h => exact imul_nonneg_af (ha _ _ e z) (isub_nonneg_of_le (cast_le h)))
  rw [E, unit, ione_mul] at p
  have u := iadd_le_iadd_af (ile_refl_af (Int.ofNat d*mass n A)) p
  rw [iadd_comm (Int.ofNat d*mass n A) (moment _ _ - _), Int.sub_eq_add_neg,
    Int.sub_eq_add_neg, iadd_assoc (moment _ _), iadd_neg_left, iadd_zero,
    show Int.ofNat 0 = (0:Int) from rfl, izero_add] at u
  rw [imul_sub, imul_one]
  exact u

theorem moment_ceiling (hb : 0 ≤ dual t n A n 1) :
    (1+t)*moment n A ≤ t*Int.ofNat n*mass n A := by
  rw [dual_first] at hb
  exact ile_of_sub_nonneg hb

theorem plotkin (ht : 0 ≤ 1+t) (unit : A n 0=1) (gap : MinDistance n d A)
    (ha : ∀ i j, i+j=n → 0<j → 0 ≤ A i j) (hb : 0 ≤ dual t n A n 1) :
    ((1+t)*Int.ofNat d - t*Int.ofNat n)*mass n A ≤ (1+t)*Int.ofNat d := by
  have e := ile_trans_af (imul_le_left ht (moment_floor n A d unit gap ha))
    (moment_ceiling t n A hb)
  apply ile_of_sub_nonneg
  rw [show (1+t)*Int.ofNat d-((1+t)*Int.ofNat d - t*Int.ofNat n)*mass n A =
      t*Int.ofNat n*mass n A - (1+t)*(Int.ofNat d*(mass n A-1)) from
    poly_eq_of_norm (values [1+t,Int.ofNat d,t*Int.ofNat n,mass n A])
      (var 0*var 1-(var 0*var 1-var 2)*var 3) (var 2*var 3-var 0*(var 1*(var 3-1))) rfl]
  exact isub_nonneg_of_le e

/-! ## Singleton by puncturing

Delete r = d−1 coordinates and label each remaining word by an integer
below qᵏ. Agreement of labels bounds the original distance by r, so two
positions in a separated list cannot contribute to the same fibre.
-/

def indices : Nat → List Nat
  | 0 => []
  | n+1 => n :: indices n

theorem indices_mass : total (indices n) (fun _ => 1) = Int.ofNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1 + total (indices n) _ = Int.ofNat n + 1
    rw [ih, iadd_comm]

theorem indices_outside (h : n ≤ j) : total (indices n) (delta j) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change delta j n + total (indices n) _ = 0
    rw [delta_ne j n (fun e => by subst j; exact Nat.lt_irrefl n h), izero_add]
    exact ih (Nat.le_of_succ_le h)

theorem indices_inside (h : j < n) : total (indices n) (delta j) = 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    change delta j n + total (indices n) _ = 1
    by_cases e : j = n
    · subst j; rw [delta_self, indices_outside _ _ (Nat.le_refl n), iadd_zero]
    · rw [delta_ne _ _ e, izero_add]
      exact ih ((Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).resolve_right e)

variable {W : Type} (words : List W) (label : W → Nat) (distance : W → W → Nat)

def separated (dist : W → W → Nat) (r : Nat) : List W → Prop
  | [] => True
  | u :: rest => (∀ v, v ∈ rest → r < dist u v) ∧ separated dist r rest

def fibre (words : List W) (label : W → Nat) (k : Nat) :=
  total words (fun w => delta (label w) k)

theorem empty_fibre (h : ∀ u, u ∈ words → label u ≠ j) :
    fibre words label j = 0 := by
  induction words with
  | nil => rfl
  | cons u l ih =>
    change delta (label u) j + fibre l label j = _
    rw [delta_ne _ _ (h u (.head _)), izero_add]
    exact ih (fun v hv => h v (.tail _ hv))

theorem fibre_bound (gap : separated distance d words)
    (agree : ∀ u v, label u = label v → distance u v ≤ d) :
    fibre words label j ≤ 1 := by
  induction words with
  | nil => exact ile_nonneg_ofNat 1
  | cons u l ih =>
    change delta (label u) j + fibre l label j ≤ 1
    by_cases e : label u = j
    · have h : ∀ v, v ∈ l → label v ≠ j :=
        fun v hv w => Nat.not_le_of_gt (gap.1 v hv) (agree u v (e.trans w.symm))
      rw [e, delta_self, empty_fibre j l label h, iadd_zero]
      exact ile_refl_af _
    · rw [delta_ne _ _ e, izero_add]
      exact ih gap.2

theorem census (h : ∀ w, w ∈ words → label w < n) :
    total (indices n) (fibre words label) = Int.ofNat words.length := by
  unfold fibre
  rw [total_exchange (indices n) words (fun j w => delta (label w) j)]
  induction words with
  | nil => rfl
  | cons u l ih =>
    change total (indices n) (delta (label u)) + total l _ = Int.ofNat l.length + 1
    rw [indices_inside n _ (h u (.head _)), ih (fun v hv => h v (.tail _ hv)), iadd_comm]

theorem singleton (q : Nat) (gap : separated distance d words)
    (agree : ∀ u v, label u = label v → distance u v ≤ d)
    (fits : ∀ u, u ∈ words → label u < q^k) :
    Int.ofNat words.length ≤ Int.ofNat (q^k) := by
  rw [← census _ _ _ fits, ← indices_mass]
  exact total_mono (indices (q^k)) (fun i => fibre_bound i d words label distance gap agree)

/-! ## Griesmer's sum from residual codes

A ceiling is the least nonnegative multiplier that covers the dividend.
The recursive calculation below avoids needing any division lemmas. -/

variable (q r : Nat)

def ceiling (q : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if d+1 ≤ q*ceiling q d then ceiling q d else ceiling q d + 1

theorem ceiling_covers (hq : 0 < q) : d ≤ q*ceiling q d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [ceiling]
    by_cases e : d+1 ≤ q*ceiling q d
    · rw [ite_eq_left e]; exact e
    · rw [ite_eq_right e, Nat.mul_succ]
      exact Nat.add_le_add ih hq

theorem ceiling_minimal (h : d ≤ q*r) : ceiling q d ≤ r := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have w := ih (Nat.le_of_succ_le h)
    rw [ceiling]
    by_cases e : d+1 ≤ q*ceiling q d
    · rw [ite_eq_left e]; exact w
    · rw [ite_eq_right e]
      cases Nat.lt_or_eq_of_le w with
      | inl u => exact u
      | inr u => exact False.elim (e (by rw [u]; exact h))

theorem ceiling_monotone (hq : 0 < q) (h : d ≤ n) : ceiling q d ≤ ceiling q n :=
  ceiling_minimal d q _ (Nat.le_trans h (ceiling_covers n q hq))

theorem ceiling_one : ceiling 1 d = d := by
  apply Nat.le_antisymm
  · exact ceiling_minimal _ _ _ (by rw [Nat.one_mul]; exact Nat.le_refl _)
  · have h := ceiling_covers d 1 (Nat.succ_pos 0)
    rw [Nat.one_mul] at h
    exact h

private theorem product_assoc (i j k : Nat) : i*(j*k) = (i*j)*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Nat.mul_add, ih, Nat.mul_succ]

theorem ceiling_compose (hq : 0 < q) (hr : 0 < r) :
    ceiling q (ceiling r d) = ceiling (r*q) d := by
  apply Nat.le_antisymm
  · apply ceiling_minimal
    apply ceiling_minimal
    rw [product_assoc]
    exact ceiling_covers _ _ (Nat.mul_pos hr hq)
  · apply ceiling_minimal
    rw [← product_assoc]
    exact Nat.le_trans (ceiling_covers d r hr)
      (Nat.mul_le_mul_left r (ceiling_covers _ q hq))

def griesmer (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, d => d + griesmer q k (ceiling q d)

def geometricCeil (q d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, r => ceiling r d + geometricCeil q d k (r*q)

theorem griesmer_reindex (hq : 0 < q) (hr : 0 < r) :
    griesmer q k (ceiling r d) = geometricCeil q d k r := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [griesmer, geometricCeil, ceiling_compose _ _ _ hq hr, ih _ (Nat.mul_pos hr hq)]

theorem griesmer_sum (hq : 0 < q) : griesmer q k d = geometricCeil q d k 1 := by
  have h := griesmer_reindex k d q 1 hq (Nat.succ_pos 0)
  rw [ceiling_one] at h
  exact h

theorem griesmer_monotone (hq : 0 < q) (h : d ≤ n) :
    griesmer q k d ≤ griesmer q k n := by
  induction k generalizing d n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [griesmer, griesmer]
    exact Nat.add_le_add h (ih _ _ (ceiling_monotone _ _ _ hq h))

private theorem cancel_prefix {i j k : Nat} (h : i+j ≤ i+k) : j ≤ k := by
  induction i with
  | zero => rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | succ i ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

/-- Each of the q translates has weight at least d. On the removed
support of size d there are exactly (q−1)d nonzero entries. -/
theorem residual_distance
    (h : (q+1)*d ≤ q*d + (q+1)*r) : ceiling (q+1) d ≤ r := by
  rw [Nat.succ_mul q d] at h
  exact ceiling_minimal _ _ _ (cancel_prefix h)

/-- At each of k reductions record the residual length and distance.
The first inequality is the aggregate coset weight comparison. -/
def residualChain (q : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | k+1, n, d => ∃ s r, d+s ≤ n ∧ (q+1)*d ≤ q*d+(q+1)*r ∧ residualChain q k s r

theorem griesmer_bound (h : residualChain q k n d) : griesmer (q+1) k d ≤ n := by
  induction k generalizing d n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨s,r,hs,hr,chain⟩ := h
    have e := griesmer_monotone r k _ _ (Nat.succ_pos q) (residual_distance d q r hr)
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans e (ih s r chain)) d) hs

theorem griesmer_two (h : residualChain q 2 n d) : d + ceiling (q+1) d ≤ n := by
  have e := griesmer_bound n 2 d q h
  exact e

/-! ## Tutte deletion and contraction

A minor tree encodes successive deletions and contractions in a matroid. Its two state
variables mark corank and nullity. Deleting a bridge raises corank by one,
and contracting a loop raises nullity by one.
-/

inductive MinorTree where
  | empty
  | ordinary (deleted contracted : MinorTree)
  | bridge (minor : MinorTree)
  | loop (minor : MinorTree)

open MinorTree

def state (a b : Int) : MinorTree → Int
  | empty => 1
  | ordinary d c => state a b d + state a b c
  | bridge m => a*state a b m + state a b m
  | loop m => state a b m + b*state a b m

def tutte (x y : Int) := state (x-1) (y-1)

variable (u v : MinorTree)

theorem deletion_contraction :
    tutte a b (ordinary u v) = tutte a b u + tutte a b v := rfl

theorem tutte_bridge : tutte a b (bridge u) = a*tutte a b u := by
  change (a-1)*tutte a b u + tutte a b u = _
  rw [isub_mul, ione_mul, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

theorem tutte_loop : tutte a b (loop u) = b*tutte a b u := by
  change tutte a b u + (b-1)*tutte a b u = _
  rw [iadd_comm, isub_mul, ione_mul, Int.sub_eq_add_neg, iadd_assoc, iadd_neg_left, iadd_zero]

def reverseMinor : MinorTree → MinorTree
  | empty => empty
  | ordinary d c => ordinary (reverseMinor c) (reverseMinor d)
  | bridge w => loop (reverseMinor w)
  | loop w => bridge (reverseMinor w)

theorem reverse_twice : reverseMinor (reverseMinor u) = u := by
  induction u with
  | empty => rfl
  | ordinary d c hd hc => rw [reverseMinor, reverseMinor, hd, hc]
  | bridge w h => rw [reverseMinor, reverseMinor, h]
  | loop w h => rw [reverseMinor, reverseMinor, h]

theorem tutte_duality : tutte a b (reverseMinor u) = tutte b a u := by
  induction u with
  | empty => rfl
  | ordinary d c hd hc =>
    rw [reverseMinor, deletion_contraction, hd, hc, deletion_contraction, iadd_comm]
  | bridge w h => rw [reverseMinor, tutte_loop, h, tutte_bridge]
  | loop w h => rw [reverseMinor, tutte_bridge, h, tutte_loop]

def directSum : MinorTree → MinorTree → MinorTree
  | empty, v => v
  | ordinary d c, v => ordinary (directSum d v) (directSum c v)
  | bridge w, v => bridge (directSum w v)
  | loop w, v => loop (directSum w v)

theorem tutte_direct_sum : tutte a b (directSum u v) = tutte a b u * tutte a b v := by
  induction u with
  | empty => exact (ione_mul _).symm
  | ordinary d c hd hc =>
    rw [directSum, deletion_contraction, hd, hc, deletion_contraction, iadd_mul]
  | bridge w h => rw [directSum, tutte_bridge, h, tutte_bridge, imul_assoc]
  | loop w h => rw [directSum, tutte_loop, h, tutte_loop, imul_assoc]

theorem tutte_positive (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ tutte a b u := by
  induction u with
  | empty => exact ile_nonneg_ofNat 1
  | ordinary d c hd hc => exact ile_add_nonneg hd hc
  | bridge w h => rw [tutte_bridge]; exact imul_nonneg_af ha h
  | loop w h => rw [tutte_loop]; exact imul_nonneg_af hb h

def leaves : MinorTree → Int
  | empty => 1
  | ordinary d c => leaves d + leaves c
  | bridge w => leaves w
  | loop w => leaves w

theorem tutte_bases : tutte 1 1 u = leaves u := by
  induction u with
  | empty => rfl
  | ordinary d c hd hc => rw [deletion_contraction, leaves, hd, hc]
  | bridge w h => rw [tutte_bridge, ione_mul, h, leaves]
  | loop w h => rw [tutte_loop, ione_mul, h, leaves]

theorem bases_direct_sum : leaves (directSum u v) = leaves u * leaves v := by
  rw [← tutte_bases, tutte_direct_sum, tutte_bases, tutte_bases]

def bouquet : Nat → MinorTree
  | 0 => empty
  | j+1 => loop (bouquet j)

def freePart : Nat → Nat → MinorTree
  | 0, j => bouquet j
  | i+1, j => bridge (freePart i j)

theorem bridges_loops :
    tutte a b (freePart x y) = power a x * power b y := by
  induction x with
  | zero =>
    induction y with
    | zero => rfl
    | succ y ih =>
      rw [freePart, bouquet, tutte_loop, ← show freePart 0 y = bouquet y from rfl,
        ih, power, ione_mul, power, ione_mul]
  | succ x ih => rw [freePart, tutte_bridge, ih, power, imul_assoc]

def bundle : Nat → MinorTree
  | 0 => bridge empty
  | n+1 => ordinary (bundle n) (freePart 0 (n+1))

theorem parallel_extension :
    tutte a b (bundle (n+1)) = tutte a b (bundle n) + power b (n+1) := by
  rw [bundle, deletion_contraction, bridges_loops, power, ione_mul]

theorem cycle_extension :
    tutte a b (reverseMinor (bundle (n+1))) =
      tutte a b (reverseMinor (bundle n)) + power a (n+1) := by
  rw [tutte_duality, parallel_extension, tutte_duality]

theorem parallel_geometric :
    (b-1)*(tutte a b (bundle n)-a) = power b (n+1)-b := by
  induction n with
  | zero =>
    rw [bundle, tutte_bridge]
    change (b-1)*(a*1-a) = b*1-b
    rw [imul_one, imul_one, isub_self, isub_self, imul_zero]
  | succ n ih =>
    rw [parallel_extension, show tutte a b (bundle n) + power b (n+1)-a =
      tutte a b (bundle n)-a + power b (n+1) from
      poly_eq_of_norm (values [tutte a b (bundle n), power b (n+1), a])
        (var 0+var 1-var 2) (var 0-var 2+var 1) rfl, imul_add, ih]
    change _ = b*power b (n+1)-b
    exact poly_eq_of_norm (values [power b (n+1),b])
      (var 0-var 1+(var 1-1)*var 0) (var 1*var 0-var 1) rfl

end ExactCert5.Coding
