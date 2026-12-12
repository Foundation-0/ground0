import BedrockTheorems.Determinant

/-!
# Determinants of moment and divided-difference matrices

All formulas are integral. For rational samples and poles we use homogeneous
coordinates (numerator, denominator), allowing independent scales at each
sample. The numerator of a Loewner entry has one scale from each axis.
-/
namespace Bedrock.Modes
open CoreInit
variable {M X : Type}

abbrev Point := Int × Int

def affine (a : Int) : Point := (a, 1)

/-- Difference of two rational points, multiplied by their denominators. -/
def bracket {K : Type} [Mul K] [Sub K] (a b : K × K) : K :=
  a.2 * b.1 - a.1 * b.2

def vand (p : X → Point) : List X → Int
  | [] => 1
  | x :: xs => prod (fun y => bracket (p x) (p y)) xs * vand p xs

def Every (P : X → Prop) : List X → Prop
  | [] => True
  | x :: xs => P x ∧ Every P xs

/-- No two listed points have the same projective coordinate. -/
def Distinct (p : X → Point) : List X → Prop
  | [] => True
  | x :: xs => Every (fun y => bracket (p x) (p y) ≠ 0) xs ∧ Distinct p xs

theorem ne_mul {a b : Int} : a * b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun h => ⟨fun e => h (by rw [e, zzero_mul]), fun e => h (by rw [e, zmul_zero])⟩,
    fun h => zmul_ne_zero h.1 h.2⟩

theorem one_ne : (1 : Int) ≠ 0 := by decide

theorem prod_ne (d : X → Int) (xs : List X) :
    prod d xs ≠ 0 ↔ Every (fun x => d x ≠ 0) xs := by
  induction xs with
  | nil => exact ⟨fun _ => True.intro, fun _ => one_ne⟩
  | cons x xs ih =>
    exact ⟨fun h => ⟨(ne_mul.mp h).1, ih.mp (ne_mul.mp h).2⟩,
      fun h => ne_mul.mpr ⟨h.1, ih.mpr h.2⟩⟩

theorem vand_ne (p : X → Point) (xs : List X) :
    vand p xs ≠ 0 ↔ Distinct p xs := by
  induction xs with
  | nil => exact ⟨fun _ => True.intro, fun _ => one_ne⟩
  | cons x xs ih =>
    have e := prod_ne (fun y => bracket (p x) (p y)) xs
    exact ⟨fun h => ⟨e.mp (ne_mul.mp h).1, ih.mp (ne_mul.mp h).2⟩,
      fun h => ne_mul.mpr ⟨e.mpr h.1, ih.mpr h.2⟩⟩

theorem pivot (f : X → Int) (A : M → X → Int) (ms : List M) (x : X) (xs : List X)
    (h : ∀ m, A m x = 0) :
    contract f (det A ms) (x :: xs) = f x * det A ms xs := by
  have zero (ys : List X) : det A ms (x :: ys) = 0 := by
    rw [expand_column]
    exact (contract_ext (f := fun m => A m x) h (fun _ => rfl) ms).trans (zero_contract _ _)
  rw [push, contract_ext (fun _ => rfl) zero, contract_zero, zsub_zero]

/-! ## Consecutive moments -/

def times (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: times (start + 1) n

theorem times_length (s n : Nat) : (times s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (s + 1))

def power (z : Int) : Nat → Int
  | 0 => 1
  | n+1 => z * power z n

theorem power_add (z : Int) (i j : Nat) :
    power z (i + j) = power z i * power z j := by
  induction j with
  | zero => exact (zmul_one _).symm
  | succ j ih => rw [Nat.add_succ, power, ih, mul_swap, power]

/-- Bottom-up elimination of successive rows. -/
theorem row_difference (A : Nat → M → Int) (u : Int) (s n : Nat) (ms : List M) :
    det A (times s (n+1)) ms =
      contract (A s) (det (fun i m => A (i+1) m + (-u) * A i m) (times s n)) ms := by
  induction n generalizing s ms with
  | zero =>
    exact contract_ext (fun _ => rfl) (fun ys => by cases ys <;> rfl) ms
  | succ n ih =>
    let B (i : Nat) (m : M) := A (i+1) m + (-u) * A i m
    change contract (A s) (det A (times (s+1) (n+1))) ms =
      contract (A s) (contract (fun m => A (s+1) m + (-u) * A s m)
        (det B (times (s+1) n))) ms
    rw [contract_plus_self]
    exact contract_ext (fun _ => rfl) (ih (s+1)) ms

theorem vandermonde (z : M → Int) (ms : List M) :
    det (fun i m => power (z m) i) (times 0 ms.length) ms = vand (fun m => affine (z m)) ms := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    let A (i : Nat) (m : M) := power (z m) i
    let B (i : Nat) (m : M) := A (i+1) m + (-(z a)) * A i m
    let d (m : M) := bracket (affine (z a)) (affine (z m))
    have e (i : Nat) (m : M) : B i m = d m * A i m := by
      unfold B d bracket affine A
      dsimp only
      rw [zone_mul, zmul_one, zsub_mul, zneg_mul, zsub_eq_add_neg]
      rfl
    have k (i : Nat) : B i a = 0 := by
      rw [e]
      unfold d bracket affine
      dsimp only
      rw [zone_mul, zmul_one, zsub_self, zzero_mul]
    change det A (times 0 (ms.length+1)) (a :: ms) =
      prod d ms * vand (fun m => affine (z m)) ms
    rw [row_difference A (z a), pivot _ B _ a ms k, det_congr e, scale_cols A d]
    change 1 * (prod d ms * det A (times 0 ms.length) ms) = _
    rw [zone_mul]
    exact congrArg (fun t => prod d ms * t) ih

/-- A sum of exponentials sampled at all nonnegative integer times. -/
def signal (z w : M → Int) : List M → Nat → Int
  | [], _ => 0
  | m :: ms, i => w m * power (z m) i + signal z w ms i

def hankel (z w : M → Int) (ms : List M) (i j : Nat) : Int := signal z w ms (i+j)

theorem hankel_product (z w : M → Int) (ms : List M) (i j : Nat) :
    hankel z w ms i j =
    comp (fun t m => power (z m) t) (fun m t => w m * power (z m) t) ms i j := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold hankel at *
    rw [signal, power_add, mul_swap, ih, comp]

theorem hankel_drop (z w : M → Int) (ms : List M) :
    det (hankel z w ms) (times 0 (ms.length+1)) (times 0 (ms.length+1)) = 0 := by
  rw [det_congr (hankel_product z w ms)]
  apply rank_drop
  rw [times_length]
  exact Nat.lt_succ_self _

theorem hankel_factor (z w : M → Int) (ms : List M) :
    det (hankel z w ms) (times 0 ms.length) (times 0 ms.length) =
      prod w ms * (vand (fun m => affine (z m)) ms * vand (fun m => affine (z m)) ms) := by
  rw [det_congr (hankel_product z w ms), square_product _ _ _ _ _ (times_length _ _),
      scale_rows, det_transpose (fun t m => power (z m) t), vandermonde, mul_swap]

theorem hankel_active (z w : M → Int) (ms : List M) :
    det (hankel z w ms) (times 0 ms.length) (times 0 ms.length) ≠ 0 ↔
      Every (fun m => w m ≠ 0) ms ∧ Distinct (fun m => affine (z m)) ms := by
  rw [hankel_factor]
  have e := vand_ne (fun m => affine (z m)) ms
  exact ⟨fun h => ⟨(prod_ne w ms).mp (ne_mul.mp h).1, e.mp (ne_mul.mp (ne_mul.mp h).2).1⟩,
    fun h => zmul_ne_zero ((prod_ne w ms).mpr h.1) (zmul_ne_zero (e.mpr h.2) (e.mpr h.2))⟩

/-! ## Cauchy alternants -/

/-- The denominator of a simple pole at minus z, in homogeneous coordinates. -/
def denom {K : Type} [Mul K] [Add K] (z t : K × K) : K :=
  z.2 * t.1 + z.1 * t.2

/-- Product over every mode and sample. -/
def grid (A : M → X → Int) (ms : List M) (xs : List X) :=
  prod (fun m => prod (A m) xs) ms

theorem grid_cons (A : M → X → Int) (a : M) (ms : List M) (u : X) (xs : List X) :
    grid A (a :: ms) (u :: xs) =
      (A a u * prod (A a) xs) * (prod (fun m => A m u) ms * grid A ms xs) := by
  have aux (bs : List M) : grid A bs (u :: xs) = prod (fun m => A m u) bs * grid A bs xs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      change (A b u * prod (A b) xs) * grid A bs (u :: xs) =
        (A b u * prod (fun m => A m u) bs) * (prod (A b) xs * grid A bs xs)
      rw [ih, zmul_swap_pair]
  exact congrArg (fun c => A a u * prod (A a) xs * c) (aux ms)

theorem cross_row (x u e f y v : Int) :
    x * (e * u + f * v) - u * (e * x + f * y) = f * (v * x - u * y) := by
  rw [zmul_add, zmul_add u, sub_pair, mul_swap x e, mul_swap u e, zmul_comm x u,
      zsub_self, zzero_add, mul_swap, mul_swap u, zmul_comm x v, ← zmul_sub]

theorem cross_denom (a b u x : Point) :
    denom a x * denom b u - denom a u * denom b x = bracket a b * bracket u x := by
  unfold denom bracket
  rw [zadd_mul, zadd_mul (a.2 * u.1), sub_pair,
      zmul_assoc a.2, zmul_assoc a.2, zmul_assoc a.1, zmul_assoc a.1,
      ← zmul_sub, ← zmul_sub a.1, cross_row, zadd_comm (b.2 * u.1),
      zadd_comm (b.2 * x.1), cross_row,
      ← zneg_sub (u.2*x.1), zmul_neg, zmul_neg, ← zmul_assoc, ← zmul_assoc a.1,
      zsub_mul]
  rfl

section
variable (z : M → Point) (t : X → Point) (d : X → Int) (C : M → X → Int)

/-- Column x of C consists of the numbers d(x)/(t(x)+z(m)) with the
coordinate denominators included in the common scale. -/
def Clears := ∀ m x, denom (z m) (t x) * C m x = d x

theorem cauchy_step (h : Clears z t d C) (a : M) (ms : List M) (u : X) (xs : List X) :
    prod (fun m => denom (z m) (t u)) ms * det C (a :: ms) (u :: xs) *
      prod (fun x => denom (z a) (t x)) xs =
    C a u * (prod (fun m => bracket (z a) (z m)) ms *
      (prod (fun x => bracket (t u) (t x)) xs * det C ms xs)) := by
  let P (m : M) (x : X) := denom (z m) (t x)
  let A (m : M) (x : X) := P m u * C m x
  let B (m : M) (x : X) := A m x + (-P a u) * C a x
  have zero (m : M) : B m u = 0 := by
    unfold B A P
    rw [zneg_mul, h m u, h a u, zadd_neg_self]
  have e (m : M) (x : X) :
      P a x * B m x = bracket (z a) (z m) * (bracket (t u) (t x) * C m x) := by
    unfold B A P
    rw [zneg_mul, zmul_add, zmul_neg, mul_swap _ (denom (z a) (t u)),
      h a x, ← h m x, ← zmul_assoc, ← zmul_assoc (denom (z a) (t u)),
      ← zmul_assoc (bracket _ _), ← cross_denom, zsub_mul]
    rfl
  have reduced : prod (fun m => P m u) ms * det C (a :: ms) (u :: xs) =
      C a u * det B ms xs := by
    rw [expand, ← contract_scale]
    refine Eq.trans (b := contract (C a) (det A ms) (u :: xs)) ?_ ?_
    · exact contract_ext (fun _ => rfl) (fun ys => (scale_rows C (fun m => P m u) ms ys).symm) _
    · rw [← shear (C a) A (fun _ => -P a u)]
      exact pivot (C a) B ms u xs zero
  have minor := det_congr e ms xs
  rw [scale_cols, scale_rows, scale_cols] at minor
  rw [reduced, zmul_assoc, zmul_comm (det B ms xs), minor]

theorem cauchy_gather (a b c q e f g j k l r s : Int)
    (h₁ : c * e * b = f * (g * (j * k))) (h₂ : a * f = l) (h₃ : q * k = r * s) :
    a * b * (c * q) * e = l * (g * j) * (r * s) := by
  have p : a * b * (c * q) * e = a * q * (c * e * b) := by
    let v := PExpr.var
    exact zring_eq (env := values [a,b,c,q,e])
      (e₁ := v 0 * v 1 * (v 2 * v 3) * v 4) (e₂ := v 0 * v 3 * (v 2 * v 4 * v 1)) rfl
  rw [p, h₁, ← h₂, ← h₃]
  let v := PExpr.var
  exact zring_eq (env := values [a,q,f,g,j,k])
    (e₁ := v 0 * v 1 * (v 2 * (v 3 * (v 4 * v 5))))
    (e₂ := v 0 * v 2 * (v 3 * v 4) * (v 1 * v 5)) rfl

/-- Cauchy's double alternant after multiplication by every denominator.
No cancellation or division, even for repeated points. -/
theorem cauchy (h : Clears z t d C) (ms : List M) (xs : List X) (len : xs.length = ms.length) :
    grid (fun m x => denom (z m) (t x)) ms xs * det C ms xs =
      prod d xs * (vand z ms * vand t xs) := by
  induction ms generalizing xs with
  | nil => cases xs with
    | nil => rfl
    | cons x xs => exact False.elim (Nat.noConfusion len)
  | cons a ms ih =>
    cases xs with
    | nil => exact False.elim (Nat.noConfusion len)
    | cons u xs =>
      rw [grid_cons, prod, vand, vand, zmul_swap_pair
        (prod (fun m => bracket (z a) (z m)) ms), zmul_swap_pair (d u)]
      exact cauchy_gather _ _ _ _ _ _ _ _ _ _ _ _
        (cauchy_step z t d C h a ms u xs) (h a u) (ih xs (Nat.succ.inj len))

end

/-! ## Sampled response and Loewner determinant -/

variable {Y : Type}

def reciprocal (z : M → Point) (t : X → Point) (C : M → X → Int) (m : M) (x : X) :=
  (z m).2 * ((t x).2 * C m x)

def gain (k : Int) (w : M → Int) (d : X → Int) (F : M → X → Int) : List M → X → Int
  | [], x => k * d x
  | m :: ms, x => w m * F m x + gain k w d F ms x

def loewner (w : M → Int) (F : M → X → Int) (G : M → Y → Int) (ms : List M) :=
  comp (fun x m => F m x) (fun m y => w m * G m y) ms

theorem pole_difference (z x y : Point) (a b c d : Int)
    (ha : denom z x * a = c) (hb : denom z y * b = d) :
    x.2 * y.2 * (d * (z.2 * (x.2 * a)) - c * (z.2 * (y.2 * b))) =
      bracket x y * ((z.2 * (x.2 * a)) * (z.2 * (y.2 * b))) := by
  have e : denom z y * x.2 - denom z x * y.2 = z.2 * bracket x y := by
    unfold denom bracket
    rw [zadd_mul, zadd_mul, sub_pair, zmul_assoc, zmul_assoc z.2,
        zmul_assoc z.1, zmul_assoc z.1, zmul_comm y.2 x.2, zsub_self, zadd_zero,
        zmul_comm y.1 x.2, ← zmul_sub]
  have p (h j k l : Int) : h * j * (z.2 * (k * l)) = h * k * (z.2 * (l * j)) := by
    rw [mul_swap z.2 k, zmul_swap_pair, zmul_comm l j, mul_swap j]
  rw [← ha, ← hb, p, p (denom z x), zmul_comm b a, ← zsub_mul, e,
      zmul_swap_pair z.2 _ z.2, zmul_swap_pair z.2 (x.2*a) z.2, zmul_swap_pair x.2 a y.2,
      mul_swap (x.2 * y.2), mul_swap (x.2 * y.2), mul_swap (z.2*z.2)]

section
variable {z : M → Point} {t : X → Point} {u : Y → Point}
    {d : X → Int} {e : Y → Int} {C : M → X → Int} {D : M → Y → Int}

/-- The response is k + sum w/(t+z). Its cross differences recover the
matrix after multiplication by d(x)e(y). The constant term cancels. -/
theorem divided_difference (h : Clears z t d C) (k : Clears z u e D)
    (w : M → Int) (b : Int) (ms : List M) (x : X) (y : Y) :
    (t x).2 * (u y).2 *
      (e y * gain b w d (reciprocal z t C) ms x - d x * gain b w e (reciprocal z u D) ms y) =
    bracket (t x) (u y) * loewner w (reciprocal z t C) (reciprocal z u D) ms x y := by
  unfold loewner
  induction ms with
  | nil =>
    rw [gain, gain, comp, mul_swap, mul_swap (d x), zmul_comm (e y) (d x),
        zsub_self, zmul_zero, zmul_zero]
  | cons m ms ih =>
    have p := pole_difference _ _ _ _ _ _ _ (h m x) (k m y)
    rw [gain, gain, comp, zmul_add, zmul_add (d x), sub_pair, zmul_add, ih,
        mul_swap (e y), mul_swap (d x), ← zmul_sub, mul_swap _ (w m), zmul_add (bracket _ _)]
    unfold reciprocal
    rw [p, mul_swap (w m), mul_swap (w m)]

theorem loewner_drop (w : M → Int) (F : M → X → Int) (G : M → Y → Int)
    (ms : List M) (xs : List X) (ys : List Y) (len : ms.length < xs.length) :
    det (loewner w F G ms) xs ys = 0 :=
  rank_drop _ _ _ _ _ len

def alternant (p : X → Point) (xs : List X) :=
  prod (fun x => (p x).2) xs * vand p xs

def volume (p : X → Point) (d : X → Int) (xs : List X) := prod d xs * alternant p xs

def denominators (z : M → Point) (t : X → Point) (ms : List M) (xs : List X) :=
  grid (fun m x => denom (z m) (t x)) ms xs

theorem reciprocal_det (h : Clears z t d C) (ms : List M) (xs : List X)
    (len : xs.length = ms.length) :
    denominators z t ms xs * det (reciprocal z t C) ms xs = alternant z ms * volume t d xs := by
  unfold denominators reciprocal volume alternant
  rw [scale_rows, scale_cols, mul_swap, mul_swap (grid _ _ _), cauchy _ _ _ _ h _ _ len,
      mul_swap (prod (fun x => (t x).2) xs), mul_swap (prod (fun x => (t x).2) xs),
      mul_swap (prod d xs), zmul_assoc]

/-- For r poles, two lists of r samples give the product of amplitudes,
the squared pole alternant and the two sample alternants. -/
theorem loewner_factor (h : Clears z t d C) (k : Clears z u e D)
    (w : M → Int) (ms : List M) (xs : List X) (ys : List Y)
    (lx : xs.length = ms.length) (ly : ys.length = ms.length) :
    denominators z t ms xs * denominators z u ms ys *
       det (loewner w (reciprocal z t C) (reciprocal z u D) ms) xs ys =
      prod w ms * ((alternant z ms * alternant z ms) * (volume t d xs * volume u e ys)) := by
  unfold loewner
  rw [square_product _ _ _ _ _ lx, scale_rows, det_transpose,
      mul_swap (det _ _ _), mul_swap _ (prod w ms), zmul_swap_pair,
      reciprocal_det h _ _ lx, reciprocal_det k _ _ ly, zmul_swap_pair]

end

theorem nonzero_product {p : X → Int} (h : ∀ x, p x ≠ 0) (xs : List X) : prod p xs ≠ 0 := by
  induction xs with
  | nil => exact one_ne
  | cons x xs ih => exact zmul_ne_zero (h x) ih

section
variable {z : M → Point} {t : X → Point} {u : Y → Point}
    {d : X → Int} {e : Y → Int} {C : M → X → Int} {D : M → Y → Int}

theorem denominator_ne (h : Clears z t d C) (hd : ∀ x, d x ≠ 0)
    (ms : List M) (xs : List X) : denominators z t ms xs ≠ 0 := by
  apply nonzero_product
  intro m
  apply nonzero_product
  intro x
  exact (ne_mul.mp (show denom (z m) (t x) * C m x ≠ 0 from (h m x).symm ▸ hd x)).1

theorem volume_ne (ht : ∀ x, (t x).2 ≠ 0) (hd : ∀ x, d x ≠ 0)
    {xs : List X} (hx : Distinct t xs) : volume t d xs ≠ 0 :=
  zmul_ne_zero (nonzero_product hd xs)
    (zmul_ne_zero (nonzero_product ht xs) ((vand_ne t xs).mpr hx))

/-- On two separately distinct lists avoiding the poles, the determinant
detects precisely r distinct active modes. Cross-disjointness is needed
only for recovering entries from finite differences. -/
theorem loewner_active (h : Clears z t d C) (k : Clears z u e D)
    (hz : ∀ m, (z m).2 ≠ 0) (ht : ∀ x, (t x).2 ≠ 0) (hu : ∀ y, (u y).2 ≠ 0)
    (hd : ∀ x, d x ≠ 0) (he : ∀ y, e y ≠ 0)
    (w : M → Int) (ms : List M) (xs : List X) (ys : List Y)
    (lx : xs.length = ms.length) (ly : ys.length = ms.length)
    (hx : Distinct t xs) (hy : Distinct u ys) :
    det (loewner w (reciprocal z t C) (reciprocal z u D) ms) xs ys ≠ 0 ↔
      Every (fun m => w m ≠ 0) ms ∧ Distinct z ms := by
  have p := loewner_factor h k w ms xs ys lx ly
  constructor
  · intro a
    have q := zmul_ne_zero
      (zmul_ne_zero (denominator_ne h hd ms xs) (denominator_ne k he ms ys)) a
    rw [p] at q
    have r := (ne_mul.mp (ne_mul.mp (ne_mul.mp q).2).1).1
    exact ⟨(prod_ne w ms).mp (ne_mul.mp q).1, (vand_ne z ms).mp (ne_mul.mp r).2⟩
  · intro a b
    have r : alternant z ms ≠ 0 :=
      zmul_ne_zero (nonzero_product hz ms) ((vand_ne z ms).mpr a.2)
    rw [b, zmul_zero] at p
    exact zmul_ne_zero ((prod_ne w ms).mpr a.1)
      (zmul_ne_zero (zmul_ne_zero r r)
        (zmul_ne_zero (volume_ne ht hd hx) (volume_ne hu he hy))) p.symm

/-- Every table S of scaled differences computed from disjoint samples
has the same minors as the pole kernel. -/
theorem sampled (h : Clears z t d C) (k : Clears z u e D)
    (w : M → Int) (b : Int) (ms : List M) (xs : List X) (ys : List Y)
    (S : X → Y → Int) (disjoint : ∀ x y, bracket (t x) (u y) ≠ 0)
    (data : ∀ x y, bracket (t x) (u y) * S x y =
      (t x).2 * (u y).2 *
       (e y * gain b w d (reciprocal z t C) ms x - d x * gain b w e (reciprocal z u D) ms y)) :
    det S xs ys = det (loewner w (reciprocal z t C) (reciprocal z u D) ms) xs ys :=
  det_congr (fun x y => zcancel (disjoint x y)
    ((data x y).trans (divided_difference h k w b ms x y))) xs ys
end

namespace Example

def scale (x : Int) := (x+1)*(x+2)

def pole (second : Bool) (x : Int) := if second then x+1 else x+2

def weight (second : Bool) : Int := if second then 2 else 1

def response := gain 0 weight scale pole [false,true]

theorem response_formula (x : Int) : response x = (x+2) + 2*(x+1) := by
  change 1*(x+2) + (2*(x+1) + 0*scale x) = _
  rw [zzero_mul, zadd_zero, zone_mul]

/-- g(t) = 1/(t+1) + 2/(t+2). Rows 1,3 and columns 2,4. -/
theorem two_poles :
    let L := loewner weight pole pole [false,true]
    (L 1 2, L 1 4, L 3 2, L 3 4) = (24,38,44,70) ∧
    det L [1,3] [2,4] = 8 ∧
    det L [1,3] [2,4] * 5400 = prod scale [1,3] * prod scale [2,4] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Four observations of g, represented by numerator and denominator. -/
def sample (x : Int) : Point := (response x, scale x)

/-- The fraction (g(x) - g(y))/(y - x), before cancellation. -/
def difference (x y : Int) : Point :=
  ((sample x).1 * (sample y).2 - (sample y).1 * (sample x).2,
   (sample x).2 * (sample y).2 * (y-x))

/-- Each cross difference gives the corresponding kernel entry after
scaling the row and column. Clearing all four denominators in ad − bc
gives the unscaled determinant 1/5400 directly from the four samples. -/
theorem sampled_two_poles :
    let L := loewner weight pole pole [false,true]
    let a := difference 1 2
    let b := difference 1 4
    let c := difference 3 2
    let d := difference 3 4
    let numerator := (a.1*d.1)*(b.2*c.2) - (b.1*c.1)*(a.2*d.2)
    let denominator := (a.2*d.2)*(b.2*c.2)
    (sample 1, sample 2, sample 3, sample 4) = ((7,6),(10,12),(13,20),(16,30)) ∧
    a.1 = (2-1)*L 1 2 ∧ b.1 = (4-1)*L 1 4 ∧
    c.1 = (2-3)*L 3 2 ∧ d.1 = (4-3)*L 3 4 ∧
    denominator ≠ 0 ∧ 5400*numerator = denominator := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,rfl⟩

end Example
end Bedrock.Modes
