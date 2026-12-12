import Arithmetic

/-! Determinant change under a tetrahedral edge split.

Translate terminal 0 to the origin. Positions, velocities and barycentric
numerators are integral after clearing denominators. The four physical
barycentric weights are a/s, b/s, c/s, d/s with s = a+b+c+d ≠ 0.
No positivity condition is used in this determinant calculation.
-/

set_option genInjectivity false
set_option genSizeOf false

namespace EdgeSplit
open CoreInit

structure Vector where
  x : Int
  y : Int
  z : Int

def origin : Vector := ⟨0, 0, 0⟩
def add (u v : Vector) : Vector := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def sub (u v : Vector) : Vector := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def scale (a : Int) (u : Vector) : Vector := ⟨a * u.x, a * u.y, a * u.z⟩
def dot (u v : Vector) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def cross (u v : Vector) : Vector :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def det (x y z : Vector) : Int := dot x (cross y z)

theorem dot_add (x y v : Vector) :
    dot (add x y) v = dot x v + dot y v := by
  dsimp only [dot, add]
  rw [zadd_mul, zadd_mul, zadd_mul, zadd_four_swap (x.x * v.x), zadd_four_swap]

theorem dot_scale (k : Int) (x v : Vector) :
    dot (scale k x) v = k * dot x v := by
  dsimp only [dot, scale]
  rw [zmul_add, zmul_add, zmul_assoc, zmul_assoc, zmul_assoc]

theorem dot_sub (x y v : Vector) :
    dot (sub x y) v = dot x v - dot y v := by
  dsimp only [dot, sub]
  rw [zsub_mul, zsub_mul, zsub_mul]
  simp only [zsub_eq_add_neg, zneg_add]
  rw [zadd_four_swap (x.x * v.x), zadd_four_swap]

theorem dot_comm (x y : Vector) : dot x y = dot y x := by
  unfold dot
  rw [zmul_comm x.x, zmul_comm x.y, zmul_comm x.z]

theorem dot_origin (v : Vector) : dot origin v = 0 := by
  dsimp only [dot, origin]
  rw [zzero_mul, zzero_mul, zzero_mul, zadd_zero, zadd_zero]

theorem det_cyclic (x y z : Vector) : det x y z = det y z x := by
  open CoreInit.PExpr in
  exact zring_eq (env := values [x.x,x.y,x.z,y.x,y.y,y.z,z.x,z.y,z.z])
    (e₁ := var 0 * (var 4 * var 8 - var 5 * var 7) +
      var 1 * (var 5 * var 6 - var 3 * var 8) + var 2 * (var 3 * var 7 - var 4 * var 6))
    (e₂ := var 3 * (var 7 * var 2 - var 8 * var 1) +
      var 4 * (var 8 * var 0 - var 6 * var 2) + var 5 * (var 6 * var 1 - var 7 * var 0))
    rfl

theorem det_swap (x y z : Vector) : det x y z = -det x z y := by
  dsimp only [det, dot, cross]
  rw [zneg_add, zneg_add, ← zmul_neg, ← zmul_neg, ← zmul_neg,
    zneg_sub, zneg_sub, zneg_sub, zmul_comm z.y, zmul_comm z.z,
    zmul_comm z.z, zmul_comm z.x, zmul_comm z.x, zmul_comm z.y]

theorem det_repeat (x y : Vector) : det x y y = 0 := by
  dsimp only [det, dot, cross]
  rw [zmul_comm y.y y.z, zmul_comm y.z y.x, zmul_comm y.x y.y,
    zsub_self, zsub_self, zsub_self, zmul_zero, zmul_zero, zmul_zero, zadd_zero, zadd_zero]

theorem det_sub (x p y z : Vector) :
    det (sub x p) y z = det x y z - det p y z :=
  dot_sub x p (cross y z)

theorem det_scale (k : Int) (x y z : Vector) :
    det (scale k x) y z = k * det x y z :=
  dot_scale k x (cross y z)

/-- Subtracting a multiple of the first vector from either other slot
leaves the volume unchanged up to the explicit two minus signs. -/
theorem det_pin (p x y : Vector) : det p (sub p x) (sub p y) = det p x y := by
  rw [det_cyclic, det_sub, det_cyclic p (sub p y) p, det_repeat,
      det_cyclic x (sub p y) p, det_sub, det_cyclic p p x, det_cyclic p x p, det_repeat,
      zzero_sub, zzero_sub, zneg_neg, det_cyclic y p x]

theorem det_translate (p x y z : Vector) :
    det (sub p x) (sub p y) (sub p z) =
    det p y z + det p z x + det p x y - det x y z := by
  rw [det_sub, det_pin, det_cyclic x, det_sub, det_cyclic p (sub p z) x,
      det_sub, det_cyclic p x p, det_repeat, zzero_sub, det_cyclic z x p,
      det_cyclic x p z, det_cyclic y, det_sub, det_cyclic z x y]
  open CoreInit.PExpr in
  exact zring_eq (env := values [det p y z, det p z x, det p x y, det x y z])
    (e₁ := var 0 - (-var 1 - (var 2 - var 3))) (e₂ := var 0 + var 1 + var 2 - var 3) rfl

/-- Denominator-cleared barycentric coordinates, with terminal 0 at the origin. -/
def Barycentric (s b c d : Int) (p x y z : Vector) : Prop :=
  scale s p = add (add (scale b x) (scale c y)) (scale d z)

variable {s a b c d : Int} {p x y z : Vector}

theorem dot_barycentric (hp : Barycentric s b c d p x y z) (u : Vector) :
    s * dot p u = b * dot x u + c * dot y u + d * dot z u := by
  unfold Barycentric at hp
  rw [← dot_scale, hp, dot_add, dot_add, dot_scale, dot_scale, dot_scale]

theorem det_components (hp : Barycentric s b c d p x y z) :
    s * det p y z = b * det x y z ∧
    s * det p z x = c * det x y z ∧
    s * det p x y = d * det x y z := by
  have expand (u v : Vector) : s * det p u v =
      b * det x u v + c * det y u v + d * det z u v :=
    dot_barycentric hp (cross u v)
  constructor
  · rw [expand, det_cyclic y y z, det_cyclic y z y, det_repeat, det_cyclic z y z,
        det_repeat, zmul_zero, zmul_zero, zadd_zero, zadd_zero]
  constructor
  · rw [expand, det_cyclic x z x, det_repeat, det_cyclic z z x, det_cyclic z x z,
        det_repeat, zmul_zero, zmul_zero, zzero_add, zadd_zero, det_cyclic y z x,
        det_cyclic z x y]
  · rw [expand, det_cyclic x x y, det_cyclic x y x, det_repeat, det_cyclic y x y,
        det_repeat, zmul_zero, zmul_zero, zzero_add, zzero_add, det_cyclic z x y]

/-- The four unsigned 3-by-3 minors of the half-Jacobian pin columns,
in order of omitted arm. The alternating Laplace signs are applied later. -/
theorem pin_minors (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z) :
    s * det (sub p x) (sub p y) (sub p z) = -(a * det x y z) ∧
    s * det p (sub p y) (sub p z) = b * det x y z ∧
    s * det p (sub p x) (sub p z) = -(c * det x y z) ∧
    s * det p (sub p x) (sub p y) = d * det x y z := by
  obtain ⟨hx, hy, hz⟩ := det_components hp
  rw [det_pin, det_pin, det_pin, det_swap p x z, zmul_neg, hx, hy, hz]
  refine ⟨?_, rfl, rfl, rfl⟩
  rw [det_translate, zmul_sub, zmul_add, zmul_add, hx, hy, hz, hs]
  open CoreInit.PExpr in
  exact zring_eq (env := values [a,b,c,d,det x y z])
    (e₁ := var 1 * var 4 + var 2 * var 4 + var 3 * var 4 -
      (var 0 + var 1 + var 2 + var 3) * var 4)
    (e₂ := -(var 0 * var 4)) rfl

/-- Contribution to a squared-distance row from the endpoint x moving
with velocity u. The other endpoint is held fixed. -/
def part (x y u : Vector) : Int := 2 * dot (sub x y) u
def row (x y u v : Vector) : Int := part x y u + part y x v

theorem part_self (x v : Vector) : part x x v = 0 := by
  rw [part, dot_sub, zsub_self, zmul_zero]

theorem part_swap (x y v : Vector) : part x y v = -part y x v := by
  rw [part, part, dot_sub, dot_sub, ← zmul_neg, zneg_sub]

/-- The pin columns cancel for every infinitesimal velocity v. -/
theorem equilibrium (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (v : Vector) :
    a * part p origin v + b * part p x v + c * part p y v + d * part p z v = 0 := by
  simp only [part, dot_sub, dot_origin, zsub_zero]
  calc
    _ = 2 * ((a + b + c + d) * dot p v -
        (b * dot x v + c * dot y v + d * dot z v)) := by
      open CoreInit.PExpr in
      exact zring_eq (env := values [a,b,c,d,dot p v,dot x v,dot y v,dot z v])
        (e₁ := var 0 * (2 * var 4) + var 1 * (2 * (var 4 - var 5)) +
          var 2 * (2 * (var 4 - var 6)) + var 3 * (2 * (var 4 - var 7)))
        (e₂ := 2 * ((var 0 + var 1 + var 2 + var 3) * var 4 -
          (var 1 * var 5 + var 2 * var 6 + var 3 * var 7))) rfl
    _ = 0 := by rw [← hs, dot_barycentric hp, zsub_self, zmul_zero]

theorem distribute_arm (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (t u : Vector) :
    s * part t p u =
      a * part t origin u + b * part t x u + c * part t y u + d * part t z u := by
  simp only [part, dot_sub, dot_origin, zsub_zero]
  rw [← zmul_assoc, zmul_comm s, zmul_assoc, zmul_sub, dot_barycentric hp, hs]
  open CoreInit.PExpr in
  exact zring_eq (env := values [a,b,c,d,dot t u,dot x u,dot y u,dot z u])
    (e₁ := 2 * ((var 0 + var 1 + var 2 + var 3) * var 4 -
      (var 1 * var 5 + var 2 * var 6 + var 3 * var 7)))
    (e₂ := var 0 * (2 * var 4) + var 1 * (2 * (var 4 - var 5)) +
      var 2 * (2 * (var 4 - var 6)) + var 3 * (2 * (var 4 - var 7))) rfl

theorem pair_terms (a b c d A B C D E F G H I J K L : Int) :
    a * (b * A + c * B + d * C) + b * (a * D + c * E + d * F) +
    c * (a * G + b * H + d * I) + d * (a * J + b * K + c * L) =
    a * b * (A + D) + a * c * (B + G) + a * d * (C + J) +
    b * c * (E + H) + b * d * (F + K) + c * d * (I + L) := by
  open CoreInit.PExpr in
  exact zring_eq (env := values [a,b,c,d,A,B,C,D,E,F,G,H,I,J,K,L])
    (e₁ := var 0 * (var 1 * var 4 + var 2 * var 5 + var 3 * var 6) +
      var 1 * (var 0 * var 7 + var 2 * var 8 + var 3 * var 9) +
      var 2 * (var 0 * var 10 + var 1 * var 11 + var 3 * var 12) +
      var 3 * (var 0 * var 13 + var 1 * var 14 + var 2 * var 15))
    (e₂ := var 0 * var 1 * (var 4 + var 7) + var 0 * var 2 * (var 5 + var 10) +
      var 0 * var 3 * (var 6 + var 13) + var 1 * var 2 * (var 8 + var 11) +
      var 1 * var 3 * (var 9 + var 14) + var 2 * var 3 * (var 12 + var 15)) rfl

theorem mul_shift (s a r : Int) : s * (a * r) = a * (s * r) := by
  rw [← zmul_assoc, zmul_comm s, zmul_assoc]

/-- Weighted elimination on the old columns, before using retained rows. -/
theorem arm_rows (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (u v w t : Vector) :
    s * (a * part origin p u + b * part x p v + c * part y p w + d * part z p t) =
      a * b * row origin x u v + a * c * row origin y u w + a * d * row origin z u t +
      b * c * row x y v w + b * d * row x z v t + c * d * row y z w t := by
  rw [zmul_add, zmul_add, zmul_add, mul_shift s a, mul_shift s b, mul_shift s c, mul_shift s d]
  simp only [distribute_arm hs hp, part_self, zmul_zero, zzero_add, zadd_zero]
  exact pair_terms a b c d _ _ _ _ _ _ _ _ _ _ _ _

/-- Full barycentric identity evaluated on arbitrary old velocities u,v,w,t
and pin velocity h. Taking one chart direction at a time gives the row law. -/
theorem barycentric_rows (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (u v w t h : Vector) :
    s * (a * row origin p u h + b * row x p v h + c * row y p w h + d * row z p t h) =
      a * b * row origin x u v + a * c * row origin y u w + a * d * row origin z u t +
      b * c * row x y v w + b * d * row x z v t + c * d * row y z w t := by
  rw [← arm_rows hs hp]
  simp only [row, zmul_add a, zmul_add b, zmul_add c, zmul_add d]
  rw [zadd_four_swap (a * part origin p u),
      zadd_four_swap (a * part origin p u + b * part x p v),
      zadd_four_swap (a * part origin p u + b * part x p v + c * part y p w),
      equilibrium hs hp, zadd_zero]

/-- The pin columns are gradients of squared distances, hence doubled. -/
theorem doubled_det (x y z : Vector) :
    det (scale 2 x) (scale 2 y) (scale 2 z) = 8 * det x y z := by
  rw [det_scale, det_cyclic, det_scale, det_cyclic, det_scale, det_cyclic,
      ← zmul_assoc, ← zmul_assoc]
  rfl

/-- Laplace expansion on the last three columns. The row order is the
retained rows followed by arms 0,1,2,3. Each of A,B,C,D is the old
cofactor functional applied to the corresponding arm's old columns. -/
def laplace (A B C D : Int) (p x y z : Vector) : Int :=
  let q₀ := scale 2 p
  let q₁ := scale 2 (sub p x)
  let q₂ := scale 2 (sub p y)
  let q₃ := scale 2 (sub p z)
  A * det q₁ q₂ q₃ - B * det q₀ q₂ q₃ + C * det q₀ q₁ q₃ - D * det q₀ q₁ q₂

theorem laplace_factor (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (A B C D : Int) :
    s * laplace A B C D p x y z =
      -(8 * det x y z * (a * A + b * B + c * C + d * D)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := pin_minors hs hp
  simp only [laplace, doubled_det]
  rw [zmul_sub, zmul_add, zmul_sub, mul_shift s A, mul_shift s B, mul_shift s C,
      mul_shift s D, mul_shift s 8, mul_shift s 8, mul_shift s 8, mul_shift s 8,
      h₀, h₁, h₂, h₃]
  open CoreInit.PExpr in
  exact zring_eq (env := values [a,b,c,d,A,B,C,D,det x y z])
    (e₁ := var 4 * (8 * -(var 0 * var 8)) - var 5 * (8 * (var 1 * var 8)) +
      var 6 * (8 * -(var 2 * var 8)) - var 7 * (8 * (var 3 * var 8)))
    (e₂ := -(8 * var 8 * (var 0 * var 4 + var 1 * var 5 + var 2 * var 6 + var 3 * var 7)))
    rfl

/-! For n old coordinates the retained (n-1)×n block supplies n signed
maximal minors mᵢ. They contract every possible last row by the same
linear functional. Each column also records the four terminal velocities
in the pinned chart. Extra vertices require no additional data here.
The proof works for *any* coefficients annihilating the five retained
terminal rows, including the zero cofactor vector of a deficient block. -/

structure Column where
  minor : Int
  v₀ : Vector
  v₁ : Vector
  v₂ : Vector
  v₃ : Vector

abbrev Chart := List Column
abbrev Motion := Column → Vector

def contract (r : Column → Int) : Chart → Int
  | [] => 0
  | i :: cols => i.minor * r i + contract r cols

def velocity (u : Motion) : Chart → Vector
  | [] => origin
  | i :: cols => add (scale i.minor (u i)) (velocity u cols)

theorem contract_part (x y : Vector) (u : Motion) (cols : Chart) :
    contract (fun i => part x y (u i)) cols = part x y (velocity u cols) := by
  induction cols with
  | nil => rw [contract, velocity, part, dot_comm, dot_origin, zmul_zero]
  | cons i cols ih =>
    rw [contract, ih, velocity]
    unfold part
    rw [dot_comm (sub x y) (add _ _), dot_add, dot_scale, dot_comm (u i),
        dot_comm (velocity u cols), zmul_add, mul_shift i.minor 2]

theorem contract_sum (r q : Column → Int) (cols : Chart) :
    contract (fun i => r i + q i) cols = contract r cols + contract q cols := by
  induction cols with
  | nil => rw [contract, contract, contract, zadd_zero]
  | cons i cols ih =>
    rw [contract, contract, contract, ih, zmul_add, zadd_four_swap]

/-- The bordered determinant for a single terminal row appended to the
retained block. -/
def border (cols : Chart) (x y : Vector) (u v : Motion) : Int :=
  contract (fun i => row x y (u i) (v i)) cols

theorem border_row (cols : Chart) (x y : Vector) (u v : Motion) :
    border cols x y u v = row x y (velocity u cols) (velocity v cols) := by
  unfold border row
  rw [contract_sum (fun i => part x y (u i)) (fun i => part y x (v i)),
      contract_part, contract_part]

open Column

def oldDet (cols : Chart) (y z : Vector) := border cols y z v₂ v₃

def splitDet (cols : Chart) (p x y z : Vector) :=
  laplace (contract (fun i => part origin p (v₀ i)) cols)
    (contract (fun i => part x p (v₁ i)) cols)
    (contract (fun i => part y p (v₂ i)) cols)
    (contract (fun i => part z p (v₃ i)) cols) p x y z

/-- Compatibility with the five rows retained from the complete tetrahedron.
For the actual signed minors these are determinants with one row repeated. -/
def Retained (cols : Chart) (x y z : Vector) : Prop :=
  border cols origin x v₀ v₁ = 0 ∧ border cols origin y v₀ v₂ = 0 ∧
  border cols origin z v₀ v₃ = 0 ∧ border cols x y v₁ v₂ = 0 ∧ border cols x z v₁ v₃ = 0

variable {cols : Chart}

/-- With the specified column order, the signed multiplier is
−8 (c/s) (d/s) det(x,y,z). No cancellation by a weight is needed. -/
theorem split_signed (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (hr : Retained cols x y z) :
    s * s * splitDet cols p x y z =
      -(8 * det x y z * (c * d * oldDet cols y z)) := by
  obtain ⟨h₀₁,h₀₂,h₀₃,h₁₂,h₁₃⟩ := hr
  unfold splitDet oldDet
  simp only [contract_part]
  rw [zmul_assoc s, laplace_factor hs hp, zmul_neg, mul_shift s,
      arm_rows hs hp, ← border_row, ← border_row, ← border_row, ← border_row, ← border_row,
      ← border_row, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃]
  rw [zmul_zero, zmul_zero, zmul_zero, zmul_zero, zmul_zero,
      zzero_add, zzero_add, zzero_add, zzero_add, zzero_add]

def square (x : Int) := x * x

/-- The orientation-independent determinant law, multiplied through by s⁴. -/
theorem split_squared (hs : s = a + b + c + d) (hp : Barycentric s b c d p x y z)
    (hr : Retained cols x y z) :
    square (s * s) * square (splitDet cols p x y z) =
      64 * square (c * d) * square (det x y z) * square (oldDet cols y z) := by
  unfold square
  rw [zmul_swap_pair, split_signed hs hp hr, zneg_mul_neg]
  open CoreInit.PExpr in
  exact zring_eq (env := values [c*d, det x y z, oldDet cols y z])
    (e₁ := 8 * var 1 * (var 0 * var 2) * (8 * var 1 * (var 0 * var 2)))
    (e₂ := 64 * (var 0 * var 0) * (var 1 * var 1) * (var 2 * var 2)) rfl

theorem nonzero_product {x y : Int} : x * y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro h
    exact ⟨fun h₁ => h (zmul_eq_zero.mpr (.inl h₁)),
      fun h₂ => h (zmul_eq_zero.mpr (.inr h₂))⟩
  · exact fun h => zmul_ne_zero h.1 h.2

theorem split_regular (hs : s = a + b + c + d) (hn : s ≠ 0)
    (hp : Barycentric s b c d p x y z) (hr : Retained cols x y z) :
    splitDet cols p x y z ≠ 0 ↔
      c ≠ 0 ∧ d ≠ 0 ∧ det x y z ≠ 0 ∧ oldDet cols y z ≠ 0 := by
  have h := split_squared hs hp hr
  unfold square at h
  constructor
  · intro hj
    have hm := zmul_ne_zero hn hn
    have he := zmul_ne_zero (zmul_ne_zero hm hm) (zmul_ne_zero hj hj)
    rw [h] at he
    obtain ⟨he₁, he₂⟩ := nonzero_product.mp he
    obtain ⟨he₃, he₄⟩ := nonzero_product.mp he₁
    have cd := (nonzero_product.mp (nonzero_product.mp he₃).2).1
    exact ⟨(nonzero_product.mp cd).1, (nonzero_product.mp cd).2,
      (nonzero_product.mp he₄).1, (nonzero_product.mp he₂).1⟩
  · rintro ⟨hc, hd, hv, ho⟩
    have cd := zmul_ne_zero hc hd
    have he := zmul_ne_zero
      (zmul_ne_zero (zmul_ne_zero (by decide : (64 : Int) ≠ 0) (zmul_ne_zero cd cd))
        (zmul_ne_zero hv hv)) (zmul_ne_zero ho ho)
    rw [← h] at he
    exact (nonzero_product.mp (nonzero_product.mp he).2).1


/-! Concrete pinned chart. Hold terminals 0, 1, 2 fixed. The derivatives
of the distances from terminal 3 to terminals 0 and 1 form the first two
rows. Their cross product gives the signed minors for the third row. -/

def pinned (x z : Vector) : Chart :=
  let m := cross (scale 2 z) (scale 2 (sub z x))
  [⟨m.x, origin, origin, origin, ⟨1,0,0⟩⟩,
   ⟨m.y, origin, origin, origin, ⟨0,1,0⟩⟩,
   ⟨m.z, origin, origin, origin, ⟨0,0,1⟩⟩]

theorem pinned_velocities (x z : Vector) :
    velocity v₀ (pinned x z) = origin ∧ velocity v₁ (pinned x z) = origin ∧
    velocity v₂ (pinned x z) = origin ∧
    velocity v₃ (pinned x z) = cross (scale 2 z) (scale 2 (sub z x)) := by
  dsimp only [velocity, pinned, scale, add, origin]
  refine ⟨?_,?_,?_,?_⟩
  all_goals conv => lhs; simp only [zmul_zero, zmul_one, zadd_zero, zzero_add]
  all_goals rfl

theorem fixed_part (x y : Vector) : part x y origin = 0 := by
  rw [part, dot_comm, dot_origin, zmul_zero]

theorem pinned_border (x y z : Vector) (u : Motion)
    (fixed : velocity u (pinned x z) = origin) :
    border (pinned x z) y z u v₃ = 8 * det x y z := by
  rw [border_row, fixed, (pinned_velocities x z).2.2.2, row, fixed_part, zzero_add, part,
      ← dot_scale]
  change det (scale 2 (sub z y)) (scale 2 z) (scale 2 (sub z x)) = _
  rw [doubled_det, det_cyclic, det_pin, det_cyclic z x y]

theorem pinned_old (x y z : Vector) :
    oldDet (pinned x z) y z = 8 * det x y z :=
  pinned_border x y z v₂ (pinned_velocities x z).2.2.1

/-- For this chart no compatibility premises need to be supplied. -/
theorem pinned_retained (x y z : Vector) : Retained (pinned x z) x y z := by
  obtain ⟨h₀,h₁,h₂,_⟩ := pinned_velocities x z
  unfold Retained
  rw [pinned_border x origin z v₀ h₀, pinned_border x x z v₁ h₁,
      det_cyclic x origin z, det, dot_origin, det_cyclic x x z, det_cyclic x z x,
      det_repeat, zmul_zero]
  refine ⟨?_,?_,rfl,?_,rfl⟩
  all_goals rw [border_row, row]
  all_goals conv => lhs; simp only [h₀, h₁, h₂, fixed_part, zadd_zero]

/-- FCC positions scaled by 6. The old and new determinants acquire
factors 6³ and 6⁶ respectively. The last two values change the pin. -/
theorem fcc_split :
    let x : Vector := ⟨0,6,6⟩
    let y : Vector := ⟨6,0,6⟩
    let z : Vector := ⟨6,6,0⟩
    let p : Vector := ⟨4,3,3⟩
    let cols := pinned x z
    Barycentric 6 1 2 2 p x y z ∧ Retained cols x y z ∧
    det x y z = 6^3 * 2 ∧ oldDet cols y z = 6^3 * 16 ∧
    9 * splitDet cols p x y z = -(6^6 * 256) ∧
    9 * splitDet cols ⟨2,3,3⟩ x y z = -(6^6 * 64) ∧
    splitDet cols ⟨0,3,3⟩ x y z = 0 := by
  exact ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The two extensions have opposite oriented old volumes. A signed
barycentric coefficient changes sign in the reflected extension. -/
theorem support_split :
    let x : Vector := ⟨0,200,0⟩
    let y : Vector := ⟨0,0,2⟩
    let z : Vector := ⟨4,0,3⟩
    let z' : Vector := ⟨-4,0,-3⟩
    let p : Vector := ⟨-63,100,84⟩
    let cols := pinned x z
    let cols' := pinned x z'
    Barycentric 8 4 525 (-126) p x y z ∧ Retained cols x y z ∧
    det x y z = 1600 ∧ oldDet cols y z = 12800 ∧
    splitDet cols p x y z = 169344000000 ∧
    Barycentric 8 4 525 126 p x y z' ∧ Retained cols' x y z' ∧
    det x y z' = -1600 ∧ oldDet cols' y z' = -12800 ∧
    splitDet cols' p x y z' = -169344000000 := by
  exact ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl,
    rfl, ⟨rfl,rfl,rfl,rfl,rfl⟩, rfl, rfl, rfl⟩

end EdgeSplit
