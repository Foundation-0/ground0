import Arithmetic

/-! Signed squared intervals, projections and the pinned distance Jacobian.
    A is the origin. The first diagonal entry s is 1 or -1.
    Polynomial identities include singular input unless a side condition is stated. -/
namespace Simplex
open CoreInit

set_option genInjectivity false
set_option genSizeOf false
abbrev Triple (K : Type) := K × K × K
abbrev Point := Triple Int

section Formulas
variable {K : Type} [Add K] [Sub K] [Mul K]

def dot (s : K) (u v : Triple K) : K :=
  s * u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def vol (b c z : Triple K) : K :=
  (b.2.1*c.2.2 - b.2.2*c.2.1)*z.1 +
  (b.2.2*c.1 - b.1*c.2.2)*z.2.1 +
  (b.1*c.2.1 - b.2.1*c.1)*z.2.2

def sub (u v : Triple K) : Triple K :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

def gram (s : K) (b c : Triple K) : K :=
  dot s b b * dot s c c - dot s b c * dot s b c

/-- pᵤᵀ adj(G) pᵥ from the five measured inner products and two norms. -/
def pairing (a f g x y z w : K) : K :=
  (g*x - f*y)*z + (a*y - f*x)*w

def proj (s : K) (b c u v : Triple K) : K :=
  pairing (dot s b b) (dot s b c) (dot s c c)
    (dot s b u) (dot s c u) (dot s b v) (dot s c v)

def residual (s : K) (b c u v : Triple K) : K :=
  gram s b c * dot s u v - proj s b c u v
end Formulas

private def vars (i : Nat) : Triple PExpr := (.var i, .var (i+1), .var (i+2))

set_option maxHeartbeats 4500000 in
/-- Mixed bordered Gram determinant, including the sign of the ambient metric. -/
theorem schur (s : Int) (b c u v : Point) :
    residual s b c u v = s * vol b c u * vol b c v := by
  exact zring_eq (env := values [s,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2,
      u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2])
    (e₁ := residual (.var 0) (vars 1) (vars 4) (vars 7) (vars 10))
    (e₂ := PExpr.var 0 * vol (vars 1) (vars 4) (vars 7) * vol (vars 1) (vars 4) (vars 10)) rfl


def dist (s : Int) (x y : Point) := dot s (sub x y) (sub x y)
def height (s : Int) (b c z : Point) := residual s b c z z
def center (s : Int) (b c u v : Point) :=
  gram s b c * (dot s u u + dot s v v) - 2 * proj s b c u v

theorem norm_sub (s : Int) (u v : Point) :
    dist s u v = dot s u u + dot s v v - 2 * dot s u v := by
  exact zring_eq (env := values [s,u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2])
    (e₁ := dot (PExpr.var 0) (sub (vars 1) (vars 4)) (sub (vars 1) (vars 4)))
    (e₂ := dot (.var 0) (vars 1) (vars 1) + dot (.var 0) (vars 4) (vars 4) - 2 * dot (.var 0) (vars 1) (vars 4)) rfl

/-- A balanced two-point reading gives twice the signed Gram entry. -/
theorem polarize (s : Int) (u v : Point) :
    dot s u u + dot s v v - dist s u v = 2 * dot s u v := by
  rw [norm_sub]
  exact zring_eq (env := values [dot s u u + dot s v v, 2 * dot s u v])
    (e₁ := PExpr.var 0 - (PExpr.var 0 - PExpr.var 1)) (e₂ := .var 1) rfl

/-- Four radii from A, then the five cross distances. -/
structure Bars where
  bb : Int
  cc : Int
  uu : Int
  vv : Int
  bc : Int
  bu : Int
  cu : Int
  bv : Int
  cv : Int

def bars (s : Int) (b c u v : Point) : Bars :=
  ⟨dot s b b, dot s c c, dot s u u, dot s v v,
    dist s b c, dist s b u, dist s c u, dist s b v, dist s c v⟩

/-- Twice the Gram entries avoid any parity convention on input. -/
def read (t : Bars) :=
  (t.bb + t.cc - t.bc, t.bb + t.uu - t.bu, t.cc + t.uu - t.cu,
   t.bb + t.vv - t.bv, t.cc + t.vv - t.cv)

theorem read_bars (s : Int) (b c u v : Point) :
    read (bars s b c u v) =
      (2*dot s b c, 2*dot s b u, 2*dot s c u, 2*dot s b v, 2*dot s c v) := by
  unfold read bars
  dsimp only
  rw [polarize, polarize, polarize, polarize, polarize]

/-- The face Gram, the two squared radii and both projection vectors. -/
def entries (s : Int) (b c u v : Point) :=
  (dot s b b, dot s c c, dot s u u, dot s v v,
   dot s b c, dot s b u, dot s c u, dot s b v, dot s c v)

theorem determined {s : Int} {b c u v b' c' u' v' : Point}
    (h : bars s b c u v = bars s b' c' u' v') :
    entries s b c u v = entries s b' c' u' v' := by
  have e := congrArg read h
  rw [read_bars,read_bars] at e
  have two : (0 : Int) < 2 := zpos_of_nat_succ 1
  unfold entries
  have a : dot s b b = dot s b' b' := congrArg Bars.bb h
  have f : dot s c c = dot s c' c' := congrArg Bars.cc h
  have i : dot s u u = dot s u' u' := congrArg Bars.uu h
  have j : dot s v v = dot s v' v' := congrArg Bars.vv h
  have bc : dot s b c = dot s b' c' := zeq_of_pos_mul_eq two (congrArg Prod.fst e)
  have bu : dot s b u = dot s b' u' := zeq_of_pos_mul_eq two (congrArg (·.2.1) e)
  have cu : dot s c u = dot s c' u' := zeq_of_pos_mul_eq two (congrArg (·.2.2.1) e)
  have bv : dot s b v = dot s b' v' := zeq_of_pos_mul_eq two (congrArg (·.2.2.2.1) e)
  have cv : dot s c v = dot s c' v' := zeq_of_pos_mul_eq two (congrArg (·.2.2.2.2) e)
  rw [a,f,i,j,bc,bu,cu,bv,cv]

section
local notation "D" => (PExpr.var 0)
local notation "R" => (PExpr.var 1)
local notation "P" => (PExpr.var 2)
local notation "T" => (PExpr.var 3)

/-- The oriented formula keeps track of the relative side of the face. -/
theorem oriented (s : Int) (b c u v : Point) :
    gram s b c * dist s u v - center s b c u v =
      -(2 * (s * vol b c u * vol b c v)) := by
  rw [← schur, norm_sub]
  unfold center residual
  exact zring_eq (env := values [gram s b c, dot s u u + dot s v v, proj s b c u v, dot s u v])
    (e₁ := D * (R - 2*T) - (D*R - 2*P)) (e₂ := -(2*(D*T - P))) rfl

end

def equation (d m hu hv D : Int) : Prop :=
  (d*D - m)*(d*D - m) = 4*hu*hv

section
local notation "T" => (PExpr.var 0)
local notation "X" => (PExpr.var 1)
local notation "Y" => (PExpr.var 2)

theorem missing_edge (s : Int) (b c u v : Point) :
    equation (gram s b c) (center s b c u v) (height s b c u)
      (height s b c v) (dist s u v) := by
  unfold equation height
  rw [oriented, schur, schur]
  exact zring_eq (env := values [s,vol b c u,vol b c v])
    (e₁ := -(2*(T*X*Y)) * -(2*(T*X*Y))) (e₂ := 4*(T*X*X)*(T*Y*Y)) rfl

end

def polynomial (e : Int × Int × Int × Int × Int × Int × Int × Int × Int) (D : Int) : Prop :=
  let (a,g,i,j,f,x,y,z,w) := e
  let d := a*g - f*f
  equation d (d*(i+j)-2*pairing a f g x y z w)
    (d*i-pairing a f g x y x y) (d*j-pairing a f g z w z w) D

/-- Every realization of the nine specified bars solves the same polynomial. -/
theorem completion {s : Int} {b c u v b' c' u' v' : Point}
    (h : bars s b c u v = bars s b' c' u' v') :
    polynomial (entries s b c u v) (dist s u' v') := by
  rw [determined h]
  exact missing_edge s b' c' u' v'

theorem height_nonneg (b c z : Point) : 0 ≤ height 1 b c z := by
  unfold height
  rw [schur, zone_mul]
  exact zsq_nonneg _

theorem impossible_height {b c z : Point} {h : Int} (neg : h < 0) :
    height 1 b c z ≠ h := fun e => znot_le_of_lt neg (e ▸ height_nonneg b c z)

/-- Each arm row is the coefficient of t in the actual distance polynomial. -/
def row {K : Type} [Mul K] [OfNat K 2] (s : K) (z : Triple K) : Triple K :=
  (2*s*z.1, 2*z.2.1, 2*z.2.2)

def move {K : Type} [Mul K] [Add K] (z w : Triple K) (t : K) : Triple K :=
  (z.1+t*w.1,z.2.1+t*w.2.1,z.2.2+t*w.2.2)

section
local notation "A" => (PExpr.var 0)
local notation "K" => (PExpr.var 1)
local notation "X" => (vars 2)
local notation "Y" => (vars 5)

theorem first_variation (s : Int) (z w : Point) (t : Int) :
    dot s (move z w t) (move z w t) =
      dot s z z + t*dot 1 (row s z) w + t*t*dot s w w := by
  exact zring_eq (env := values [s,t,z.1,z.2.1,z.2.2,w.1,w.2.1,w.2.2])
    (e₁ := dot A (move X Y K) (move X Y K))
    (e₂ := dot A X X + K*dot 1 (row A X) Y + K*K*dot A Y Y) rfl

end

def block (s : Int) (b c z : Point) :=
  vol (row s z) (row s (sub z b)) (row s (sub z c))

section
local notation "A" => (PExpr.var 0)
local notation "X" => (vars 1)
local notation "Y" => (vars 4)
local notation "W" => (vars 7)

theorem block_factor (s : Int) (b c z : Point) :
    block s b c z = 8*s*vol b c z := by
  exact zring_eq (env := values [s,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2,z.1,z.2.1,z.2.2])
    (e₁ := vol (row A W) (row A (sub W X)) (row A (sub W Y)))
    (e₂ := 8*A*vol X Y W) rfl

end

/-- Determinant of the block diagonal six-row Jacobian, ordered U then V. -/
def jac (s : Int) (b c u v : Point) := block s b c u * block s b c v

section
local notation "T" => (PExpr.var 0)
local notation "X" => (PExpr.var 1)
local notation "Y" => (PExpr.var 2)

theorem jacobian_sq {s : Int} (sign : s*s = 1) (b c u v : Point) :
    jac s b c u v * jac s b c u v = 4096*height s b c u*height s b c v := by
  unfold jac height
  rw [block_factor,block_factor,schur,schur]
  calc
    _ = s*s * (4096*(s*vol b c u*vol b c u)*(s*vol b c v*vol b c v)) :=
      zring_eq (env := values [s,vol b c u,vol b c v])
        (e₁ := (8*T*X*(8*T*Y))*(8*T*X*(8*T*Y)))
        (e₂ := T*T * (4096*(T*X*X)*(T*Y*Y))) rfl
    _ = _ := by rw [sign, zone_mul]

end

theorem singular_iff {s : Int} (sign : s*s = 1) (b c u v : Point) :
    jac s b c u v = 0 ↔ height s b c u = 0 ∨ height s b c v = 0 := by
  refine (zsq_eq_zero_iff (jac s b c u v)).symm.trans ?_
  rw [jacobian_sq sign, zmul_assoc]
  constructor
  · intro h
    apply zmul_eq_zero.mp
    exact zeq_of_pos_mul_eq (zpos_of_nat_succ 4095) (h.trans (zmul_zero _).symm)
  · intro h
    rw [zmul_eq_zero.mpr h,zmul_zero]


/-- Apply the adjugate to the two measured projection coordinates. -/
theorem face_inverse (a f g x y : Int) :
    g*(a*x+f*y) - f*(f*x+g*y) = (a*g-f*f)*x ∧
    a*(f*x+g*y) - f*(a*x+f*y) = (a*g-f*f)*y := by
  open CoreInit.PExpr in
  exact ⟨zring_eq (env := values [a,f,g,x,y])
    (e₁ := var 2*(var 0*var 3+var 1*var 4) - var 1*(var 1*var 3+var 2*var 4))
    (e₂ := (var 0*var 2-var 1*var 1)*var 3) rfl,
    zring_eq (env := values [a,f,g,x,y])
    (e₁ := var 0*(var 1*var 3+var 2*var 4) - var 1*(var 0*var 3+var 1*var 4))
    (e₂ := (var 0*var 2-var 1*var 1)*var 4) rfl⟩

theorem unique_projection {a f g x y x' y' : Int} (nz : a*g-f*f ≠ 0)
    (p : a*x+f*y = a*x'+f*y') (q : f*x+g*y = f*x'+g*y') :
    x = x' ∧ y = y' := by
  have h := face_inverse a f g x y
  rw [p,q] at h
  have k := face_inverse a f g x' y'
  exact ⟨zcancel nz (h.1.symm.trans k.1), zcancel nz (h.2.symm.trans k.2)⟩

/-- One coordinate of Cramer's rule on the three *actual* row readings. -/
private def minor {K : Type} [Sub K] [Mul K] (x y : Triple K) :=
  x.2.1*y.2.2 - x.2.2*y.2.1

section
local notation "A" => (vars 0)
local notation "B" => (vars 3)
local notation "C" => (vars 6)
local notation "V" => (vars 9)

private theorem cramer (a b c v : Point) :
    vol a b c * v.1 =
      minor b c * dot 1 a v + minor c a * dot 1 b v + minor a b * dot 1 c v :=
  zring_eq (env := values [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2,v.1,v.2.1,v.2.2])
    (e₁ := vol A B C * V.1)
    (e₂ := minor B C * dot 1 A V + minor C A * dot 1 B V + minor A B * dot 1 C V) rfl
end

private def rotate (a : Point) : Point := (a.2.1,a.2.2,a.1)

private theorem rotate_dot (a v : Point) :
    dot 1 (rotate a) (rotate v) = dot 1 a v := by
  dsimp only [dot,rotate]
  rw [zone_mul,zone_mul,zadd_comm (_ + _) (a.1*v.1), zadd_assoc]

private theorem rotate_vol (a b c : Point) :
    vol (rotate a) (rotate b) (rotate c) = vol a b c := by
  dsimp only [vol,rotate]
  rw [zadd_comm (_ + _) (_ * c.1),zadd_assoc]

private theorem no_motion {a b c v : Point} (nz : vol a b c ≠ 0)
    (x : dot 1 a v = 0) (y : dot 1 b v = 0) (z : dot 1 c v = 0) :
    v = (0,0,0) := by
  have first {r s t w : Point} (hr : dot 1 r w = 0) (hs : dot 1 s w = 0)
      (ht : dot 1 t w = 0) (d : vol r s t ≠ 0) : w.1 = 0 := by
    apply zcancel d
    rw [cramer,hr,hs,ht,zmul_zero,zmul_zero,zmul_zero,zadd_zero,zadd_zero,zmul_zero]
  have second {r s t w : Point} (hr : dot 1 r w = 0) (hs : dot 1 s w = 0)
      (ht : dot 1 t w = 0) (d : vol r s t ≠ 0) : w.2.1 = 0 :=
    first ((rotate_dot ..).trans hr) ((rotate_dot ..).trans hs)
      ((rotate_dot ..).trans ht) (fun e => d ((rotate_vol ..).symm.trans e))
  have third : v.2.2 = 0 :=
    second ((rotate_dot ..).trans x) ((rotate_dot ..).trans y)
      ((rotate_dot ..).trans z) (fun e => nz ((rotate_vol ..).symm.trans e))
  exact CoreInit.congrArg2 Prod.mk (first x y z nz)
    (CoreInit.congrArg2 Prod.mk (second x y z nz) third)

def stationary (s : Int) (b c z w : Point) : Prop :=
  dot 1 (row s z) w = 0 ∧ dot 1 (row s (sub z b)) w = 0 ∧ dot 1 (row s (sub z c)) w = 0

/-- Both apex velocities vanish when the six measured derivatives vanish
and the block Jacobian is nonsingular. -/
theorem infinitesimal_rigidity {s : Int} {b c u v x y : Point}
    (reg : jac s b c u v ≠ 0) (hx : stationary s b c u x) (hy : stationary s b c v y) :
    x = (0,0,0) ∧ y = (0,0,0) :=
  ⟨no_motion (fun e => reg (zmul_eq_zero.mpr (.inl e))) hx.1 hx.2.1 hx.2.2,
   no_motion (fun e => reg (zmul_eq_zero.mpr (.inr e))) hy.1 hy.2.1 hy.2.2⟩

end Simplex

namespace Simplex
open CoreInit

/-! The full trial determinant before setting the polynomial to zero.
The fourth Gram column contains the proposed missing squared interval.
Doubling all entries allows odd distance numerators. -/
private def det4 {K : Type} [Sub K] [Mul K] [Add K]
    (a b c d : K) (x y z : Triple K) (u v w : K) :=
  a * vol x y z -
  b * vol (u,x.2) (v,y.2) (w,z.2) +
  c * vol (u,x.1,x.2.2) (v,y.1,y.2.2) (w,z.1,z.2.2) -
  d * vol (u,x.1,x.2.1) (v,y.1,y.2.1) (w,z.1,z.2.1)

/-- The Gram form of the Cayley–Menger determinant, in B,C,U,V order.
The inputs are the nine entries returned by `entries`, then a trial D. -/
def trial {K : Type} [Sub K] [Mul K] [Add K] [OfNat K 2]
    (a g i j f x y z w D : K) : K :=
  det4 (2*a) (2*f) (2*x) (2*z)
    (2*g,2*y,2*w) (2*y,2*i,i+j-D) (2*w,i+j-D,2*j)
    (2*f) (2*x) (2*z)

section
local notation "A" => PExpr.var 0
local notation "G" => PExpr.var 1
local notation "I" => PExpr.var 2
local notation "J" => PExpr.var 3
local notation "F" => PExpr.var 4
local notation "X" => PExpr.var 5
local notation "Y" => PExpr.var 6
local notation "Z" => PExpr.var 7
local notation "W" => PExpr.var 8
local notation "T" => PExpr.var 9
local notation "δ" => (A*G-F*F)
local notation "M" => (δ*(I+J)-2*pairing A F G X Y Z W)

set_option maxHeartbeats 4500000 in
theorem trial_factor (a g i j f x y z w D : Int) :
    let d := a*g - f*f
    let m := d*(i+j)-2*pairing a f g x y z w
    let hu := d*i-pairing a f g x y x y
    let hv := d*j-pairing a f g z w z w
    d * trial a g i j f x y z w D =
      4 * (4*hu*hv - (d*D-m)*(d*D-m)) :=
  zring_eq (env := values [a,g,i,j,f,x,y,z,w,D])
    (e₁ := δ * trial A G I J F X Y Z W T)
    (e₂ := 4 * (4 * (δ*I - pairing A F G X Y X Y) * (δ*J - pairing A F G Z W Z W)
      - (δ*T-M)*(δ*T-M))) rfl
end

theorem trial_zero {a g i j f x y z w : Int} (hd : a*g-f*f ≠ 0) (D : Int) :
    trial a g i j f x y z w D = 0 ↔ polynomial (a,g,i,j,f,x,y,z,w) D := by
  have eq := trial_factor a g i j f x y z w D
  dsimp only at eq
  constructor
  · intro h
    rw [h,zmul_zero] at eq
    exact (zeq_of_sub_eq_zero (zeq_of_pos_mul_eq (zpos_of_nat_succ 3)
      (eq.symm.trans (zmul_zero _).symm))).symm
  · intro h
    dsimp only [polynomial,equation] at h
    rw [h,zsub_self,zmul_zero] at eq
    exact zcancel hd (eq.trans (zmul_zero _).symm)

end Simplex
