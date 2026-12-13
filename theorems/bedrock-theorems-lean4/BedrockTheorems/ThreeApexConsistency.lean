/-
SPDX-License-Identifier: Apache-2.0
The coordinate formulas and Schur calculation in the first section
adapt SimplexCompletion.Gram to the shared three-apex problem.
-/
import BedrockTheorems.Arithmetic

/-!
One triangular face, three apices. Each pair is a five-vertex completion
with one missing edge. The joint graph has six vertices and lacks the three
edges among apices. Residuals here include the face Gram determinant, so
the polynomial identities require no division.
-/
namespace Bedrock.Apex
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

local notation "A" => PExpr.var 0
local notation "B" => PExpr.var 1
local notation "C" => PExpr.var 2
local notation "D" => PExpr.var 3
local notation "E" => PExpr.var 4
local notation "F" => PExpr.var 5

/-- Center minus the scaled squared distance is twice the residual. -/
theorem measured (s : Int) (b c u v : Point) :
    center s b c u v - gram s b c * dist s u v = 2 * residual s b c u v := by
  rw [norm_sub]
  exact zring_eq (env := values [gram s b c,dot s u u + dot s v v,
    proj s b c u v,dot s u v])
      (e₁ := (A*B - 2*C)-A*(B-2*D)) (e₂ := 2*(A*D-C)) rfl

section Commutative

/-- Only the multiplicative fragment of a commutative ring enters
the pair and triangle laws. -/
structure Commutative (R : Type) [Mul R] : Prop where
  assoc : ∀ x y z : R, x*y*z = x*(y*z)
  comm : ∀ x y : R, x*y = y*x

variable {R : Type} [Mul R]

def Pairs (a b c x y z : R) : Prop := x*x = a*b ∧ y*y = a*c ∧ z*z = b*c

def Cycle (a b c x y z : R) : Prop := x*y*z = a*b*c

def Compatible (a b c x y z : R) : Prop := Pairs a b c x y z ∧ Cycle a b c x y z

private theorem interchange (h : Commutative R) (a b c d : R) :
    (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [h.assoc, ← h.assoc b, h.comm b c, h.assoc c b, ← h.assoc a]

/-- The two independent sign labels of a single missing edge disappear on squaring. -/
theorem onePair (h : Commutative R) (s a b : R) :
    s*a*b*(s*a*b) = (s*a*a)*(s*b*b) := by
  rw [h.assoc s a b, h.assoc s a a, h.assoc s b b, interchange h s (a*b),
    interchange h s (a*a), interchange h a b a b]

private theorem tripleProduct (h : Commutative R) (a b c x y z : R) :
    (a*x)*(b*y)*(c*z) = (a*b*c)*(x*y*z) := by
  rw [interchange h a x, interchange h (a*b) (x*y)]

/-- Product consistency in any commutative ring, even with zero divisors.
The common scalar s allows either metric sign and any shared denominator. -/
theorem triangle (h : Commutative R) (s a b c : R) :
    s*a*b*(s*a*c)*(s*b*c) = s*a*a*(s*b*b)*(s*c*c) := by
  rw [h.assoc s a b, h.assoc s a c, h.assoc s b c, h.assoc s a a, h.assoc s b b,
    h.assoc s c c, tripleProduct h, tripleProduct h s s s (a*a),
    interchange h a b a c, h.assoc (a*a), interchange h b c b c, ← h.assoc (a*a)]

theorem rankOne (h : Commutative R) (s a b c : R) :
    Compatible (s*a*a) (s*b*b) (s*c*c) (s*a*b) (s*a*c) (s*b*c) :=
  ⟨⟨onePair h s a b, onePair h s a c, onePair h s b c⟩, triangle h s a b c⟩

theorem gauge [OfNat R 1] (h : Commutative R) (unit : ∀ a : R, 1*a = a)
    {i j k : R} (hi : i*i = 1) (hj : j*j = 1) (hk : k*k = 1) (x y z : R) :
    (i*j*x)*(i*k*y)*(j*k*z) = x*y*z := by
  have t := triangle h 1 i j k
  rw [unit, unit, unit, hi, hj, hk, unit, unit] at t
  rw [tripleProduct h, t, unit]

/-- The six signed terms in the determinant of the symmetric residual matrix. -/
def det [Add R] [Sub R] (a b c x y z : R) :=
  (a*b*c-a*(z*z)) + ((x*y*z-b*(y*y)) + (x*y*z-c*(x*x)))

/-- After the three pair tests the determinant is twice the cycle defect. -/
theorem reduced [Add R] [Sub R] [OfNat R 0] (h : Commutative R)
    (self : ∀ u : R, u-u = 0) (left : ∀ u : R, 0+u = u)
    {a b c x y z : R} (p : Pairs a b c x y z) :
    det a b c x y z = (x*y*z-a*b*c) + (x*y*z-a*b*c) := by
  unfold det
  rw [p.1,p.2.1,p.2.2, ← h.assoc a, self, left, ← h.assoc b,
    h.comm b a, h.comm c (a*b)]

end Commutative

theorem integers : Commutative Int := ⟨zmul_assoc,zmul_comm⟩

/-- Joint law for any three apices over the same triangular face. -/
theorem pinned (s : Int) (b c u v w : Point) :
    Compatible (height s b c u) (height s b c v) (height s b c w)
      (residual s b c u v) (residual s b c u w) (residual s b c v w) := by
  unfold height
  rw [schur, schur, schur, schur, schur, schur]
  exact rankOne integers _ _ _ _

theorem pinnedCycle (s : Int) (b c u v w : Point) :
    residual s b c u v * residual s b c u w * residual s b c v w =
    height s b c u * height s b c v * height s b c w :=
  (pinned s b c u v w).2

theorem measuredCycle (s : Int) (b c u v w : Point) :
    (center s b c u v - gram s b c * dist s u v) *
    (center s b c u w - gram s b c * dist s u w) *
    (center s b c v w - gram s b c * dist s v w) =
      8*(height s b c u * height s b c v * height s b c w) := by
  rw [measured, measured, measured, tripleProduct integers, pinnedCycle]
  rfl

variable {a b c x y z : Int}

theorem determinant (p : Pairs a b c x y z) :
    det a b c x y z = 2*(x*y*z-a*b*c) :=
  (reduced integers zsub_self zzero_add p).trans (ztwo_mul _).symm

theorem determinantTest (p : Pairs a b c x y z) :
    det a b c x y z = 0 ↔ Cycle a b c x y z := by
  rw [determinant p]
  unfold Cycle
  constructor
  · intro h
    exact zeq_of_sub_eq_zero (zeq_of_pos_mul_eq (zpos_of_nat_succ 1)
      (h.trans (zmul_zero _).symm))
  · intro h
    rw [h, zsub_self, zmul_zero]

theorem obstruction (bad : ¬Cycle a b c x y z) :
    ¬∃ s : Int, ∃ u v w : Point, ∃ b₀ c₀ : Point,
      height s b₀ c₀ u = a ∧ height s b₀ c₀ v = b ∧ height s b₀ c₀ w = c ∧
      residual s b₀ c₀ u v = x ∧ residual s b₀ c₀ u w = y ∧ residual s b₀ c₀ v w = z := by
  rintro ⟨s,u,v,w,b₀,c₀,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact bad (pinnedCycle s b₀ c₀ u v w)

theorem noSwitch {i j k : Int} (hi : i*i = 1) (hj : j*j = 1) (hk : k*k = 1)
    (bad : ¬Cycle a b c x y z) :
    ¬Cycle a b c (i*j*x) (i*k*y) (j*k*z) := by
  intro h
  exact bad ((gauge integers zone_mul hi hj hk x y z).symm.trans h)

section Signs

theorem squareBranches (h : x*x = y*y) : x = y ∨ x = -y := by
  have e : (x-y)*(x-(-y)) = x*x-y*y :=
    zring_eq (env := values [x,y]) (e₁ := (A-B)*(A-(-B))) (e₂ := A*A-B*B) rfl
  rw [h,zsub_self] at e
  rcases zmul_eq_zero.mp e with hx|hy
  · exact .inl (zeq_of_sub_eq_zero hx)
  · exact .inr (zeq_of_sub_eq_zero hy)

theorem failedValue (p : Pairs a b c x y z) (bad : ¬Cycle a b c x y z) :
    x*y*z = -(a*b*c) ∧ det a b c x y z = -4*(a*b*c) := by
  have e : x*y*z*(x*y*z) = (a*b*c)*(a*b*c) := by
    rw [zmul_swap_pair (x*y), zmul_swap_pair x, p.1, p.2.1, p.2.2]
    exact zring_eq (env := values [a,b,c])
      (e₁ := A*B*(A*C)*(B*C)) (e₂ := A*B*C*(A*B*C)) rfl
  cases squareBranches e with
  | inl he => exact False.elim (bad he)
  | inr he =>
    refine ⟨he, ?_⟩
    rw [determinant p,he]
    exact zring_eq (env := values [a*b*c]) (e₁ := 2*(-A-A)) (e₂ := -4*A) rfl

private theorem relative (h : x*x = y*y) : ∃ i : Int, i*i = 1 ∧ x = i*y := by
  cases squareBranches h with
  | inl e => exact ⟨1,rfl,e.trans (zone_mul y).symm⟩
  | inr e => exact ⟨-1,rfl,by rw [e,zneg_mul,zone_mul]⟩

/-- A switch changes all edges incident to one vertex. -/
def Switched (u v w x y z : Int) :=
  ∃ i j k : Int, i*i = 1 ∧ j*j = 1 ∧ k*k = 1 ∧
    x = i*j*u ∧ y = i*k*v ∧ z = j*k*w

theorem parity {u v w : Int} (hx : x*x = u*u) (hy : y*y = v*v) (hz : z*z = w*w) :
    Switched u v w x y z ↔ x*y*z = u*v*w := by
  constructor
  · rintro ⟨i,j,k,hi,hj,hk,rfl,rfl,rfl⟩
    exact gauge integers zone_mul hi hj hk _ _ _
  intro hc
  obtain ⟨i,hi,ex⟩ := relative hx
  obtain ⟨j,hj,ey⟩ := relative hy
  obtain ⟨k,hk,ez⟩ := relative hz
  by_cases h : x = 0
  · have hu : u = 0 := (zsq_eq_zero_iff _).mp (hx.symm.trans (by rw [h,zzero_mul]))
    exact ⟨j,k,1,hj,hk,rfl,by rw [hu,zmul_zero,h],by rw [zmul_one,ey],by rw [zmul_one,ez]⟩
  by_cases t : y = 0
  · have hv : v = 0 := (zsq_eq_zero_iff _).mp (hy.symm.trans (by rw [t,zzero_mul]))
    exact ⟨i,1,k,hi,rfl,hk,by rw [zmul_one,ex],by rw [hv,zmul_zero,t],by rw [zone_mul,ez]⟩
  refine ⟨1,i,j,rfl,hi,hj,by rw [zone_mul,ex],by rw [zone_mul,ey],?_⟩
  apply zcancel (zmul_ne_zero h t)
  have e := gauge integers zone_mul (i := 1) rfl hi hj u v w
  rw [zone_mul, zone_mul, ← ex, ← ey] at e
  exact hc.trans e.symm

/-- Actual normal coordinates, in integer units. The metric coefficient
may be negative. Squareness is explicit since sign alone need not supply
an integer coordinate. -/
def GramLine (s a b c x y z : Int) :=
  ∃ u v w : Int, a = s*u*u ∧ b = s*v*v ∧ c = s*w*w ∧
    x = s*u*v ∧ y = s*u*w ∧ z = s*v*w

private theorem keepSquare {i : Int} (hi : i*i = 1) (s u : Int) :
    s*(i*u)*(i*u) = s*u*u := by
  rw [zmul_assoc,zmul_swap_pair i,hi,zone_mul,zmul_assoc]

private theorem flipPair (i j s u v : Int) :
    s*(i*u)*(j*v) = i*j*(s*u*v) :=
  zring_eq (env := values [i,j,s,u,v])
    (e₁ := C*(A*D)*(B*E)) (e₂ := A*B*(C*D*E)) rfl

/-- Realization criterion, including all zero-height cases. The
witnesses for the signed squares can be chosen independently. -/
theorem consistency (s : Int) :
    GramLine s a b c x y z ↔
      (∃ u, a = s*u*u) ∧ (∃ v, b = s*v*v) ∧ (∃ w, c = s*w*w) ∧
      Compatible a b c x y z := by
  constructor
  · rintro ⟨u,v,w,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,rankOne integers _ _ _ _⟩
  rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,p,t⟩
  have ref := rankOne integers s u v w
  have e := (parity (p.1.trans ref.1.1.symm)
    (p.2.1.trans ref.1.2.1.symm) (p.2.2.trans ref.1.2.2.symm)).mpr
    (Eq.trans t (Eq.symm ref.2))
  obtain ⟨i,j,k,hi,hj,hk,ex,ey,ez⟩ := e
  exact ⟨i*u,j*v,k*w,(keepSquare hi _ _).symm,(keepSquare hj _ _).symm,
    (keepSquare hk _ _).symm,ex.trans (flipPair _ _ _ _ _).symm,
    ey.trans (flipPair _ _ _ _ _).symm,ez.trans (flipPair _ _ _ _ _).symm⟩

end Signs

/-- Pairwise admissible but jointly impossible, even after any switches. -/
theorem badTriple :
    Pairs 1 1 1 1 1 (-1 : Int) ∧ ¬Cycle 1 1 1 1 1 (-1 : Int) ∧
    det 1 1 1 1 1 (-1 : Int) = -4 ∧ ¬ GramLine 1 1 1 1 1 1 (-1) := by
  have h : ¬Cycle 1 1 1 1 1 (-1 : Int) := by unfold Cycle; decide
  exact ⟨⟨rfl,rfl,rfl⟩,h,rfl,fun e => h (((consistency 1).mp e).2.2.2.2)⟩

theorem degenerate : GramLine 1 0 4 9 0 0 (-6) :=
  ⟨0,2,-3,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem higherRank : det 1 1 1 1 0 (0 : Int) = 0 ∧ ¬Pairs 1 1 1 1 0 (0 : Int) := by
  unfold Pairs det
  decide

theorem wrongSign : GramLine (-1) (-1) (-1) (-1) (-1) (-1) (-1) ∧
    ¬GramLine 1 (-1) (-1) (-1) (-1) (-1) (-1) := by
  refine ⟨⟨1,1,1,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
  rintro ⟨u,_,_,e,_⟩
  rw [zone_mul] at e
  have t : (-1 : Int) < 0 := by decide
  exact znot_le_of_lt t (e.symm ▸ zsq_nonneg u)


/-- On the first face the two completions differ by a reflection.
All coordinates are multiplied by six, so distances squared are
multiplied by 36. The zero branch identifies the two terminals. -/
theorem firstFixture :
    let b : Point := (0,6,6)
    let c : Point := (4,3,3)
    let u : Point := (6,0,6)
    let v : Point := (6,6,0)
    gram 1 b c = 1152 ∧ height 1 b c u = 20736 ∧ height 1 b c v = 20736 ∧
    center 1 b c u v = 41472 ∧
    dot 1 u u = dot 1 v v ∧ dist 1 b u = dist 1 b v ∧ dist 1 c u = dist 1 c v ∧
    dist 1 u u = 0 ∧ dist 1 u v = 36*2 := by decide

/-- Same nine bars, squared distances 17 and 41. -/
theorem secondFixture :
    let b : Point := (0,200,0)
    let c : Point := (-63,100,84)
    let u : Point := (0,0,2)
    let v : Point := (4,0,3)
    let w : Point := (-4,0,-3)
    let g := gram 1 b c
    g = 441000000 ∧ 25*height 1 b c u = 36*g ∧ height 1 b c v = 25*g ∧
    center 1 b c u v = 29*g ∧
    dot 1 v v = dot 1 w w ∧ dist 1 b v = dist 1 b w ∧ dist 1 c v = dist 1 c w ∧
    dist 1 u v = 17 ∧ dist 1 u w = 41 := by decide

end Bedrock.Apex
