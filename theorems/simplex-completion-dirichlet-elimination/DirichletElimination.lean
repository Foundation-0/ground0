import Arithmetic
import Counterexample

/-!
Exact elimination for the two slopes of three successive samples.
All fractions are represented by integer numerators and positive denominators.
Common scaling of the input coordinates allows arbitrary rational samples.
-/
namespace DirichletElimination
open CoreInit
set_option genInjectivity false
set_option genSizeOf false

def sq (x : Int) := x * x

/-- The balanced second difference with gaps a = X₂ − X₁ and b = X₃ − X₂. -/
def L (a b y₁ y₂ y₃ : Int) := b*y₁ - (a+b)*y₂ + a*y₃

section Slopes

local notation "A" => PExpr.var 0
local notation "B" => PExpr.var 1
local notation "X" => PExpr.var 2
local notation "Y" => PExpr.var 3
local notation "Z" => PExpr.var 4
local notation "T" => PExpr.var 5

theorem slopeJump (a b y₁ y₂ y₃ : Int) :
    L a b y₁ y₂ y₃ = a*(y₃-y₂) - b*(y₂-y₁) :=
  zring_eq (env := values [a,b,y₁,y₂,y₃])
    (e₁ := B*X - (A+B)*Y + A*Z) (e₂ := A*(Z-Y) - B*(Y-X)) rfl

/-- For c = p/q, this is the numerator of a(s₁−c)² + b(s₂−c)²
over abq², with s₁ = (y₂−y₁)/a and s₂ = (y₃−y₂)/b. -/
def energy (a b y₁ y₂ y₃ p q : Int) :=
  b * sq (q*(y₂-y₁) - a*p) + a * sq (q*(y₃-y₂) - b*p)

private theorem twoSquares (a b x y : Int) :
    (a+b)*(b*sq x + a*sq y) = sq (a*y - b*x) + a*b*sq (x+y) :=
  zring_eq (env := values [a,b,x,y])
    (e₁ := (A+B)*(B*(X*X) + A*(Y*Y)))
    (e₂ := (A*Y-B*X)*(A*Y-B*X) + A*B*((X+Y)*(X+Y))) rfl

private theorem residuals (a b x y p q : Int) :
    a*(q*y-b*p) - b*(q*x-a*p) = q*(a*y-b*x) ∧
    (q*x-a*p) + (q*y-b*p) = q*(x+y)-(a+b)*p :=
  ⟨zring_eq (env := values [a,b,x,y,p,q])
    (e₁ := A*(T*Y-B*Z) - B*(T*X-A*Z)) (e₂ := T*(A*Y-B*X)) rfl,
   zring_eq (env := values [a,b,x,y,p,q])
    (e₁ := (T*X-A*Z) + (T*Y-B*Z)) (e₂ := T*(X+Y)-(A+B)*Z) rfl⟩

/-- Complete the square before choosing the free slope. -/
theorem squareCompletion (a b y₁ y₂ y₃ p q : Int) :
    (a+b)*energy a b y₁ y₂ y₃ p q =
      sq q * sq (L a b y₁ y₂ y₃) + a*b*sq (q*(y₃-y₁)-(a+b)*p) := by
  obtain ⟨hd,hs⟩ := residuals a b (y₂-y₁) (y₃-y₂) p q
  have ht : (y₂-y₁) + (y₃-y₂) = y₃-y₁ :=
    zring_eq (env := values [y₁,y₂,y₃])
      (e₁ := (B-A)+(X-B)) (e₂ := X-A) rfl
  unfold energy
  rw [twoSquares, hd, hs, ht, slopeJump]
  exact congrArg (fun t => t + a*b*sq (q*(y₃-y₁)-(a+b)*p))
    (zmul_swap_pair q _ q _)

end Slopes

/-- The trial slope Ŷ = (y₃−y₁)/(a+b) is the weighted mean of the two slopes.
Its variance V is represented by Vnum/Vden and compared to every rational trial below. -/
def Vnum (a b y₁ y₂ y₃ : Int) := energy a b y₁ y₂ y₃ (y₃-y₁) (a+b)
def Vden (a b : Int) := a*b*sq (a+b)

variable {a b : Int}

theorem centerValue (ha : 0 < a) (hb : 0 < b) (y₁ y₂ y₃ : Int) :
    Vnum a b y₁ y₂ y₃ = (a+b)*sq (L a b y₁ y₂ y₃) := by
  apply zeq_of_pos_mul_eq (zpos_add_pos ha hb)
  unfold Vnum
  rw [squareCompletion, zsub_self, show sq 0 = 0 from rfl, zmul_zero, zadd_zero,
      ← zmul_assoc (a+b) (a+b)]
  rfl

/-- Exact identity ab(a+b)V = L², with the positive denominator exposed. -/
theorem weightedVariance (ha : 0 < a) (hb : 0 < b) (y₁ y₂ y₃ : Int) :
    0 < Vden a b ∧
    a*b*(a+b)*Vnum a b y₁ y₂ y₃ = Vden a b*sq (L a b y₁ y₂ y₃) := by
  have hs := zpos_add_pos ha hb
  refine ⟨zpos_mul (zpos_mul ha hb) (zpos_mul hs hs), ?_⟩
  rw [centerValue ha hb, ← zmul_assoc, zmul_assoc (a*b) (a+b) (a+b)]
  rfl

theorem varianceSign (ha : 0 < a) (hb : 0 < b) (y₁ y₂ y₃ : Int) :
    0 ≤ Vnum a b y₁ y₂ y₃ ∧ (Vnum a b y₁ y₂ y₃ = 0 ↔ L a b y₁ y₂ y₃ = 0) := by
  have hs := zpos_add_pos ha hb
  rw [centerValue ha hb]
  refine ⟨znonneg_mul (zle_of_lt hs) (zsq_nonneg _), ?_, ?_⟩
  · intro h
    exact (zsq_eq_zero_iff _).mp (zeq_of_pos_mul_eq hs (h.trans (zmul_zero _).symm))
  · intro h
    rw [h, show sq 0 = 0 from rfl, zmul_zero]

theorem gap (ha : 0 < a) (hb : 0 < b) (y₁ y₂ y₃ p q : Int) :
    sq (a+b) * energy a b y₁ y₂ y₃ p q =
      sq q * Vnum a b y₁ y₂ y₃ + (a+b)*(a*b*sq (q*(y₃-y₁)-(a+b)*p)) := by
  rw [show sq (a+b) = (a+b)*(a+b) from rfl, zmul_assoc, squareCompletion,
      zmul_add, centerValue ha hb, ← zmul_assoc, zmul_comm (a+b) (sq q), zmul_assoc]

/-- Comparison of the center with any p/q, canceling the common positive
factor ab. Equality means precisely that p/q represents the same slope. -/
theorem uniqueOptimum (ha : 0 < a) (hb : 0 < b) (y₁ y₂ y₃ p q : Int) (hq : 0 < q) :
    0 < a*b*sq q ∧
    sq q * Vnum a b y₁ y₂ y₃ ≤ sq (a+b) * energy a b y₁ y₂ y₃ p q ∧
    (sq (a+b) * energy a b y₁ y₂ y₃ p q = sq q * Vnum a b y₁ y₂ y₃ ↔
      q*(y₃-y₁) = (a+b)*p) := by
  have hs := zpos_add_pos ha hb
  have hab := zpos_mul ha hb
  rw [gap ha hb]
  refine ⟨zpos_mul hab (zpos_mul hq hq), ?_, ?_, ?_⟩
  · have h := znonneg_mul (zle_of_lt hs) (znonneg_mul (zle_of_lt hab)
      (zsq_nonneg (q*(y₃-y₁)-(a+b)*p)))
    have t := zle_add_left h (sq q * Vnum a b y₁ y₂ y₃)
    rw [zadd_zero] at t
    exact t
  · intro h
    have e := zadd_left_cancel (h.trans (zadd_zero _).symm)
    have f := zeq_of_pos_mul_eq hs (e.trans (zmul_zero _).symm)
    have g := zeq_of_pos_mul_eq hab (f.trans (zmul_zero _).symm)
    exact zeq_of_sub_eq_zero ((zsq_eq_zero_iff _).mp g)
  · intro h
    rw [h, zsub_self, show sq 0 = 0 from rfl, zmul_zero, zmul_zero, zadd_zero]

section Probe

local notation "A" => PExpr.var 0
local notation "B" => PExpr.var 1
local notation "X" => PExpr.var 2
local notation "Y" => PExpr.var 3
local notation "Z" => PExpr.var 4

/-- The weights (b, −(a+b), a) annihilate constants and the X-coordinate. -/
theorem balanced (x₁ x₂ x₃ : Int) :
    L (x₂-x₁) (x₃-x₂) 1 1 1 = 0 ∧ L (x₂-x₁) (x₃-x₂) x₁ x₂ x₃ = 0 := by
  constructor
  · rw [slopeJump, zsub_self, zmul_zero, zmul_zero, zsub_self]
  · rw [slopeJump, zmul_comm, zsub_self]

/-- Signed interval between embedded samples (x+y, x−y), using their increments. -/
def interval (dx dy : Int) := sq (dx+dy) - sq (dx-dy)

theorem intervalFactor (dx dy : Int) : interval dx dy = 4*dx*dy :=
  zring_eq (env := values [dx,dy])
    (e₁ := (A+B)*(A+B) - (A-B)*(A-B)) (e₂ := 4*A*B) rfl

/-- Difference of rows one and three of D times the balanced weights. -/
def rowDiff (a b d₁₂ d₁₃ d₂₃ : Int) :=
  (-(a+b)*d₁₂ + a*d₁₃) - (b*d₁₃ - (a+b)*d₂₃)

def delta13 (a b y₁ y₂ y₃ : Int) :=
  rowDiff a b (interval a (y₂-y₁)) (interval (a+b) (y₃-y₁)) (interval b (y₃-y₂))

theorem balancedProbe (a b y₁ y₂ y₃ : Int) :
    delta13 a b y₁ y₂ y₃ = 4*(a+b)*L a b y₁ y₂ y₃ := by
  unfold delta13
  rw [intervalFactor, intervalFactor, intervalFactor]
  exact zring_eq (env := values [a,b,y₁,y₂,y₃])
    (e₁ := (-(A+B)*(4*A*(Y-X)) + A*(4*(A+B)*(Z-X))) -
      (B*(4*(A+B)*(Z-X)) - (A+B)*(4*B*(Z-Y))))
    (e₂ := 4*(A+B)*(B*X - (A+B)*Y + A*Z)) rfl

/-- The same probe has τ = −qᵀDq = 0. It supplies no timelike reference. -/
def tau (a b y₁ y₂ y₃ : Int) :=
  -2 * (b*(-(a+b))*interval a (y₂-y₁) + b*a*interval (a+b) (y₃-y₁) +
    (-(a+b))*a*interval b (y₃-y₂))

theorem nullProbe (a b y₁ y₂ y₃ : Int) : tau a b y₁ y₂ y₃ = 0 := by
  unfold tau
  rw [intervalFactor, intervalFactor, intervalFactor]
  exact zring_eq (env := values [a,b,y₁,y₂,y₃])
    (e₁ := -2 * (B*(-(A+B))*(4*A*(Y-X)) + B*A*(4*(A+B)*(Z-X)) +
      (-(A+B))*A*(4*B*(Z-Y)))) (e₂ := 0) rfl

theorem probeSign (hs : 0 < a+b) (y₁ y₂ y₃ : Int) :
    delta13 a b y₁ y₂ y₃ ≤ 0 ↔ L a b y₁ y₂ y₃ ≤ 0 := by
  rw [balancedProbe]
  have hk : 0 < 4*(a+b) := zpos_mul (zpos_of_nat_succ 3) hs
  constructor
  · intro h
    have e := znonneg_diff_of_le h
    rw [zzero_sub, ← zmul_neg] at e
    apply zle_of_nonneg_diff
    rw [zzero_sub]
    exact znonneg_of_pos_mul_nonneg hk e
  · intro h
    have e := zle_mul_nonneg_left (zle_of_lt hk) h
    rw [zmul_zero] at e
    exact e

/-- The sign test gives nonincreasing secant slopes when a and b are positive. -/
theorem probeConcavity (hs : 0 < a+b) (y₁ y₂ y₃ : Int) :
    delta13 a b y₁ y₂ y₃ ≤ 0 ↔ a*(y₃-y₂) ≤ b*(y₂-y₁) := by
  refine (probeSign hs y₁ y₂ y₃).trans ?_
  rw [slopeJump]
  constructor
  · intro h
    have e := znonneg_diff_of_le h
    rw [zzero_sub, zneg_sub] at e
    exact zle_of_nonneg_diff e
  · intro h
    apply zle_of_nonneg_diff
    rw [zzero_sub, zneg_sub]
    exact znonneg_diff_of_le h

def shellX (r : Int) := r*r*r
def shellY (r h : Int) := r*r*h

theorem shellConcavity (r₁ r₂ r₃ h₁ h₂ h₃ : Int)
    (ha : shellX r₁ < shellX r₂) (hb : shellX r₂ < shellX r₃) :
    delta13 (shellX r₂ - shellX r₁) (shellX r₃ - shellX r₂)
      (shellY r₁ h₁) (shellY r₂ h₂) (shellY r₃ h₃) ≤ 0 ↔
    (shellX r₂ - shellX r₁) * (shellY r₃ h₃ - shellY r₂ h₂) ≤
      (shellX r₃ - shellX r₂) * (shellY r₂ h₂ - shellY r₁ h₁) :=
  probeConcavity (zpos_add_pos (zsub_pos_of_lt ha) (zsub_pos_of_lt hb)) _ _ _

end Probe

section Calibration

local notation "X" => PExpr.var 0
local notation "Y" => PExpr.var 1
local notation "Z" => PExpr.var 2
local notation "U" => PExpr.var 3
local notation "V" => PExpr.var 4
local notation "W" => PExpr.var 5

def cross (x y u v : Int) := x*v - y*u

/-- The signed double area of the triangle of samples (Xᵢ,Yᵢ). -/
theorem anchorArea (x₁ x₂ x₃ y₁ y₂ y₃ : Int) :
    cross (x₂-x₁) (y₂-y₁) (x₃-x₁) (y₃-y₁) =
      L (x₂-x₁) (x₃-x₂) y₁ y₂ y₃ :=
  zring_eq (env := values [x₁,x₂,x₃,y₁,y₂,y₃])
    (e₁ := (Y-X)*(W-U) - (V-U)*(Z-X))
    (e₂ := (Z-Y)*U - ((Y-X)+(Z-Y))*V + (Y-X)*W) rfl

theorem collinear (x₁ x₂ x₃ y₁ y₂ y₃ : Int) :
    cross (x₂-x₁) (y₂-y₁) (x₃-x₁) (y₃-y₁) = 0 ↔
      L (x₂-x₁) (x₃-x₂) y₁ y₂ y₃ = 0 := by
  rw [anchorArea]

/-- Expansion down the first row of the matrix with rows (1,Xᵢ²,Xᵢ). -/
def cadDelta (x₁ x₂ x₃ : Int) :=
  (sq x₂*x₃ - x₂*sq x₃) - sq x₁*(x₃-x₂) + x₁*(sq x₃-sq x₂)

theorem cadCross (x₁ x₂ x₃ : Int) :
    cadDelta x₁ x₂ x₃ = cross 1 x₁ 1 x₂ * cross 1 x₂ 1 x₃ * cross 1 x₃ 1 x₁ :=
  zring_eq (env := values [x₁,x₂,x₃])
    (e₁ := (Y*Y*Z - Y*(Z*Z)) - X*X*(Z-Y) + X*(Z*Z-Y*Y))
    (e₂ := (1*Y-X*1)*(1*Z-Y*1)*(1*X-Z*1)) rfl

theorem cadFactor (x₁ x₂ x₃ : Int) :
    cadDelta x₁ x₂ x₃ = -((x₂-x₁)*(x₃-x₂)*((x₂-x₁)+(x₃-x₂))) := by
  rw [cadCross]
  exact zring_eq (env := values [x₁,x₂,x₃])
    (e₁ := (1*Y-X*1)*(1*Z-Y*1)*(1*X-Z*1))
    (e₂ := -((Y-X)*(Z-Y)*((Y-X)+(Z-Y)))) rfl

def quadratic (u v w x : Int) := u + v*x + w*sq x

/-- Coefficient extraction for the CAD direction triple (1,Xᵢ).
No positive-definiteness test is needed for this determinant relation. -/
theorem cadBridge (x₁ x₂ x₃ u v c : Int) :
    L (x₂-x₁) (x₃-x₂) (quadratic u v c x₁) (quadratic u v c x₂) (quadratic u v c x₃) =
      -c * cadDelta x₁ x₂ x₃ :=
  zring_eq (env := values [x₁,x₂,x₃,u,v,c])
    (e₁ := (Z-Y)*(U+V*X+W*(X*X)) - ((Y-X)+(Z-Y))*(U+V*Y+W*(Y*Y)) +
      (Y-X)*(U+V*Z+W*(Z*Z)))
    (e₂ := -W*((Y*Y*Z - Y*(Z*Z)) - X*X*(Z-Y) + X*(Z*Z-Y*Y))) rfl

/-- For rational coefficients (u/d,v/d,c/d), clear the denominator before
using the three calibration equations. The polynomial identity also holds at d=0. -/
theorem scaledBridge {x₁ x₂ x₃ y₁ y₂ y₃ d u v c : Int}
    (h₁ : d*y₁ = quadratic u v c x₁) (h₂ : d*y₂ = quadratic u v c x₂)
    (h₃ : d*y₃ = quadratic u v c x₃) :
    d * L (x₂-x₁) (x₃-x₂) y₁ y₂ y₃ = -c * cadDelta x₁ x₂ x₃ := by
  rw [← cadBridge x₁ x₂ x₃ u v c, ← h₁, ← h₂, ← h₃]
  unfold L
  rw [zmul_add, zmul_sub, ← zmul_assoc, zmul_comm d (x₃-x₂), zmul_assoc,
      ← zmul_assoc d _ y₂, zmul_comm d ((x₂-x₁)+(x₃-x₂)), zmul_assoc _ d y₂,
      ← zmul_assoc d _ y₃, zmul_comm d (x₂-x₁), zmul_assoc _ d y₃]

theorem coefficientZero {x₁ x₂ x₃ y₁ y₂ y₃ d u v c : Int}
    (ha : x₁ < x₂) (hb : x₂ < x₃) (hd : 0 < d)
    (h₁ : d*y₁ = quadratic u v c x₁) (h₂ : d*y₂ = quadratic u v c x₂)
    (h₃ : d*y₃ = quadratic u v c x₃) :
    L (x₂-x₁) (x₃-x₂) y₁ y₂ y₃ = 0 ↔ c = 0 := by
  have e := scaledBridge h₁ h₂ h₃
  rw [cadFactor, zneg_mul_neg, zmul_comm c] at e
  have ha' := zsub_pos_of_lt ha
  have hb' := zsub_pos_of_lt hb
  have h := zpos_mul (zpos_mul ha' hb') (zpos_add_pos ha' hb')
  constructor
  · intro hz
    rw [hz, zmul_zero] at e
    exact zeq_of_pos_mul_eq h (e.symm.trans (zmul_zero _).symm)
  · intro hz
    rw [hz, zmul_zero] at e
    exact zeq_of_pos_mul_eq hd (e.trans (zmul_zero _).symm)

end Calibration

/-- X=(1³,2³,3³), with the center 48/26 and variance 5202/1729. -/
theorem shellViolation :
    L 7 19 16 25 64 = 102 ∧ delta13 7 19 16 25 64 = 10608 ∧
    cadDelta 1 8 27 = -3458 ∧ 1729 * Vnum 7 19 16 25 64 = 5202 * Vden 7 19 := by
  decide

theorem shellControl :
    L 7 19 16 36 64 = -184 ∧ delta13 7 19 16 36 64 = -19136 := by
  decide

end DirichletElimination
