import Arithmetic

/-!
A nine-bar FCC counterexample to dropping the bulk-equality hypothesis.

For each bar, d is its displacement and r is the coefficient of free pin
motion (d on an arm, zero on a retained bar). The weight w is spring stiffness
divided by |d|². The energy row for a load f(d) = dᵀ D d and pin motion v/q
is w (q f(d) + rᵀ v)² / q². First prove that vanishing pin force certifies
the minimum over all such trials, then evaluate two cells at a common budget.
-/

set_option genInjectivity false
set_option genSizeOf false

namespace DirichletElimination.FCC
open CoreInit

structure Vec where
  x : Int
  y : Int
  z : Int

structure Bar where
  d : Vec
  r : Vec
  w : Int

def pos : List Bar → Prop
  | [] => True
  | e :: es => 0 < e.w ∧ pos es

def pair (es : List Bar) (a b : Bar → Int) :=
  es.foldr (fun e s => e.w * (a e * b e) + s) 0

def extension (f : Vec → Int) (v : Vec) (q : Int) (e : Bar) :=
  q*f e.d + (v.x*e.r.x + v.y*e.r.y + v.z*e.r.z)

def energy (es : List Bar) (f : Vec → Int) (v : Vec) (q : Int) :=
  pair es (extension f v q) (extension f v q)

def stress (es : List Bar) (f : Vec → Int) (u : Vec) (g : Vec → Int) :=
  pair es (extension f u 1) (fun e => g e.d)

/-- All three normal equations for the free pin. -/
def balanced (es : List Bar) (f : Vec → Int) (u : Vec) :=
  pair es (extension f u 1) (fun e => e.r.x) = 0 ∧
  pair es (extension f u 1) (fun e => e.r.y) = 0 ∧
  pair es (extension f u 1) (fun e => e.r.z) = 0

def minimizes (es : List Bar) (f : Vec → Int) (u : Vec) :=
  ∀ (v : Vec) (q : Int), q*q*energy es f u 1 ≤ energy es f v q

private theorem consPair (e : Bar) (es : List Bar) (a b : Bar → Int) :
    pair (e::es) a b = e.w * (a e * b e) + pair es a b := rfl

private theorem pairAdd (es : List Bar) (a b c : Bar → Int) :
    pair es a (fun e => b e + c e) = pair es a b + pair es a c := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [consPair, consPair _ _ a b, consPair _ _ a c, ih,
        zmul_add, zmul_add, zadd_four_swap]

private theorem pairMul (es : List Bar) (a b : Bar → Int) (t : Int) :
    pair es a (fun e => t * b e) = t * pair es a b := by
  induction es with
  | nil => exact (zmul_zero t).symm
  | cons e es ih =>
    rw [consPair, consPair _ _ a b, ih, zmul_add t, ← zmul_assoc (a e),
        zmul_comm (a e), zmul_assoc t, ← zmul_assoc e.w,
        zmul_comm e.w, zmul_assoc t]

private theorem work {es : List Bar} {f : Vec → Int} {u : Vec}
    (h : balanced es f u) (v : Vec) (q : Int) :
    pair es (extension f u 1) (extension f v q) = q*stress es f u f := by
  obtain ⟨hx, hy, hz⟩ := h
  change pair es (extension f u 1)
    (fun e => q*f e.d + (v.x*e.r.x + v.y*e.r.y + v.z*e.r.z)) = _
  rw [pairAdd, pairAdd, pairAdd, pairMul, pairMul, pairMul, pairMul,
      hx, hy, hz, zmul_zero, zmul_zero, zmul_zero, zadd_zero, zadd_zero, zadd_zero]
  rfl

theorem relaxedEnergy {es : List Bar} {f : Vec → Int} {u : Vec}
    (h : balanced es f u) : energy es f u 1 = stress es f u f :=
  (work h u 1).trans (zone_mul _)

private theorem tangentRow (a b q w : Int) (hw : 0 < w) :
    2*q*(w*(a*b)) ≤ w*(b*b) + q*q*(w*(a*a)) := by
  apply zle_of_nonneg_diff
  have ident : w*(b*b) + q*q*(w*(a*a)) - 2*q*(w*(a*b)) = w*((b-q*a)*(b-q*a)) := by
    open CoreInit.PExpr in
    exact zring_eq (env := values [a,b,q,w])
      (e₁ := var 3*(var 1*var 1) + var 2*var 2*(var 3*(var 0*var 0))
              - 2*var 2*(var 3*(var 0*var 1)))
      (e₂ := var 3*((var 1-var 2*var 0)*(var 1-var 2*var 0))) rfl
  rw [ident]
  exact znonneg_mul (zle_of_lt hw) (zsq_nonneg _)

private theorem tangent {es : List Bar} (hp : pos es) (a b : Bar → Int) (q : Int) :
    2*q*pair es a b ≤ pair es b b + q*q*pair es a a := by
  induction es with
  | nil =>
    change 2*q*0 ≤ 0 + q*q*0
    rw [zmul_zero, zmul_zero, zadd_zero]
    exact zle_refl _
  | cons e es ih =>
    rw [consPair, consPair _ _ b b, consPair _ _ a a, zmul_add (2*q),
        zmul_add (q*q), zadd_four_swap (e.w*(b e*b e))]
    exact zle_add_both (tangentRow _ _ _ _ hp.1) (ih hp.2)

/-- The tangent inequality applies to every integer-scaled rational trial. -/
theorem minimum {es : List Bar} {f : Vec → Int} {u : Vec}
    (hp : pos es) (h : balanced es f u) : minimizes es f u := by
  intro v q
  have t := tangent hp (extension f u 1) (extension f v q) q
  rw [work h, ← relaxedEnergy h] at t
  change 2*q*(q*energy es f u 1) ≤ energy es f v q + q*q*energy es f u 1 at t
  rw [zmul_assoc 2, ← zmul_assoc q, ztwo_mul, zadd_comm (energy es f v q)] at t
  exact zle_of_add_le_add_left t

/-! Coordinates in twelfths. Both cells use the five terminal bars of K₄
other than 23, plus four arms ending at the interior pin. -/

def b₀ : Vec := ⟨0,0,0⟩
def b₁ : Vec := ⟨0,12,12⟩
def b₂ : Vec := ⟨12,0,12⟩
def b₃ : Vec := ⟨12,12,0⟩
def p : Vec := ⟨9,6,6⟩

def sub (v u : Vec) : Vec := ⟨v.x-u.x, v.y-u.y, v.z-u.z⟩
def fixed (a b : Vec) (w : Int) : Bar := ⟨sub b a, b₀, w⟩
def arm (a pin : Vec) (w : Int) : Bar := ⟨sub pin a, sub pin a, w⟩

def cell (pin : Vec) (w₀₁ mixed light heavy : Int) :=
  [fixed b₀ b₁ w₀₁, fixed b₀ b₂ mixed, fixed b₀ b₃ mixed,
   fixed b₁ b₂ mixed, fixed b₁ b₃ mixed,
   arm b₀ pin light, arm b₁ pin light, arm b₂ pin heavy, arm b₃ pin heavy]

/-- The factors 28971 and 2816 bring both cleared material budgets to the
same integer. The resulting spring constants are checked below. -/
def reference := cell ⟨8,6,6⟩ (28971*561) (28971*374) (28971*2376) (28971*7344)
def alternative := cell p (2816*6732) (2816*5049) (2816*16560) (2816*62560)

def xx (d : Vec) := d.x*d.x
def yy (d : Vec) := d.y*d.y
def zz (d : Vec) := d.z*d.z
def yz (d : Vec) := d.y*d.z
def zx (d : Vec) := d.z*d.x
def xy (d : Vec) := d.x*d.y
def normSq (d : Vec) := xx d + yy d + zz d
def spring (e : Bar) := e.w * normSq e.d
def budget (es : List Bar) := es.foldr (fun e s => spring e * normSq e.d + s) 0

/-- Barycentric weights (1,1,3,3)/8, hence a strictly interior pin. -/
theorem interior :
    8*p.x = b₀.x + b₁.x + 3*b₂.x + 3*b₃.x ∧
    8*p.y = b₀.y + b₁.y + 3*b₂.y + 3*b₃.y ∧
    8*p.z = b₀.z + b₁.z + 3*b₂.z + 3*b₃.z := ⟨rfl,rfl,rfl⟩

def pattern (k₀₁ kₘ k : Int) := [k₀₁,kₘ,kₘ,kₘ,kₘ,k,k,2*k,2*k]

/-- Both spring ratios are exactly 2. After normalizing the light arms to 1,
the alternative retains 88/115 on 01 and 66/115 on all four mixed bars. -/
theorem springRatios :
    reference.map (fun e => 6*spring e) =
      pattern (3*9361573056) (2*9361573056) (6*9361573056) ∧
    alternative.map (fun e => 115*spring e) =
      pattern (88*7134842880) (66*7134842880) (115*7134842880) := ⟨rfl,rfl⟩

theorem positiveReference : pos reference :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, trivial⟩

theorem positiveAlternative : pos alternative :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, trivial⟩

theorem commonBudget :
    0 < budget reference ∧ budget reference = budget alternative := ⟨by decide, rfl⟩

/-- Take dilation at amplitude 115 so that the relaxed motion is integral. -/
def dilation (d : Vec) := 115 * normSq d
def hydroPin : Vec := ⟨-459,0,0⟩
def shearPin : Vec := ⟨0,-3,-6⟩
def referencePin : Vec := ⟨0,-2,-6⟩

theorem hydroBalance : balanced alternative dilation hydroPin := ⟨rfl,rfl,rfl⟩
theorem shearBalance : balanced alternative xy shearPin := ⟨rfl,rfl,rfl⟩
theorem referenceBalance : balanced reference xy referencePin := ⟨rfl,rfl,rfl⟩

/-- Control: under dilation the original pin remains stationary and the
reference cell does attain the affine bulk bound. -/
theorem referenceBulk :
    minimizes reference dilation b₀ ∧
    energy reference dilation b₀ 1 = 115*115*budget reference :=
  ⟨minimum positiveReference (show balanced reference dilation b₀ from ⟨rfl,rfl,rfl⟩), rfl⟩

/-- All six entries of the normalized hydrostatic response, in engineering
order. Each diagonal entry equals 352/1073 and each shear entry vanishes. -/
theorem decoupled :
    1073 * stress alternative dilation hydroPin xx = 352 * (115 * budget alternative) ∧
    1073 * stress alternative dilation hydroPin yy = 352 * (115 * budget alternative) ∧
    1073 * stress alternative dilation hydroPin zz = 352 * (115 * budget alternative) ∧
    stress alternative dilation hydroPin yz = 0 ∧
    stress alternative dilation hydroPin zx = 0 ∧
    stress alternative dilation hydroPin xy = 0 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A counterexample to the shear maximum without the bulk-equality
hypothesis. Divide the dilation energy by 115² times the common budget for
9K/(Eρ), and the unit engineering shear energy by the budget for C₆₆/(Eρ). -/
theorem bulkHypothesisEssential :
    minimizes alternative dilation hydroPin ∧
    minimizes alternative xy shearPin ∧
    minimizes reference xy referencePin ∧
    1073 * energy alternative dilation hydroPin 1 = 1056 * (115*115*budget alternative) ∧
    energy alternative dilation hydroPin 1 < 115*115*budget alternative ∧
    24 * energy reference xy referencePin 1 = budget reference ∧
    3219 * energy alternative xy shearPin 1 = 176 * budget alternative ∧
    energy reference xy referencePin 1 < energy alternative xy shearPin 1 :=
  ⟨minimum positiveAlternative hydroBalance, minimum positiveAlternative shearBalance,
   minimum positiveReference referenceBalance, rfl, by decide, rfl, rfl, by decide⟩

end DirichletElimination.FCC
