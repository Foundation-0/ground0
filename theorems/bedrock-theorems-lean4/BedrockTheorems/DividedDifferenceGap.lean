import BedrockTheorems.Arithmetic

/-!
Divided differences, exact projection and power envelopes.
Integer identities use common denominators. In particular, a degree p
homogeneous comparison at rational nodes uᵢ/H scales by H^p for H > 0.
-/
set_option genInjectivity false
set_option genSizeOf false
namespace Bedrock.Differences
open CoreInit

local notation "A" => PExpr.var 0
local notation "B" => PExpr.var 1
local notation "C" => PExpr.var 2
local notation "D" => PExpr.var 3
local notation "E" => PExpr.var 4
local notation "F" => PExpr.var 5
local notation "G" => PExpr.var 6
local notation "H" => PExpr.var 7

/-- Right-recursive integer power, exposing each multiplication. -/
def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => power x n * x

local infixr:80 "↑ⁿ" => power

theorem powerOfNat (x : Nat) : ∀ n : Nat, Int.ofNat x ↑ⁿ n = Int.ofNat (x^n)
  | 0 => rfl
  | n+1 => by
    change Int.ofNat x ↑ⁿ n * Int.ofNat x = _
    rw [powerOfNat x n]
    rfl

theorem powStep (x : Int) (n : Nat) : x↑ⁿ(n+1) = x↑ⁿn * x := rfl

theorem powHead (x : Int) (n : Nat) : x↑ⁿ(n+1) = x * x↑ⁿn := zmul_comm _ _

theorem powSum (x : Int) (a : Nat) : ∀ b : Nat, x↑ⁿ(a+b) = x↑ⁿa * x↑ⁿb
  | 0 => (zmul_one _).symm
  | b+1 => by rw [nat_add_succ, powStep x (a+b), powSum x a b, powStep x b, zmul_assoc]

theorem powerPositive {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < x↑ⁿn
  | 0 => zpos_of_nat_succ 0
  | n+1 => zpos_mul (powerPositive hx n) hx

theorem powerIncreasing {x y : Int} (hx : 0 < x) (h : x < y) :
    ∀ n : Nat, x↑ⁿ(n+1) < y↑ⁿ(n+1)
  | 0 => by rw [powStep, powStep, show x↑ⁿ0 = 1 from rfl, show y↑ⁿ0 = 1 from rfl,
                zone_mul, zone_mul]; exact h
  | n+1 => zlt_trans (zlt_mul_pos_right hx (powerIncreasing hx h n))
      (zlt_mul_pos_left (powerPositive (zlt_trans hx h) (n+1)) h)

/-- Coefficient of zⁿ in ∏ᵢ z/(1−xᵢ z). For k nodes this is
the complete homogeneous function of degree n−k, zero below degree k. -/
def coeff : Nat → List Int → Int
  | 0, [] => 1
  | 0, _::_ => 0
  | _+1, [] => 0
  | n+1, x::xs => coeff n xs + x * coeff n (x::xs)

/-- The index p+1 makes the one-node case evaluation of X^p. -/
def dd (p : Nat) (xs : List Int) := coeff (p+1) xs

theorem evalSingle (x : Int) : ∀ p : Nat, dd p [x] = x↑ⁿp
  | 0 => by change 1+x*0 = 1; rw [zmul_zero, zadd_zero]
  | p+1 => by
    change 0 + x * dd p [x] = x↑ⁿ(p+1)
    rw [zzero_add, evalSingle x p, powHead]

/-- Newton's recursion with the divisor retained. It also holds
with repeated interior and exterior nodes. -/
theorem newton (x y : Int) (xs : List Int) : ∀ n : Nat,
    coeff n (x::xs) - coeff n (y::xs) = (x-y) * coeff n (x::y::xs)
  | 0 => (zmul_zero _).symm
  | n+1 => by
    change (coeff n xs + x*coeff n (x::xs)) - (coeff n xs + y*coeff n (y::xs)) =
      (x-y)*(coeff n (y::xs) + x*coeff n (x::y::xs))
    have aux (u a b : Int) :
        (u+x*a)-(u+y*b) = (x-y)*b + x*(a-b) :=
      zring_eq (env := values [u,x,a,y,b])
        (e₁ := (A+B*C)-(A+D*E)) (e₂ := (B-D)*E + B*(C-E)) rfl
    rw [aux, newton x y xs n, zmul_add (x-y), ← zmul_assoc x, zmul_comm x (x-y), zmul_assoc]

theorem belowDegree (xs : List Int) : ∀ n : Nat,
    n < xs.length → coeff n xs = 0 := by
  intro n
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => intro h; exact False.elim (Nat.lt_irrefl _ h)
    | cons x xs => intro _; rfl
  | succ n ih =>
    cases xs with
    | nil => intro h; exact False.elim (Nat.not_lt_zero _ h)
    | cons x xs =>
      intro h
      change coeff n xs + x * coeff n (x::xs) = 0
      rw [ih xs (Nat.lt_of_succ_lt_succ h), ih (x::xs) (Nat.lt_trans (Nat.lt_succ_self n) h),
        zmul_zero, zadd_zero]

theorem leading : ∀ xs : List Int, coeff xs.length xs = 1
  | [] => rfl
  | x::xs => by
    change coeff xs.length xs + x*coeff xs.length (x::xs) = 1
    rw [leading xs, belowDegree (x::xs) xs.length (Nat.lt_succ_self _), zmul_zero, zadd_zero]

theorem secant (x m : Int) (p : Nat) : x↑ⁿp - m↑ⁿp = (x-m)*dd p [x,m] := by
  have h := newton x m [] (p+1)
  change dd p [x] - dd p [m] = _ at h
  rw [evalSingle, evalSingle] at h
  exact h

theorem tangent (m : Int) : ∀ n : Nat, dd (n+1) [m,m] = Int.ofNat (n+1) * m↑ⁿn
  | 0 => by
    change dd 0 [m] + m*dd 0 [m,m] = 1*1
    rw [evalSingle, show dd 0 [m,m] = 0 from belowDegree [m,m] 1 (Nat.lt_succ_self 1), zmul_zero, zadd_zero]
    rfl
  | n+1 => by
    change dd (n+1) [m] + m * dd (n+1) [m,m] = (Int.ofNat (n+1) + 1) * m↑ⁿ(n+1)
    rw [evalSingle, tangent m n, zadd_mul, zone_mul, powHead,
      ← zmul_assoc m, zmul_comm m (Int.ofNat (n+1)), zmul_assoc, zadd_comm]

/-- A tangent remainder of degree n+1. Degree one is allowed. -/
def gap (n : Nat) (x m : Int) :=
  x↑ⁿ(n+1) - m↑ⁿ(n+1) - Int.ofNat (n+1) * m↑ⁿn * (x-m)

/-- The exact confluent factorization, valid even at x = m. -/
theorem gapFactor (n : Nat) (x m : Int) :
    gap n x m = (x-m)*(x-m)*dd (n+1) [x,m,m] := by
  have h : dd (n+1) [x,m] - dd (n+1) [m,m] = (x-m)*dd (n+1) [x,m,m] :=
    newton x m [m] (n+2)
  unfold gap
  rw [secant, ← tangent, zmul_comm (dd _ _), ← zmul_sub, h, zmul_assoc]

theorem quotientNonnegative {x m : Int} (hx : 0 < x) (hm : 0 < m) :
    ∀ n : Nat, 0 ≤ dd (n+1) [x,m,m]
  | 0 => by rw [show dd 1 [x,m,m] = 0 from belowDegree [x,m,m] 2 (Nat.lt_succ_self 2)]; exact zle_refl 0
  | n+1 => by
    change 0 ≤ dd (n+1) [m,m] + x*dd (n+1) [x,m,m]
    rw [tangent]
    exact znonneg_add (zle_of_lt (zpos_mul (zpos_of_nat_succ n) (powerPositive hm n)))
      (znonneg_mul (zle_of_lt hx) (quotientNonnegative hx hm n))

theorem quotientPositive {x m : Int} (hx : 0 < x) (hm : 0 < m) (n : Nat) :
    0 < dd (n+2) [x,m,m] := by
  change 0 < dd (n+1) [m,m] + x*dd (n+1) [x,m,m]
  rw [tangent]
  exact zpos_add_nonneg (zpos_mul (zpos_of_nat_succ n) (powerPositive hm n))
    (znonneg_mul (zle_of_lt hx) (quotientNonnegative hx hm n))

theorem gapSign {x m : Int} (hx : 0 < x) (hm : 0 < m) (n : Nat) :
    0 ≤ gap (n+1) x m ∧ (gap (n+1) x m = 0 ↔ x = m) := by
  rw [gapFactor]
  have hp := quotientPositive hx hm n
  refine ⟨znonneg_mul (zsq_nonneg _) (zle_of_lt hp), ?_, ?_⟩
  · intro h
    rw [zmul_comm] at h
    exact zeq_of_sub_eq_zero ((zsq_eq_zero_iff _).mp
      (zeq_of_pos_mul_eq hp (h.trans (zmul_zero _).symm)))
  · intro h
    rw [h, zsub_self, zzero_mul, zzero_mul]

theorem cubic (x m : Int) : gap 2 x m = (x-m)*(x-m)*(x+2*m) := by
  rw [gapFactor]
  change (x-m)*(x-m)*(dd 2 [m,m]+x*dd 2 [x,m,m]) = _
  have h : dd 2 [x,m,m] = 1 := leading [x,m,m]
  rw [h, zmul_one, tangent m 1, powStep, show m↑ⁿ0 = 1 from rfl, zone_mul, zadd_comm]
  rfl

section Envelopes
/-! Let Q=q+1, D=d+1, P=Q+D. This indexing retains Q=1 and D=1. -/

def top (q d : Nat) := (q+1) + (d+1)

/-- Q times the stationary two-power remainder. -/
def mixed (q d : Nat) (x m : Int) :=
  Int.ofNat (q+1) * (x↑ⁿ(top q d) - m↑ⁿ(top q d)) -
  Int.ofNat (top q d) * m↑ⁿ(d+1) * (x↑ⁿ(q+1) - m↑ⁿ(q+1))

/-- A positive decomposition of the mixed quotient into two Taylor
quotients and one monomial. The second quotient uses the other base point. -/
def mixCoeff (q d : Nat) (x m : Int) :=
  Int.ofNat (q+1)*x↑ⁿ(q+1)*dd (d+1) [x,m,m] +
  Int.ofNat (d+1)*m↑ⁿ(d+1)*dd (q+1) [m,x,x] +
  Int.ofNat (q+1)*Int.ofNat (d+1)*x↑ⁿq*m↑ⁿd

private theorem mixedExpansion (Q R x m u v w z : Int) :
    Q*(u*x*(v*x)-w*m*(z*m)) - (Q+R)*(z*m)*(u*x-w*m) =
    Q*(u*x)*(v*x-z*m-R*z*(x-m)) + R*(z*m)*(w*m-u*x-Q*u*(m-x)) +
    (x-m)*(x-m)*(Q*R*u*z) :=
  zring_eq (env := values [Q,R,x,m,u,v,w,z])
    (e₁ := A*(E*C*(F*C)-G*D*(H*D)) - (A+B)*(H*D)*(E*C-G*D))
    (e₂ := A*(E*C)*(F*C-H*D-B*H*(C-D)) + B*(H*D)*(G*D-E*C-A*E*(D-C)) +
      (C-D)*(C-D)*(A*B*E*H)) rfl

theorem mixedFactor (q d : Nat) (x m : Int) :
    mixed q d x m = (x-m)*(x-m)*mixCoeff q d x m := by
  have h : mixed q d x m =
      Int.ofNat (q+1)*x↑ⁿ(q+1)*gap d x m + Int.ofNat (d+1)*m↑ⁿ(d+1)*gap q m x +
      (x-m)*(x-m)*(Int.ofNat (q+1)*Int.ofNat (d+1)*x↑ⁿq*m↑ⁿd) := by
    unfold mixed top
    rw [powSum x (q+1) (d+1), powSum m (q+1) (d+1)]
    exact mixedExpansion (Int.ofNat (q+1)) (Int.ofNat (d+1)) x m
      (x↑ⁿq) (x↑ⁿd) (m↑ⁿq) (m↑ⁿd)
  have e : (m-x)*(m-x) = (x-m)*(x-m) :=
    zring_eq (env := values [m,x]) (e₁ := (A-B)*(A-B)) (e₂ := (B-A)*(B-A)) rfl
  unfold mixCoeff
  rw [h, gapFactor, gapFactor, e, zmul_add ((x-m)*(x-m)), zmul_add ((x-m)*(x-m))]
  have commute (a b c : Int) : a*(b*c) = b*(a*c) := by
    rw [← zmul_assoc, zmul_comm a b, zmul_assoc]
  rw [commute (Int.ofNat (q+1)*x↑ⁿ(q+1)) ((x-m)*(x-m)),
      commute (Int.ofNat (d+1)*m↑ⁿ(d+1)) ((x-m)*(x-m))]

theorem mixCoeffPositive {x m : Int} (hx : 0 < x) (hm : 0 < m) (q d : Nat) :
    0 < mixCoeff q d x m :=
  znonneg_add_pos
    (znonneg_add
      (znonneg_mul (zle_of_lt (zpos_mul (zpos_of_nat_succ q) (powerPositive hx (q+1))))
        (quotientNonnegative hx hm d))
      (znonneg_mul (zle_of_lt (zpos_mul (zpos_of_nat_succ d) (powerPositive hm (d+1))))
        (quotientNonnegative hm hx q)))
    (zpos_mul (zpos_mul (zpos_mul (zpos_of_nat_succ q) (zpos_of_nat_succ d))
      (powerPositive hx q)) (powerPositive hm d))

theorem strictMinimum {x m : Int} (hx : 0 < x) (hm : 0 < m) (he : x ≠ m) (q d : Nat) :
    0 < mixed q d x m := by
  rw [mixedFactor]
  exact zpos_mul (posSq (fun h => he (zeq_of_sub_eq_zero h))) (mixCoeffPositive hx hm q d)

theorem mixedCubic (x m : Int) : mixed 1 0 x m = gap 2 m x := by
  rw [cubic]
  have h (a : Int) : a↑ⁿ1 = a := zone_mul _
  change 2*(x↑ⁿ3-m↑ⁿ3)-3*m↑ⁿ1*(x↑ⁿ2-m↑ⁿ2) = _
  rw [powStep x 2, powStep m 2, powStep x 1, powStep m 1, h, h]
  exact zring_eq (env := values [x,m])
    (e₁ := 2*(A*A*A-B*B*B)-3*B*(A*A-B*B)) (e₂ := (B-A)*(B-A)*(B+2*A)) rfl

/-- Signed second contrast, arranged in secant form. -/
def contrast (a b y z w : Int) := a*(w-z) - b*(z-y)

def shell (q d : Nat) (r m s : Int) :=
  contrast (m↑ⁿ(top q d)-r↑ⁿ(top q d)) (s↑ⁿ(top q d)-m↑ⁿ(top q d))
    (r↑ⁿ(q+1)) (m↑ⁿ(q+1)) (s↑ⁿ(q+1))

/-- Exact margin, with no division by either secant length or Q. -/
theorem shellMargin (q d : Nat) (r m s : Int) :
    (Int.ofNat (top q d)*m↑ⁿ(d+1)) * (-shell q d r m s) =
    (s↑ⁿ(top q d)-m↑ⁿ(top q d))*mixed q d r m +
    (m↑ⁿ(top q d)-r↑ⁿ(top q d))*mixed q d s m := by
  have decomp (x y z a b c Q R : Int) :
      R*(-((y-x)*(c-b)-(z-y)*(b-a))) =
        (z-y)*(Q*(x-y)-R*(a-b)) + (y-x)*(Q*(z-y)-R*(c-b)) :=
    zring_eq (env := values [x,y,z,a,b,c,Q,R])
      (e₁ := H*(-((B-A)*(F-E)-(C-B)*(E-D))))
      (e₂ := (C-B)*(G*(A-B)-H*(D-E)) + (B-A)*(G*(C-B)-H*(F-E))) rfl
  exact decomp _ _ _ _ _ _ _ _

theorem shellSign {r m s : Int} (hr : 0 < r) (hl : r < m) (hu : m < s) (q d : Nat) :
    shell q d r m s < 0 := by
  have hm := zlt_trans hr hl
  have hs := zlt_trans hm hu
  have ha := zsub_pos_of_lt (powerIncreasing hr hl ((q+1)+d))
  have hb := zsub_pos_of_lt (powerIncreasing hm hu ((q+1)+d))
  have hp : 0 < Int.ofNat (top q d)*m↑ⁿ(d+1) := zpos_mul (zpos_of_nat_succ ((q+1)+d)) (powerPositive hm (d+1))
  apply zlt_of_sub_pos
  rw [zzero_sub]
  apply zpos_of_pos_mul_pos hp
  rw [shellMargin]
  exact zpos_add_pos
    (zpos_mul hb (strictMinimum hr hm (zne_of_lt hl) q d))
    (zpos_mul ha (strictMinimum hs hm (fun e => zne_of_lt hu e.symm) q d))

end Envelopes

section Barycentric

def total (f : Int → Int) : List Int → Int
  | [] => 0
  | x::xs => f x + total f xs

def product (f : Int → Int) : List Int → Int
  | [] => 1
  | x::xs => f x * product f xs

/-- Product with the first occurrence of u omitted. -/
def skipOne (f : Int → Int) (u : Int) : List Int → Int
  | [] => 1
  | x::xs => if u = x then product f xs else f x * skipOne f u xs

theorem splitProduct (f : Int → Int) {u : Int} :
    ∀ {xs : List Int}, u ∈ xs → product f xs = f u * skipOne f u xs
  | _::_, .head _ => by rw [product, skipOne, ite_eq_left rfl]
  | x::xs, .tail _ h => by
    rw [product, skipOne]
    by_cases he : u = x
    · rw [ite_eq_left he, he]
    · rw [ite_eq_right he, splitProduct f h, ← zmul_assoc, zmul_comm (f x), zmul_assoc]

private theorem prodNZ (f : Int → Int) : ∀ (xs : List Int),
    (∀ u, u ∈ xs → f u ≠ 0) → product f xs ≠ 0
  | [], _ => by change (1 : Int) ≠ 0; decide
  | x::xs, h => zmul_ne_zero (h x (.head _)) (prodNZ f xs (fun u hu => h u (.tail x hu)))

def divisor (xs : List Int) (u : Int) := skipOne (fun z => u-z) u xs

/-- Equivalently, every difference product at a node is nonzero. -/
def Separated (xs : List Int) := ∀ u, u ∈ xs → divisor xs u ≠ 0

def Weights (xs : List Int) (w : Int → Int) (scale : Int) :=
  ∀ u, u ∈ xs → w u * divisor xs u = scale

/-- Explicit integer weights with one common nonzero denominator. -/
theorem makeWeights {xs : List Int} (h : Separated xs) :
    ∃ scale : Int, scale ≠ 0 ∧ ∃ w : Int → Int, Weights xs w scale := by
  refine ⟨product (divisor xs) xs, prodNZ _ _ h, fun u => skipOne (divisor xs) u xs, ?_⟩
  intro u hu
  rw [zmul_comm]
  exact (splitProduct _ hu).symm

variable {xs : List Int} {x y scale : Int} {w : Int → Int}

private theorem apart (hs : scale ≠ 0) (hw : Weights (x::xs) w scale)
    (h : x ∈ xs) : False := by
  have e := hw x (.head _)
  unfold divisor at e
  rw [skipOne, ite_eq_left rfl, splitProduct _ h, zsub_self, zzero_mul, zmul_zero] at e
  exact hs e.symm

private def dropWeight (w : Int → Int) (x z : Int) := w z * (z-x)

private theorem dropFirst (hs : scale ≠ 0) (hw : Weights (x::xs) w scale) :
    Weights xs (dropWeight w x) scale := by
  intro u hu
  have e := hw u (.tail x hu)
  have ne : u ≠ x := fun eq => apart hs hw (eq ▸ hu)
  unfold divisor at e
  rw [skipOne, ite_eq_right ne, ← zmul_assoc] at e
  exact e

private theorem exchange (hs : scale ≠ 0) (hw : Weights (x::y::xs) w scale) :
    Weights (y::x::xs) w scale := by
  have ne : x ≠ y := by
    intro e
    subst x
    exact apart hs hw (.head _)
  intro u hu
  by_cases eq : u = x
  · subst u
    have e := hw x (.head _)
    unfold divisor at *
    rw [skipOne, ite_eq_right ne, skipOne, ite_eq_left rfl]
    rw [skipOne, ite_eq_left rfl, product] at e
    exact e
  by_cases eq' : u = y
  · subst u
    have e := hw y (.tail _ (.head _))
    unfold divisor at *
    rw [skipOne, ite_eq_left rfl, product]
    rw [skipOne, ite_eq_right eq, skipOne, ite_eq_left rfl] at e
    exact e
  have hu' : u ∈ xs := by
    cases hu with
    | head _ => exact False.elim (eq' rfl)
    | tail _ h =>
      cases h with
      | head _ => exact False.elim (eq rfl)
      | tail _ h' => exact h'
  have e := hw u (.tail _ (.tail _ hu'))
  unfold divisor at *
  rw [skipOne, ite_eq_right eq, skipOne, ite_eq_right eq'] at e
  rw [skipOne, ite_eq_right eq', skipOne, ite_eq_right eq, ← zmul_assoc (u-y), zmul_comm (u-y), zmul_assoc]
  exact e

def observe (w f : Int → Int) := total (fun t => w t*f t)

private theorem dropDiff (w f : Int → Int) (x y : Int) : ∀ xs : List Int,
    observe (dropWeight w y) f xs - observe (dropWeight w x) f xs =
      (x-y)*observe w f xs
  | [] => (zmul_zero _).symm
  | z::zs => by
    have h (u v a b : Int) :
        (u*(z-y)*v+a) - (u*(z-x)*v+b) = (x-y)*(u*v) + (a-b) :=
      zring_eq (env := values [u,v,a,b,x,y,z])
        (e₁ := (A*(G-F)*B+C) - (A*(G-E)*B+D)) (e₂ := (E-F)*(A*B) + (C-D)) rfl
    change (w z*(z-y)*f z + observe (dropWeight w y) f zs) -
      (w z*(z-x)*f z + observe (dropWeight w x) f zs) = (x-y)*(w z*f z + observe w f zs)
    rw [h, dropDiff w f x y zs, zmul_add]

/-- The linear combination of observations obeys the same
denominator-cleared recursion for arbitrary ordinates. -/
theorem weightedNewton (w f : Int → Int) (x y : Int) (xs : List Int) :
    observe (dropWeight w y) f (x::xs) - observe (dropWeight w x) f (y::xs) =
      (x-y)*observe w f (x::y::xs) := by
  have h (u v a b c d : Int) :
      (u*(x-y)*a+c) - (v*(y-x)*b+d) = (x-y)*(u*a+v*b) + (c-d) :=
    zring_eq (env := values [u,v,a,b,c,d,x,y])
      (e₁ := (A*(G-H)*C+E) - (B*(H-G)*D+F)) (e₂ := (G-H)*(A*C+B*D)+(E-F)) rfl
  change (w x*(x-y)*f x + observe (dropWeight w y) f xs) -
    (w y*(y-x)*f y + observe (dropWeight w x) f xs) =
    (x-y)*(w x*f x + (w y*f y + observe w f xs))
  rw [h, dropDiff, ← zmul_add, zadd_assoc]

/-- Newton and Lagrange representations coincide for all powers.
The common denominator and all differences are explicit integers. -/
theorem barycentric (p : Nat) (hs : scale ≠ 0) :
    ∀ (xs : List Int) (x : Int) (w : Int → Int), Weights (x::xs) w scale →
    observe w (fun u => u↑ⁿp) (x::xs) = scale * dd p (x::xs)
  | [], x, w, hw => by
    have e := hw x (.head _)
    unfold divisor at e
    rw [skipOne, ite_eq_left rfl, product, zmul_one] at e
    change w x*x↑ⁿp + 0 = _
    rw [e, zadd_zero, evalSingle]
  | y::xs, x, w, hw => by
    have ne : x-y ≠ 0 := by
      intro h
      have e := zeq_of_sub_eq_zero h
      subst x
      exact apart hs hw (.head _)
    apply zcancel ne
    rw [← weightedNewton, barycentric p hs xs x _ (dropFirst hs (exchange hs hw)),
        barycentric p hs xs y _ (dropFirst hs hw), ← zmul_sub]
    have h : dd p (x::xs) - dd p (y::xs) = (x-y)*dd p (x::y::xs) := newton x y xs (p+1)
    rw [h, ← zmul_assoc, zmul_comm scale, zmul_assoc]

theorem annihilate (hs : scale ≠ 0) (hw : Weights (x::xs) w scale)
    {p : Nat} (hp : p < xs.length) : observe w (fun u => u↑ⁿp) (x::xs) = 0 := by
  rw [barycentric p hs xs x w hw]
  unfold dd
  rw [belowDegree _ _ (Nat.succ_lt_succ hp), zmul_zero]

theorem extractLeading (hs : scale ≠ 0) (hw : Weights (x::xs) w scale) :
    observe w (fun u => u↑ⁿxs.length) (x::xs) = scale := by
  rw [barycentric xs.length hs xs x w hw]
  change scale * coeff (x::xs).length (x::xs) = _
  rw [leading, zmul_one]

end Barycentric

section Confluent

/-- Pascal's triangle, extended by zero outside the triangle. -/
def binomial : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => binomial n k + binomial n (k+1)

theorem beyond : ∀ n k : Nat, n < k → binomial n k = 0
  | 0, 0, h => False.elim (Nat.lt_irrefl _ h)
  | 0, _+1, _ => rfl
  | _+1, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n+1, k+1, h => by
    rw [binomial, beyond n k (Nat.lt_of_succ_lt_succ h),
      beyond n (k+1) (Nat.lt_trans (Nat.lt_succ_self n) h)]
    rfl

theorem diagonal : ∀ n : Nat, binomial n n = 1
  | 0 => rfl
  | n+1 => by rw [binomial, diagonal n, beyond n _ (Nat.lt_succ_self _), zadd_zero]

def repeated (m : Int) : Nat → List Int
  | 0 => [m]
  | r+1 => m::repeated m r

theorem repeatedLength (m : Int) : ∀ r : Nat, (repeated m r).length = r+1
  | 0 => rfl
  | r+1 => congrArg Nat.succ (repeatedLength m r)

/-- At r+1 equal nodes the coefficient is the normalized derivative
of degree r of X^(r+n), including the case of a zero node. -/
theorem confluent (m : Int) : ∀ r n : Nat,
    dd (r+n) (repeated m r) = binomial (r+n) r * m↑ⁿn := by
  intro r
  induction r with
  | zero =>
    intro n
    rw [nat_zero_add, repeated, evalSingle]
    have h : binomial n 0 = 1 := by cases n <;> rfl
    rw [h, zone_mul]
  | succ r ih =>
    intro n
    induction n with
    | zero =>
      rw [nat_add_zero, diagonal]
      unfold dd
      rw [← repeatedLength m (r+1), leading]
      rfl
    | succ n jh =>
      change dd (r+1+n) (repeated m r) + m*dd (r+1+n) (repeated m (r+1)) =
        binomial (r+1+n+1) (r+1)*m↑ⁿ(n+1)
      rw [jh, binomial, nat_succ_add r n, ← nat_add_succ r n, ih (n+1), zadd_mul, powHead,
        ← zmul_assoc m, zmul_comm m (binomial _ _), zmul_assoc]

end Confluent

section Projection

/-- A segment stores its left node, length and the negative cumulative weight. -/
structure Segment where
  left : Int
  width : Int
  gamma : Int

def segments (w : Int → Int) : Int → Int → List Int → List Segment
  | _, _, [] => []
  | c, x, y::xs => ⟨x,y-x,c-w x⟩ :: segments w (c-w x) y xs

def Secants (f s : Int → Int) : Int → List Int → Prop
  | _, [] => True
  | x, y::xs => (y-x)*s x = f y-f x ∧ Secants f s y xs

def Ordered : Int → List Int → Prop
  | _, [] => True
  | x, y::xs => x < y ∧ Ordered y xs

def paired (u v : Segment → Int) : List Segment → Int
  | [] => 0
  | e::es => e.width*u e*v e + paired u v es

def slopes (s : Int → Int) (e : Segment) := s e.left

/-- Discrete integration by parts, with an arbitrary left boundary term. -/
theorem parts (w f s : Int → Int) :
    ∀ (xs : List Int) (x c : Int), c = total w (x::xs) → Secants f s x xs →
    paired (slopes s) Segment.gamma (segments w c x xs) =
      observe w f (x::xs) - c*f x
  | [], x, c, hc, _ => by
    change c = w x + 0 at hc
    change 0 = w x*f x + 0 - c*f x
    rw [zadd_zero, hc, zadd_zero, zsub_self]
  | y::xs, x, c, hc, h => by
    have hc' : c-w x = total w (y::xs) := by
      change c = w x + total w (y::xs) at hc
      rw [hc, zadd_comm]
      exact zring_eq (env := values [total w (y::xs), w x]) (e₁ := A+B-B) (e₂ := A) rfl
    change (y-x)*s x*(c-w x) +
        paired (slopes s) Segment.gamma (segments w (c-w x) y xs) =
        w x*f x + observe w f (y::xs) - c*f x
    rw [h.1, parts w f s xs y _ hc' h.2]
    exact zring_eq (env := values [f y,f x,c,w x,observe w f (y::xs)])
      (e₁ := (A-B)*(C-D)+(E-(C-D)*A)) (e₂ := D*B+E-C*B) rfl

private theorem constantObserve (w : Int → Int) : ∀ xs : List Int,
    observe w (fun u => u↑ⁿ0) xs = total w xs
  | [] => rfl
  | x::xs => by
    change w x*1 + observe w (fun u => u↑ⁿ0) xs = w x + total w xs
    rw [zmul_one, constantObserve w xs]

/-- For at least two nodes the boundary term vanishes. -/
theorem onSecants {x y scale : Int} {xs : List Int} {w f s : Int → Int}
    (hs : scale ≠ 0) (hw : Weights (x::y::xs) w scale) (h : Secants f s x (y::xs)) :
    paired (slopes s) Segment.gamma (segments w 0 x (y::xs)) =
      observe w f (x::y::xs) := by
  have hz := annihilate hs hw (Nat.succ_pos xs.length)
  rw [constantObserve] at hz
  rw [parts w f s _ _ _ hz.symm h, zzero_mul, zsub_zero]

def Nonnegative : List Segment → Prop
  | [] => True
  | e::es => 0 ≤ e.width ∧ Nonnegative es

theorem orderedWidths (w : Int → Int) : ∀ (xs : List Int) (x c : Int),
    Ordered x xs → Nonnegative (segments w c x xs)
  | [], _, _, _ => True.intro
  | y::xs, _, _, h => ⟨zle_of_lt (zsub_pos_of_lt h.1), orderedWidths w xs y _ h.2⟩

theorem energyNonnegative (u : Segment → Int) :
    ∀ {es : List Segment}, Nonnegative es → 0 ≤ paired u u es
  | [], _ => zle_refl 0
  | e::es, h => by
    rw [paired, zmul_assoc]
    exact znonneg_add (znonneg_mul h.1 (zsq_nonneg _)) (energyNonnegative u h.2)

theorem projectionDenominator {x y scale : Int} {xs : List Int} {w : Int → Int}
    (hs : scale ≠ 0) (hw : Weights (x::y::xs) w scale) (h : Ordered x (y::xs)) :
    0 < paired Segment.gamma Segment.gamma (segments w 0 x (y::xs)) := by
  have hn : 0-w x ≠ 0 := by
    intro e
    have t := hw x (.head _)
    rw [← zeq_of_sub_eq_zero e, zzero_mul] at t
    exact hs t.symm
  rw [segments, paired, zmul_assoc]
  exact zpos_add_nonneg (zpos_mul (zsub_pos_of_lt h.1) (posSq hn))
    (energyNonnegative _ (orderedWidths w xs y _ h.2))

def lin (a b : Int) (u v : Segment → Int) (e : Segment) := a*u e - b*v e

theorem symmetry (u v : Segment → Int) :
    ∀ es : List Segment, paired u v es = paired v u es
  | [] => rfl
  | e::es => by
    rw [paired, paired, symmetry u v es, zmul_assoc, zmul_comm (u e), ← zmul_assoc]

theorem linearity (a b : Int) (u v w : Segment → Int) :
    ∀ es : List Segment,
    paired (lin a b u v) w es = a*paired u w es - b*paired v w es
  | [] => by rw [paired, paired, paired, zmul_zero, zmul_zero, zsub_self]
  | e::es => by
    rw [paired, paired, paired, linearity a b u v w es]
    exact zring_eq (env := values [a,b,e.width,u e,v e,w e,paired u w es,paired v w es])
      (e₁ := C*(A*D-B*E)*F+(A*G-B*H)) (e₂ := A*(C*D*F+G)-B*(C*E*F+H)) rfl

/-- Projection numerator. Its denominator is paired g g es. -/
def project (es : List Segment) (g u : Segment → Int) :=
  lin (paired g g es) (paired u g es) u g

theorem normalEquation (es : List Segment) (g u : Segment → Int) :
    paired (project es g u) g es = 0 := by
  unfold project
  rw [linearity, zmul_comm, zsub_self]

theorem projectedLoss (es : List Segment) (g u : Segment → Int) :
    let N := paired g g es
    let c := paired u g es
    let err := lin N 1 u (project es g u)
    paired err err es = c*c*N := by
  let rec aux (N c : Int) : ∀ es : List Segment,
      paired (lin N 1 u (lin N c u g)) (lin N 1 u (lin N c u g)) es =
        c*c*paired g g es
    | [] => (zmul_zero _).symm
    | e::es => by
      rw [paired, paired, aux N c es, zmul_add]
      apply congrArg (fun t => t + c*c*paired g g es)
      exact zring_eq (env := values [e.width,N,c,u e,g e])
        (e₁ := A*(B*D-1*(B*D-C*E))*(B*D-1*(B*D-C*E)))
        (e₂ := C*C*(A*E*E)) rfl
  exact aux _ _ es

/-- No divisibility or sign assumption is needed for this identity. -/
theorem pythagoras (es : List Segment) (g u : Segment → Int) :
    let N := paired g g es
    let c := paired u g es
    N*N*paired u u es = c*c*N + paired (project es g u) (project es g u) es := by
  have h := symmetry g (project es g u) es
  rw [normalEquation] at h
  dsimp only
  unfold project at *
  rw [linearity, h, zmul_zero, zsub_zero, symmetry u (lin _ _ _ _), linearity,
    symmetry g u]
  exact zring_eq (env := values [paired g g es,paired u u es,paired u g es])
    (e₁ := A*A*B) (e₂ := C*C*A + A*(A*B-C*C)) rfl

/-- Every admissible fit v/b has loss at least c²/N, after clearing
b² and the positive normal length N. The projector above attains this value. -/
theorem projectionBound {es : List Segment} (he : Nonnegative es)
    (g u v : Segment → Int) (b : Int) (hv : paired v g es = 0) :
    let N := paired g g es
    let c := paired u g es
    b*b*(c*c)*N ≤ N*N*paired (lin b 1 u v) (lin b 1 u v) es := by
  dsimp only
  have t := pythagoras es g (lin b 1 u v)
  dsimp only at t
  rw [linearity b 1 u v g, hv, zmul_zero, zsub_zero, zmul_swap_pair b] at t
  rw [t]
  have hn := zle_add_left (energyNonnegative (project es g (lin b 1 u v)) he)
    (b*b*(paired u g es*paired u g es)*paired g g es)
  rw [zadd_zero] at hn
  exact hn

end Projection

section Threshold

/-- Exact positive scaling is stronger than agreement of signs. -/
def PositiveScale (x y : Int) := ∃ k : Int, 0 < k ∧ x = k*y

theorem signs {x y : Int} (h : PositiveScale x y) :
    (0 < x ↔ 0 < y) ∧ (x = 0 ↔ y = 0) ∧ (x < 0 ↔ y < 0) := by
  obtain ⟨k,hk,e⟩ := h
  rw [e]
  refine ⟨⟨zpos_of_pos_mul_pos hk, zpos_mul hk⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro t
    exact zeq_of_pos_mul_eq hk (t.trans (zmul_zero k).symm)
  · intro t
    rw [t, zmul_zero]
  · intro t
    apply zlt_of_sub_pos
    apply zpos_of_pos_mul_pos hk
    rw [zmul_sub, zmul_zero]
    exact zsub_pos_of_lt t
  · intro t
    have a := zlt_mul_pos_left hk t
    rw [zmul_zero] at a
    exact a

theorem secantPositive {x m : Int} (hx : 0 < x) (hm : 0 < m) :
    ∀ d : Nat, 0 < dd (d+1) [x,m]
  | 0 => by
    have e : dd 1 [x,m] = 1 := leading [x,m]
    rw [e]
    exact zpos_of_nat_succ 0
  | d+1 => by
    change 0 < dd (d+1) [m] + x*dd (d+1) [x,m]
    rw [evalSingle]
    exact zpos_add_pos (powerPositive hm _) (zpos_mul hx (secantPositive hx hm d))

theorem powerSign {x m : Int} (hx : 0 < x) (hm : 0 < m) (d : Nat) :
    PositiveScale (x↑ⁿ(d+1)-m↑ⁿ(d+1)) (x-m) :=
  ⟨_, secantPositive hx hm d, (secant x m (d+1)).trans (zmul_comm _ _)⟩

theorem productPower (x y : Int) : ∀ d : Nat, (x*y)↑ⁿd = x↑ⁿd*y↑ⁿd
  | 0 => rfl
  | d+1 => by rw [powStep, productPower x y d, zmul_swap_pair]; rfl

theorem iteratePower (x : Int) (a : Nat) : ∀ b : Nat, (x↑ⁿa)↑ⁿb = x↑ⁿ(a*b)
  | 0 => rfl
  | b+1 => by rw [powStep, iteratePower x a b, nat_mul_succ, powSum]

def envelope (q d : Nat) (a b c x : Int) := a*x↑ⁿ(top q d) + c - b*x↑ⁿ(q+1)

def critical (q d : Nat) (a b x : Int) :=
  Int.ofNat (top q d)*a*x↑ⁿ(d+1) - Int.ofNat (q+1)*b

theorem envelopeGap {q d : Nat} {a b m : Int} (h : critical q d a b m = 0)
    (c x : Int) :
    Int.ofNat (q+1)*(envelope q d a b c x - envelope q d a b c m) =
    a*((x-m)*(x-m)*mixCoeff q d x m) := by
  have e := zeq_of_sub_eq_zero h
  rw [← mixedFactor]
  have step (Q u v w z : Int) :
      Q*((a*u+c-b*w)-(a*v+c-b*z)) = Q*a*(u-v)-Q*b*(w-z) :=
    zring_eq (env := values [Q,a,b,c,u,v,w,z])
      (e₁ := A*((B*E+D-C*G)-(B*F+D-C*H))) (e₂ := A*B*(E-F)-A*C*(G-H)) rfl
  unfold envelope mixed
  rw [step, ← e]
  exact zring_eq (env := values [Int.ofNat (q+1),a,Int.ofNat (top q d),
    m↑ⁿ(d+1),x↑ⁿ(top q d)-m↑ⁿ(top q d),x↑ⁿ(q+1)-m↑ⁿ(q+1)])
      (e₁ := A*B*E-C*B*D*F) (e₂ := B*(A*E-C*D*F)) rfl

theorem envelopeStrict {q d : Nat} {a b m x : Int} (h : critical q d a b m = 0)
    (ha : 0 < a) (hm : 0 < m) (hx : 0 < x) (he : x ≠ m) (c : Int) :
    envelope q d a b c m < envelope q d a b c x := by
  apply zlt_of_sub_pos
  apply zpos_of_pos_mul_pos (zpos_of_nat_succ q)
  rw [envelopeGap h, ← mixedFactor]
  exact zpos_mul ha (strictMinimum hx hm he q d)

def threshold (q d : Nat) (a b c : Int) :=
  (Int.ofNat (top q d)*c)↑ⁿ(d+1) * (Int.ofNat (top q d)*a)↑ⁿ(q+1) -
  (Int.ofNat (d+1)*b)↑ⁿ(d+1) * (Int.ofNat (q+1)*b)↑ⁿ(q+1)

theorem criticalValue {q d : Nat} {a b m : Int} (h : critical q d a b m = 0)
    (c : Int) :
    Int.ofNat (top q d)*envelope q d a b c m =
      Int.ofNat (top q d)*c - Int.ofNat (d+1)*b*m↑ⁿ(q+1) := by
  have e := zeq_of_sub_eq_zero h
  have t : Int.ofNat (top q d) = Int.ofNat (q+1) + Int.ofNat (d+1) := rfl
  have k (P x y : Int) : P*(a*(x*y)+c-b*x) = P*a*y*x+P*c-P*b*x :=
    zring_eq (env := values [P,a,b,c,x,y])
      (e₁ := A*(B*(E*F)+D-C*E)) (e₂ := A*B*F*E+A*D-A*C*E) rfl
  have p : m↑ⁿ(top q d) = m↑ⁿ(q+1)*m↑ⁿ(d+1) := powSum m _ _
  unfold envelope
  rw [p,k,e,t]
  exact zring_eq (env := values [Int.ofNat (q+1),Int.ofNat (d+1),b,c,m↑ⁿ(q+1)])
    (e₁ := A*C*E+(A+B)*D-(A+B)*C*E) (e₂ := (A+B)*D-B*C*E) rfl

/-- The threshold test uses coefficients only. Its sign is the sign
of the stationary value. No claim of rationality of roots is needed. -/
theorem thresholdSign {q d : Nat} {a b c m : Int} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hm : 0 < m) (h : critical q d a b m = 0) :
    PositiveScale (threshold q d a b c) (envelope q d a b c m) := by
  have hp : 0 < Int.ofNat (top q d) := zpos_of_nat_succ ((q+1)+d)
  have e := zeq_of_sub_eq_zero h
  have aux : (m↑ⁿ(d+1))↑ⁿ(q+1) = (m↑ⁿ(q+1))↑ⁿ(d+1) := by
    rw [iteratePower, iteratePower, nat_mul_comm]
  have t := powerSign (zpos_mul hp hc) (zpos_mul (zpos_mul (zpos_of_nat_succ d) hb)
    (powerPositive hm (q+1))) d
  obtain ⟨k,hk,et⟩ := t
  refine ⟨(Int.ofNat (top q d)*a)↑ⁿ(q+1) * (k*Int.ofNat (top q d)),
    zpos_mul (powerPositive (zpos_mul hp ha) _) (zpos_mul hk hp), ?_⟩
  unfold threshold
  rw [← e, productPower (Int.ofNat (top q d)*a), aux,
    zmul_assoc ((Int.ofNat (top q d)*a)↑ⁿ(q+1)), zmul_assoc k, criticalValue h, ← et,
    productPower (Int.ofNat (d+1)*b)]
  exact zring_eq (env := values [(Int.ofNat (top q d)*c)↑ⁿ(d+1),
    (Int.ofNat (top q d)*a)↑ⁿ(q+1),(Int.ofNat (d+1)*b)↑ⁿ(d+1),(m↑ⁿ(q+1))↑ⁿ(d+1)])
      (e₁ := A*B-C*(B*D)) (e₂ := B*(A-C*D)) rfl

end Threshold

/-- A measured triple and the pure power shell with the same radii
have opposite signs. The loss on the former is 5202/1729. -/
theorem shellWitness :
    contrast 7 19 16 25 64 = 102 ∧
    1729 * contrast 7 19 16 25 64 * contrast 7 19 16 25 64 = 5202*7*19*26 ∧
    shell 1 0 1 2 3 = -22 := by decide


section Interpolation

/-- Integer span of the monomials of degree strictly less than n. -/
inductive Polynomial (n : Nat) : (Int → Int) → Prop where
  | zero : Polynomial n (fun _ => 0)
  | monomial (i : Nat) (lt : i < n) : Polynomial n (fun x => x↑ⁿi)
  | linear {p q : Int → Int} (a b : Int) (hp : Polynomial n p) (hq : Polynomial n q) :
      Polynomial n (fun x => a*p x+b*q x)
  | equal {p q : Int → Int} (hp : Polynomial n p) (e : ∀ x, p x = q x) : Polynomial n q

/-- Rational fit after clearing one common denominator. -/
def Fits (xs : List Int) (f : Int → Int) (n : Nat) :=
  ∃ (d : Int) (p : Int → Int), d ≠ 0 ∧ Polynomial n p ∧
    ∀ x, x ∈ xs → p x = d*f x

private theorem raiseDegree {n : Nat} {p : Int → Int} (hp : Polynomial n p) :
    Polynomial (n+1) p ∧ Polynomial (n+1) (fun x => x*p x) := by
  induction hp with
  | zero => exact ⟨.zero, .equal .zero (fun x => (zmul_zero x).symm)⟩
  | monomial i lt =>
    exact ⟨.monomial i (Nat.lt_trans lt (Nat.lt_succ_self _)),
      .equal (.monomial (i+1) (Nat.succ_lt_succ lt)) (fun x => powHead x i)⟩
  | @linear p q a b _ _ ih jh =>
    refine ⟨.linear a b ih.1 jh.1, .equal (.linear a b ih.2 jh.2) ?_⟩
    intro x
    exact zring_eq (env := values [a,b,x,p x,q x])
      (e₁ := A*(C*D)+B*(C*E)) (e₂ := C*(A*D+B*E)) rfl
  | equal _ e ih =>
    exact ⟨.equal ih.1 e, .equal ih.2 (fun x => congrArg (fun u => x*u) (e x))⟩

private def nodal (xs : List Int) (x : Int) := product (fun y => x-y) xs

private theorem nodalDegree : ∀ xs : List Int, Polynomial (xs.length+1) (nodal xs)
  | [] => .monomial 0 (Nat.succ_pos _)
  | y::ys => by
    have h := raiseDegree (nodalDegree ys)
    refine .equal (.linear 1 (-y) h.2 h.1) ?_
    intro x
    exact zring_eq (env := values [x,y,nodal ys x])
      (e₁ := 1*(A*C)+(-B)*C) (e₂ := (A-B)*C) rfl

private theorem nodalRoot {xs : List Int} {x : Int} (h : x ∈ xs) : nodal xs x = 0 := by
  unfold nodal
  rw [splitProduct _ h,zsub_self,zzero_mul]

variable {w f g : Int → Int} {scale x : Int} {xs : List Int}

/-- Extend an interpolant on the tail by an explicit nodal product. -/
theorem interpolate (hs : scale ≠ 0) (f : Int → Int) :
    ∀ (xs : List Int) (w : Int → Int), Weights xs w scale → Fits xs f xs.length
  | [], _, _ => ⟨1,fun _ => 0,by decide,.zero,fun _ h => by cases h⟩
  | x::xs, w, hw => by
    obtain ⟨d,p,hd,hp,ht⟩ := interpolate hs f xs _ (dropFirst hs hw)
    have v : nodal xs x ≠ 0 := by
      intro he
      have t := hw x (.head _)
      unfold divisor at t
      unfold nodal at he
      rw [skipOne,ite_eq_left rfl,he,zmul_zero] at t
      exact hs t.symm
    refine ⟨nodal xs x*d, _, zmul_ne_zero v hd,
      .linear (nodal xs x) (d*f x-p x) (raiseDegree hp).1 (nodalDegree xs), ?_⟩
    intro y hy
    cases hy with
    | head _ =>
      exact zring_eq (env := values [nodal xs x,d,f x,p x])
        (e₁ := A*D+(B*C-D)*A) (e₂ := A*B*C) rfl
    | tail _ e =>
      rw [ht y e,nodalRoot e,zmul_zero,zadd_zero,zmul_assoc]

theorem observeLinear (w f g : Int → Int) (a b : Int) :
    ∀ xs : List Int, observe w (fun x => a*f x+b*g x) xs =
      a*observe w f xs+b*observe w g xs
  | [] => by change 0 = a*0+b*0; rw [zmul_zero,zmul_zero,zadd_zero]
  | x::xs => by
    change w x*(a*f x+b*g x) + observe w (fun t => a*f t+b*g t) xs =
      a*(w x*f x + observe w f xs) + b*(w x*g x + observe w g xs)
    rw [observeLinear w f g a b xs]
    exact zring_eq (env := values [w x,a,b,f x,g x,observe w f xs,observe w g xs])
      (e₁ := A*(B*D+C*E)+(B*F+C*G)) (e₂ := B*(A*D+F)+C*(A*E+G)) rfl

private theorem scaledObserve (w f g : Int → Int) (d : Int) :
    ∀ xs : List Int, (∀ u, u ∈ xs → f u = d*g u) → observe w f xs = d*observe w g xs
  | [], _ => (zmul_zero _).symm
  | x::xs, h => by
    change w x*f x + observe w f xs = d*(w x*g x + observe w g xs)
    rw [h x (.head _),scaledObserve w f g d xs (fun u hu => h u (.tail x hu)),
      zmul_add,← zmul_assoc, zmul_comm (w x) d, zmul_assoc]

theorem onPolynomial (hs : scale ≠ 0) (hw : Weights (x::xs) w scale)
    (hp : Polynomial xs.length f) : observe w f (x::xs) = 0 := by
  induction hp with
  | zero =>
    have h : ∀ ys : List Int, observe w (fun _ => 0) ys = 0 := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        change w y*0 + observe w (fun _ => 0) ys = 0
        rw [zmul_zero,ih,zadd_zero]
    exact h _
  | monomial i hi => exact annihilate hs hw hi
  | linear _ _ _ _ ih jh =>
    rw [observeLinear, ih, jh, zmul_zero, zmul_zero, zadd_zero]
  | @equal p q _ e ih =>
    have v := scaledObserve w p q 1 (x::xs)
      (fun u _ => (e u).trans (zone_mul _).symm)
    rw [zone_mul] at v
    exact v.symm.trans ih

/-- On k distinct nodes, precisely the observations of polynomials of
degree at most k−2 annihilate the top divided difference. -/
theorem polynomialKernel (hs : scale ≠ 0) (hw : Weights (x::xs) w scale)
    (f : Int → Int) : observe w f (x::xs) = 0 ↔ Fits (x::xs) f xs.length := by
  constructor
  · intro hz
    obtain ⟨d,p,hd,hp,ht⟩ := interpolate hs f xs _ (dropFirst hs hw)
    refine ⟨d,p,hd,hp,?_⟩
    intro u hu
    cases hu with
    | tail _ h => exact ht _ h
    | head _ =>
      have v : w x ≠ 0 := by
        intro he
        have h := hw x (.head _)
        rw [he,zzero_mul] at h
        exact hs h.symm
      have ep := onPolynomial hs hw hp
      change w x*p x + observe w p xs = 0 at ep
      change w x*f x + observe w f xs = 0 at hz
      rw [scaledObserve w p f d xs ht] at ep
      have eh := congrArg (fun t => d*t) hz
      rw [zmul_add,zmul_zero, ← zmul_assoc, zmul_comm d (w x), zmul_assoc] at eh
      exact zcancel v (zadd_right_cancel (ep.trans eh.symm))
  · rintro ⟨d,p,hd,hp,ht⟩
    exact zcancel hd (((scaledObserve w p f d (x::xs) ht).symm.trans
      (onPolynomial hs hw hp)).trans (zmul_zero _).symm)

/-- In the weighted secant coordinates, the zero-contrast hyperplane
is exactly the polynomial-fit condition on the ordinates. -/
theorem secantKernel {y : Int} {s : Int → Int} (hs : scale ≠ 0)
    (hw : Weights (x::y::xs) w scale) (h : Secants f s x (y::xs)) :
    paired (slopes s) Segment.gamma (segments w 0 x (y::xs)) = 0 ↔
      Fits (x::y::xs) f (y::xs).length := by
  rw [onSecants hs hw h]
  exact polynomialKernel hs hw f

end Interpolation

section RationalEnvelopes

/-- Numerator of the envelope at x/y with the common denominator y^P. -/
def cleared (q d : Nat) (a b c x y : Int) :=
  envelope q d a (b*y↑ⁿ(d+1)) (c*y↑ⁿ(top q d)) x

theorem homogeneous (q d : Nat) (a b c x y k : Int) :
    cleared q d a b c (x*k) (y*k) = k↑ⁿ(top q d)*cleared q d a b c x y := by
  unfold cleared envelope
  rw [productPower x k,productPower y k,productPower y k,productPower x k]
  have h : k↑ⁿ(top q d) = k↑ⁿ(q+1)*k↑ⁿ(d+1) := powSum k _ _
  rw [h]
  exact zring_eq
    (env := values [a,b,c,x↑ⁿ(top q d),y↑ⁿ(top q d),k↑ⁿ(q+1),k↑ⁿ(d+1),y↑ⁿ(d+1),x↑ⁿ(q+1)])
    (e₁ := A*(D*(F*G))+C*(E*(F*G)) - B*(H*G)*(PExpr.var 8*F))
    (e₂ := (F*G)*(A*D+C*E-B*H*PExpr.var 8)) rfl

/-- Sign tests are independent of the chosen positive denominator. -/
theorem rationalSign (q d : Nat) (a b c : Int) {x y u v : Int}
    (hy : 0 < y) (hv : 0 < v) (same : x*v = u*y) :
    let f := cleared q d a b c
    (0 < f x y ↔ 0 < f u v) ∧ (f x y = 0 ↔ f u v = 0) ∧ (f x y < 0 ↔ f u v < 0) := by
  let f := cleared q d a b c
  have h : PositiveScale (f (x*v) (y*v)) (f x y) :=
    ⟨_,powerPositive hv _,homogeneous ..⟩
  have g : PositiveScale (f (u*y) (v*y)) (f u v) :=
    ⟨_,powerPositive hy _,homogeneous ..⟩
  rw [same,zmul_comm y v] at h
  obtain ⟨i,j,k⟩ := signs h
  obtain ⟨l,m,n⟩ := signs g
  exact ⟨i.symm.trans l,j.symm.trans m,k.symm.trans n⟩

/-- At positive inputs on a common grid, a stationary point at m/y
separates the values by at least a(x-m)^2 / (Q y^P). -/
theorem gridSeparation {q d : Nat} {a b x m : Int} (c y : Int)
    (ha : 0 < a) (hx : 0 < x) (hm : 0 < m) (h : critical q d a (b*y↑ⁿ(d+1)) m = 0) :
    a*((x-m)*(x-m)) ≤
      Int.ofNat (q+1)*(cleared q d a b c x y - cleared q d a b c m y) := by
  unfold cleared
  rw [envelopeGap h]
  have lo : 1 ≤ mixCoeff q d x m := mixCoeffPositive hx hm q d
  have le := zle_mul_nonneg_left (zsq_nonneg (x-m)) lo
  rw [zmul_one] at le
  exact zle_mul_nonneg_left (zle_of_lt ha) le

/-- Energy separation on a three-node grid, with the sign retained. -/
theorem shellSeparation {r m s : Int} (hr : 0 < r) (hl : r < m) (hu : m < s) (q d : Nat) :
    (s↑ⁿ(top q d)-m↑ⁿ(top q d))*((r-m)*(r-m)) +
    (m↑ⁿ(top q d)-r↑ⁿ(top q d))*((s-m)*(s-m)) ≤
    (Int.ofNat (top q d)*m↑ⁿ(d+1))*(-shell q d r m s) := by
  rw [shellMargin, mixedFactor,mixedFactor]
  have hm := zlt_trans hr hl
  have hs := zlt_trans hm hu
  have aux (x : Int) (h : 0 < x) :
      (x-m)*(x-m) ≤ (x-m)*(x-m)*mixCoeff q d x m := by
    have lo : 1 ≤ mixCoeff q d x m := mixCoeffPositive h hm q d
    have e := zle_mul_nonneg_left (zsq_nonneg (x-m)) lo
    rw [zmul_one] at e
    exact e
  exact zle_add_both
    (zle_mul_nonneg_left (zle_of_lt (zsub_pos_of_lt (powerIncreasing hm hu ((q+1)+d)))) (aux r hr))
    (zle_mul_nonneg_left (zle_of_lt (zsub_pos_of_lt (powerIncreasing hr hl ((q+1)+d)))) (aux s hs))

end RationalEnvelopes
end Bedrock.Differences
