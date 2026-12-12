import Arithmetic

/-! Root classification without extracting a square root or using a real-number
    library. The heights are witnesses. The domain formulation also rules out
    additional roots in a larger field such as the reals. -/
namespace Simplex
open CoreInit
set_option genInjectivity false
set_option genSizeOf false

/-- The fragment of commutative domain arithmetic used below. -/
class Scalars (K : Type) [OfNat K 2] [OfNat K 4] extends Zero K, Add K, Mul K, Sub K, Neg K where
  addA (a b c : K) : a+b+c = a+(b+c)
  addC (a b : K) : a+b = b+a
  addZ (a : K) : a+0 = a
  opposite (a : K) : a + -a = 0
  minus (a b : K) : a-b = a + -b
  mulA (a b c : K) : a*b*c = a*(b*c)
  mulC (a b : K) : a*b = b*a
  mulZ (a : K) : a*0 = 0
  mulAdd (a b c : K) : a*(b+c) = a*b+a*c
  mulNeg (a b : K) : a*(-b) = -(a*b)
  domain {a b : K} : a*b = 0 ↔ a = 0 ∨ b = 0
  twice (a : K) : 2*a = a+a
  four : (2:K)*2 = 4
  char : (4:K) ≠ 0

instance : Scalars Int where
  addA := zadd_assoc
  addC := zadd_comm
  addZ := zadd_zero
  opposite := zadd_neg_self
  minus := zsub_eq_add_neg
  mulA := zmul_assoc
  mulC := zmul_comm
  mulZ := zmul_zero
  mulAdd := zmul_add
  mulNeg := zmul_neg
  domain := zmul_eq_zero
  twice := ztwo_mul
  four := rfl
  char := fun e => zne_of_lt (zpos_of_nat_succ 3) e.symm

namespace Roots
open Scalars
variable {K : Type} [OfNat K 2] [OfNat K 4] [Scalars K]

private theorem swap (a b c : K) : a + (b+c) = b + (a+c) := by
  rw [← addA, addC a b, addA]

private theorem undo (x y : K) : x-y+y = x := by
  rw [minus,addA,addC (-y),opposite,addZ]

private theorem diffZero (x y : K) : x-y = 0 ↔ x = y := by
  constructor
  · intro e
    rw [← undo x y,e,addC,addZ]
  · intro e
    rw [e,minus,opposite]

private theorem transpose (x m t : K) : x-m = t ↔ x = m+t := by
  constructor
  · intro h
    rw [← undo x m, h,addC]
  · intro h
    rw [h,minus,addA,addC t,← addA,opposite,addC,addZ]

private theorem negNeg (a : K) : - -a = a := by
  rw [← undo (- -a) a, minus, addC (- -a), opposite, addC, addZ]

private theorem sqGap (a b : K) : (a-b)*(a+b) = a*a-b*b := by
  rw [mulAdd, mulC (a-b) a, mulC (a-b) b, minus, mulAdd, mulAdd,
      mulNeg,mulNeg,mulC b a,addA,← addA (-(a*b)),addC (-(a*b)),
      opposite,addC 0,addZ,minus]

theorem squareRoots (a b : K) : a*a = b*b ↔ a = b ∨ a = -b := by
  have e : a+b = 0 ↔ a = -b := by
    have h := diffZero a (-b)
    rw [minus,negNeg] at h
    exact h
  refine (diffZero (a*a) (b*b)).symm.trans ?_
  rw [← sqGap]
  refine domain.trans ?_
  exact ⟨fun h => h.imp (diffZero ..).mp e.mp, fun h => h.imp (diffZero ..).mpr e.mpr⟩

theorem shifted (m t D : K) :
    (D-m)*(D-m) = t*t ↔ D = m+t ∨ D = m-t := by
  refine (squareRoots ..).trans ?_
  rw [minus m t]
  exact ⟨fun h => h.imp (transpose ..).mp (transpose ..).mp,
    fun h => h.imp (transpose ..).mpr (transpose ..).mpr⟩

private theorem mulPairs (a b c d : K) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [mulA, ← mulA b, mulC b c,mulA c, mulA]

theorem doubleSquare (h k : K) :
    2*(h*k)*(2*(h*k)) = 4*(h*h)*(k*k) := by
  rw [mulPairs 2, four, mulPairs h, ← mulA (4:K) (h*h) (k*k)]

def quadratic (m h k D : K) := (D-m)*(D-m) = 4*(h*h)*(k*k)

theorem classify (m h k D : K) :
    quadratic m h k D ↔ D = m+2*(h*k) ∨ D = m-2*(h*k) := by
  unfold quadratic
  rw [← doubleSquare]
  exact shifted ..

/-- In orthogonal coordinates the two signed normal coordinates may vary
    independently, while the two squared radii and tangential parts are fixed. -/
def realizable (m h k D : K) :=
  ∃ x y : K, x*x = h*h ∧ y*y = k*k ∧ D = m-2*(x*y)

theorem exactRealizations (m h k D : K) :
    realizable m h k D ↔ quadratic m h k D := by
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    have t := (classify m x y D).mpr (.inr e)
    unfold quadratic at t
    rw [hx,hy] at t
    exact t
  · intro e
    rcases (classify m h k D).mp e with left | right
    · refine ⟨h,-k,rfl,(squareRoots _ _).mpr (.inr rfl),?_⟩
      rw [mulNeg,mulNeg,minus,negNeg,left]
    · exact ⟨h,k,rfl,rfl,right⟩

theorem midpoint (m h k : K) : (m+2*(h*k))+(m-2*(h*k)) = 2*m := by
  rw [minus,addA,swap (2*(h*k)),opposite,addZ,twice]

theorem separation (m h k : K) : (m+2*(h*k))-(m-2*(h*k)) = 4*(h*k) := by
  have e (t : K) : (m+t)-(m-t) = t+t := by
    apply (transpose ..).mpr
    rw [← addA (m-t),undo]
  rw [e,← twice,← mulA, four]

theorem distinct_iff (m h k : K) :
    m+2*(h*k) ≠ m-2*(h*k) ↔ h*k ≠ 0 := by
  constructor
  · intro ne e
    exact ne ((diffZero ..).mp (by rw [separation,e,mulZ]))
  · intro nz e
    have z := (diffZero ..).mpr e
    rw [separation] at z
    exact nz ((domain.mp z).resolve_left char)

/-- Exactly two distances, with witnesses for both branches. -/
theorem two {h k : K} (nz : h*k ≠ 0) (m : K) :
    m+2*(h*k) ≠ m-2*(h*k) ∧
    ∀ D, realizable m h k D ↔ D = m+2*(h*k) ∨ D = m-2*(h*k) :=
  ⟨(distinct_iff ..).mpr nz, fun D => (exactRealizations ..).trans (classify m h k D)⟩

theorem collapse {h k : K} (z : h*k = 0) (m D : K) :
    realizable m h k D ↔ D = m := by
  refine (exactRealizations ..).trans ((classify ..).trans ?_)
  rw [z, mulZ,addZ]
  have e : m-0 = m := (addZ (m-0)).symm.trans (undo m 0)
  rw [e]
  exact ⟨fun p => p.elim id id, Or.inl⟩

end Roots
end Simplex
