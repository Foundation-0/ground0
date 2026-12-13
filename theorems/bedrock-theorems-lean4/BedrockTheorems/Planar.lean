import BedrockTheorems.CayleyMergeLaw

/-!
# Rational planar rotations

At parameter x/y, the Cayley matrix is N/D. All identities below are
integral, with one denominator per occurrence of the rotation.
-/

namespace BedrockTheorems.Merge.Planar
open CoreInit Examples Transpose Algebra

def scalar (z : Int) : Mat₂ := ⟨z,0,0,z⟩
def plus (x y : Int) : Mat₂ := ⟨y,x,-x,y⟩
def minus (x y : Int) : Mat₂ := ⟨y,-x,x,y⟩
def D (x y : Int) := y*y+x*x
def N (x y : Int) := minus x y * minus x y

theorem positive (x y : Int) (hy : 0 < y) : 0 < D x y :=
  zpos_add_nonneg (zpos_mul hy hy) (zsq_nonneg _)

theorem central (z : Int) : Central (scalar z) := by
  intro w
  change Block.times ⟨z,0,0,z⟩ w = Block.times w ⟨z,0,0,z⟩
  unfold Block.times
  rw [zzero_mul, zzero_mul, zzero_mul, zzero_mul, zmul_zero, zmul_zero, zmul_zero, zmul_zero,
      zadd_zero, zadd_zero, zzero_add, zzero_add, zadd_zero, zzero_add, zadd_zero, zzero_add,
      zmul_comm z w.a, zmul_comm z w.b, zmul_comm z w.c, zmul_comm z w.d]

theorem param (x y : Int) : plus x y = scalar y + scalar x * skew ∧
    minus x y = scalar y + -(scalar x * skew) := by
  have h : scalar x * skew = Block.mk 0 x (-x) 0 := by
    change Block.mk (x*0+0*(-1)) (x*1+0*0) (0*0+x*(-1)) (0*1+x*0) = _
    rw [zmul_zero x, zmul_one x, zmul_neg x 1, zmul_one x, zzero_mul 0, zadd_zero x, zzero_add (-x)]
    rfl
  rw [h]
  change plus x y = Block.mk (y+0) (0+x) (0+ -x) (y+0) ∧
    minus x y = Block.mk (y + -0) (0+ -x) (0+ - -x) (y + -0)
  rw [zneg_zero, zneg_neg, zadd_zero, zzero_add, zzero_add]
  exact ⟨rfl,rfl⟩

theorem inversePair (x y : Int) :
    plus x y * minus x y = scalar (D x y) ∧ minus x y * plus x y = scalar (D x y) := by
  change Block.times (plus x y) (minus x y) = _ ∧ Block.times (minus x y) (plus x y) = _
  unfold plus minus Block.times
  rw [zneg_mul_neg, zmul_neg, zneg_mul, zmul_comm x y, zneg_add_self,
      zadd_neg_self, zadd_comm (x*x)]
  exact ⟨rfl,rfl⟩

theorem numerator (x y : Int) :
    N x y = Block.mk (y*y-x*x) (-(2*(x*y))) (2*(x*y)) (y*y-x*x) := by
  change Block.times (minus x y) (minus x y) = _
  unfold minus Block.times
  rw [zneg_mul, zmul_neg, zneg_mul, zmul_neg, zmul_comm y x, ztwo_mul,
      zneg_add, zadd_comm (-(x*x))]
  rfl

theorem equation (x y : Int) : N x y * plus x y = scalar (D x y) * minus x y := by
  unfold N
  rw [mulA, (inversePair x y).2, central]

private theorem doubled (a b : Mat₂) (z : Int) (h : a*b = scalar z) :
    a*a*(b*b) = scalar (z*z) := by
  rw [mulA, ← mulA a b, h, ← mulA, ← central z, mulA, h]
  change Block.mk (z*z+0*0) (z*0+0*z) (0*z+z*0) (0*0+z*z) = _
  rw [zzero_mul z, zmul_zero z, zzero_mul 0, zadd_zero, zzero_add (z*z)]
  rfl

theorem orthogonal (x y : Int) : tr (N x y) * N x y = scalar (D x y * D x y) ∧
    N x y * tr (N x y) = scalar (D x y * D x y) := by
  unfold N
  rw [prodTr, show tr (minus x y) = plus x y from rfl]
  exact ⟨doubled _ _ _ (inversePair x y).1, doubled _ _ _ (inversePair x y).2⟩

theorem transport (x y : Int) (u v : Mat₂) :
    (u*tr (N x y))*(N x y*v) = scalar (D x y * D x y) * (u*v) := by
  rw [mulA, ← mulA (tr _), (orthogonal x y).1, ← mulA, ← central, mulA]

theorem gramLaw (x y : Int) (w : Mat₂) :
    gram (N x y*w) = scalar (D x y * D x y) * gram w := by
  unfold gram
  rw [prodTr, transport]

theorem vectorNorm (x y a b : Int) :
    let u := (N x y).a*a + (N x y).b*b
    let v := (N x y).c*a + (N x y).d*b
    u*u + v*v = D x y * D x y * (a*a + b*b) := by
  have h := congrArg Block.a (gramLaw x y ⟨a,0,b,0⟩)
  exact h.trans ((congrArg (fun w => D x y * D x y * (a*a+b*b)+w)
    (zzero_mul (0*a+0*b))).trans (zadd_zero _))

end BedrockTheorems.Merge.Planar
