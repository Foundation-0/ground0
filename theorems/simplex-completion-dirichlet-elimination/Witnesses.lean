import Gram
import Branches

namespace Simplex
open CoreInit

/-! A numerator/denominator presentation of the roots works even when the
individual heights are irrational. The oriented volumes are signed. -/
def offset (s : Int) (b c u v : Point) := 2*(s*vol b c u*vol b c v)

def rationalEquation (d m H K p q : Int) : Prop :=
  (d*p-m*q)*(d*p-m*q) = 4*H*K*(q*q)

theorem offset_sq (s : Int) (b c u v : Point) :
    offset s b c u v * offset s b c u v = 4 * height s b c u * height s b c v := by
  have h := missing_edge s b c u v
  unfold equation at h
  rw [oriented,zneg_mul_neg] at h
  exact h

/-- For D=p/q and d≠0 the two candidate fractions are (m±t)/d.
The cross-multiplied equivalence itself requires no division. -/
theorem rational_roots {t H K : Int} (ht : t*t = 4*H*K) (d m p q : Int) :
    rationalEquation d m H K p q ↔ d*p = (m+t)*q ∨ d*p = (m-t)*q := by
  unfold rationalEquation
  rw [← ht, zmul_swap_pair t t q q, zadd_mul, zsub_mul m t q]
  exact Roots.shifted (m*q) (t*q) (d*p)

theorem signed_roots (s : Int) (b c u v : Point) (D : Int) :
    equation (gram s b c) (center s b c u v) (height s b c u) (height s b c v) D ↔
      gram s b c * D = center s b c u v + offset s b c u v ∨
      gram s b c * D = center s b c u v - offset s b c u v := by
  unfold equation
  rw [← offset_sq]
  exact Roots.shifted ..

/-- The signed input d may be negative. The gap here is scaled by d. -/
theorem jacobian_gap {s : Int} (sg : s*s = 1) (b c u v : Point) :
    let m := center s b c u v
    let t := offset s b c u v
    let gap := (m+t)-(m-t)
    jac s b c u v * jac s b c u v = 256 * (gap * gap) := by
  have gap (m t : Int) : (m+t)-(m-t) = 2*t :=
    zring_eq (env := values [m,t])
      (e₁ := (PExpr.var 0 + PExpr.var 1) - (PExpr.var 0 - PExpr.var 1))
      (e₂ := 2*PExpr.var 1) rfl
  dsimp only
  rw [gap, zmul_swap_pair 2,offset_sq,jacobian_sq sg,← zmul_assoc 256,
    ← zmul_assoc (256*(2*2)),← zmul_assoc (256*(2*2))]
  rfl

theorem singular_collision {s : Int} (sg : s*s = 1) (b c u v : Point) :
    jac s b c u v = 0 ↔
      center s b c u v + offset s b c u v = center s b c u v - offset s b c u v := by
  refine (zsq_eq_zero_iff _).symm.trans ?_
  have h := jacobian_gap sg b c u v
  dsimp only at h
  rw [h]
  constructor
  · intro e
    exact zeq_of_sub_eq_zero ((zsq_eq_zero_iff _).mp
      (zeq_of_pos_mul_eq (zpos_of_nat_succ 255) (e.trans (zmul_zero _).symm)))
  · intro e
    rw [e,zsub_self,zmul_zero,zmul_zero]

/-- Cleared Euclidean height witnesses Hᵢ = det(G)·hᵢ².
Use a common coordinate scale for rational heights. -/
theorem regularity {b c u v : Point} {h k : Int} (dg : 0 < gram 1 b c)
    (hu : height 1 b c u = gram 1 b c * (h*h))
    (hv : height 1 b c v = gram 1 b c * (k*k)) :
    jac 1 b c u v * jac 1 b c u v =
      4096*(gram 1 b c*gram 1 b c)*((h*k)*(h*k)) ∧
    (jac 1 b c u v ≠ 0 ↔ h*k ≠ 0) := by
  have eq := jacobian_sq (s := 1) rfl b c u v
  rw [hu,hv,zmul_assoc 4096,zmul_swap_pair (gram 1 b c),zmul_swap_pair h h,
    ← zmul_assoc 4096] at eq
  refine ⟨eq, ?_⟩
  constructor
  · intro nz he
    rw [he,zmul_zero,zmul_zero] at eq
    exact nz ((zsq_eq_zero_iff _).mp eq)
  · intro nz he
    rw [he,zmul_zero] at eq
    exact zne_of_lt (zpos_mul (zpos_mul (zpos_of_nat_succ 4095) (zpos_mul dg dg)) (posSq nz)) eq

/-- Readings are in a fixed pinned chart. L is the squared coordinate scale. -/
def fits (s : Int) (b c u v : Point) (L D : Int) :=
  ∃ x y : Point, bars s b c u v = bars s b c x y ∧ dist s x y = L*D

private theorem pair_only {s : Int} {b c u v : Point} {L D t low high : Int}
    (nz : gram s b c * L ≠ 0) (sq : t*t = 4*height s b c u*height s b c v)
    (a : center s b c u v + t = gram s b c * L * high)
    (z : center s b c u v - t = gram s b c * L * low)
    (h : fits s b c u v L D) : D = low ∨ D = high := by
  obtain ⟨x,y,e,f⟩ := h
  have q : equation (gram s b c) (center s b c u v)
    (height s b c u) (height s b c v) (dist s x y) := completion e
  unfold equation at q
  rw [f,← sq,← zmul_assoc (gram s b c)] at q
  have r := (Roots.shifted ..).mp q
  rw [a,z] at r
  exact r.elim (fun k => .inr (zcancel nz k)) (fun k => .inl (zcancel nz k))

namespace FCC
/-- Coordinates multiplied by six. Squared distances are in units of 1/36. -/
def b : Point := (0,6,6)
def c : Point := (4,3,3)
def u : Point := (6,0,6)
def v : Point := (6,6,0)

theorem invariants :
    9*gram 1 b c = 8*36*36 ∧
    2*height 1 b c u = 36*gram 1 b c ∧ 2*height 1 b c v = 36*gram 1 b c ∧
    center 1 b c u v = 36*gram 1 b c ∧
    9*jac 1 b c u v * (9*jac 1 b c u v) = (256*36*36*36)*(256*36*36*36) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The zero completion coalesces the terminals. The lattice chooses the other one. -/
theorem distances (D : Int) : fits 1 b c u v 36 D ↔ D = 0 ∨ D = 2 := by
  constructor
  · exact pair_only (t := 36 * gram 1 b c) (by decide) rfl rfl rfl
  · rintro (rfl|rfl)
    · exact ⟨u,u,rfl,rfl⟩
    · exact ⟨u,v,rfl,rfl⟩

theorem regular : jac 1 b c u u ≠ 0 ∧ jac 1 b c u v ≠ 0 := by decide
end FCC

namespace Support
def b : Point := (0,200,0)
def c : Point := (-63,100,84)
def u : Point := (0,0,2)
def v : Point := (4,0,3)
def reflected : Point := (-4,0,-3)

theorem invariants :
    gram 1 b c = 441000000 ∧
    25*height 1 b c u = 36*gram 1 b c ∧ height 1 b c v = 25*gram 1 b c ∧
    center 1 b c u v = 29*gram 1 b c ∧
    jac 1 b c u v * jac 1 b c u v = 169344000000*169344000000 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem distances (D : Int) : fits 1 b c u v 1 D ↔ D = 17 ∨ D = 41 := by
  constructor
  · exact pair_only (t := 12 * gram 1 b c) (by decide) rfl rfl rfl
  · rintro (rfl|rfl)
    · exact ⟨u,v,rfl,rfl⟩
    · exact ⟨u,reflected,rfl,rfl⟩

theorem regular : jac 1 b c u v ≠ 0 ∧ jac 1 b c u reflected ≠ 0 := by decide
end Support

namespace Lorentz
def light : Point := (1,1,0)
def space : Point := (0,0,1)
def time : Point := (3,0,0)
def slide (i : Int) : Point := (i,i,2)

/-- The radical direction is light. Keeping the same nine readings
does not even bound the number of missing intervals by two. -/
theorem null_plane :
    gram (-1) light space = 0 ∧
    fits (-1) light space (slide 1) time 1 1 ∧
    fits (-1) light space (slide 1) time 1 7 ∧
    fits (-1) light space (slide 1) time 1 13 :=
  ⟨rfl,⟨slide 1,time,rfl,rfl⟩,⟨slide 2,time,rfl,rfl⟩,⟨slide 3,time,rfl,rfl⟩⟩

theorem nonnull_examples :
    gram (-1) (0,1,0) space = 1 ∧ gram (-1) (1,0,0) space = -1 := ⟨rfl,rfl⟩
end Lorentz

/-- In the Euclidean chart a vanishing regularity determinant is exactly
coplanarity of at least one of the two tetrahedra. -/
theorem coplanar_iff (b c u v : Point) :
    jac 1 b c u v = 0 ↔ vol b c u = 0 ∨ vol b c v = 0 := by
  refine (singular_iff (s := 1) rfl b c u v).trans ?_
  unfold height
  rw [schur,schur,zone_mul,zone_mul]
  exact ⟨fun e => e.imp (zsq_eq_zero_iff _).mp (zsq_eq_zero_iff _).mp,
         fun e => e.imp (zsq_eq_zero_iff _).mpr (zsq_eq_zero_iff _).mpr⟩

namespace Lorentz
/-- A spacelike face with timelike normal. Reflection changes the time coordinate. -/
theorem spacelike (D : Int) :
    fits (-1) (0,1,0) space (1,0,0) (2,1,1) 1 D ↔ D = -7 ∨ D = 1 := by
  constructor
  · exact pair_only (t := 4) (by decide) rfl rfl rfl
  · rintro (rfl|rfl)
    · exact ⟨(1,0,0),(-2,1,1),rfl,rfl⟩
    · exact ⟨(1,0,0),(2,1,1),rfl,rfl⟩

/-- A timelike face with spacelike normal. Its Gram determinant is negative. -/
theorem timelike (D : Int) :
    fits (-1) (1,0,0) space (0,1,0) (1,2,1) 1 D ↔ D = 1 ∨ D = 9 := by
  constructor
  · exact pair_only (t := -4) (by decide) rfl rfl rfl
  · rintro (rfl|rfl)
    · exact ⟨(0,1,0),(1,2,1),rfl,rfl⟩
    · exact ⟨(0,1,0),(1,-2,1),rfl,rfl⟩

theorem null_family (i : Int) :
    fits (-1) light space (slide 1) time 1 (6*i - 5) := by
  refine ⟨slide i,time,?_,?_⟩
  · have r : dot (-1) (slide i) (slide i) = 4 :=
      zring_eq (env := values [i])
        (e₁ := -1*PExpr.var 0*PExpr.var 0 + PExpr.var 0*PExpr.var 0 + 2*2) (e₂ := 4) rfl
    have a : dist (-1) light (slide i) = 4 :=
      zring_eq (env := values [i])
        (e₁ := -1*(1-PExpr.var 0)*(1-PExpr.var 0) + (1-PExpr.var 0)*(1-PExpr.var 0)
          + (0-2)*(0-2)) (e₂ := 4) rfl
    have b : dist (-1) space (slide i) = 1 :=
      zring_eq (env := values [i])
        (e₁ := -1*(0-PExpr.var 0)*(0-PExpr.var 0) + (0-PExpr.var 0)*(0-PExpr.var 0)
          + (1-2)*(1-2)) (e₂ := 1) rfl
    unfold bars
    rw [r,a,b]
    rfl
  · exact zring_eq (env := values [i])
      (e₁ := -1*(PExpr.var 0-3)*(PExpr.var 0-3) + (PExpr.var 0-0)*(PExpr.var 0-0)
        + (2-0)*(2-0)) (e₂ := 1*(6*PExpr.var 0-5)) rfl
end Lorentz
end Simplex
