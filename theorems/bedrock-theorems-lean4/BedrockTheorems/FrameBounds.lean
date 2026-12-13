import BedrockTheorems.FrameAlgebra
import BedrockTheorems.Overlap

/-! The strict switching estimate and the final quadratic-form test. -/
namespace Bedrock.Frame
open CoreInit

theorem cancel4 {a b : Int} (h : 4*a ≤ 4*b) : a ≤ b := by
  have t := znonneg_diff_of_le h
  rw [← zmul_sub] at t
  exact zle_of_nonneg_diff (znonneg_of_pos_mul_nonneg (by decide : (0 : Int) < 4) t)

theorem numericBounds {T S r n : Int} (lo : 1 ≤ r*r) (t : 4*T ≤ S)
    (s : S ≤ 8*n+4-4*r*r) (ts : 0 ≤ T) :
    T ≤ 2*n ∧ S ≤ 8*n ∧ r*r ≤ 2*n+1 ∧ T ≤ 2*n+1-r*r := by
  have small : 8*n+4-4*r*r ≤ 8*n := by
    have h := zle_add_left (zneg_le_neg (zle_mul_nonneg_left (by decide : (0 : Int) ≤ 4) lo)) (8*n+4)
    rw [← zmul_assoc,zmul_one,zadd_assoc _ _ (-4),zadd_neg_self,zadd_zero] at h
    exact h
  have su := zle_trans s small
  have tt := zle_trans t su
  rw [show (8 : Int) = 4*2 from rfl,zmul_assoc] at tt
  have u := zle_trans t s
  have eq : 8*n+4-4*r*r = 4*(2*n+1-r*r) := by
    rw [zmul_sub,zmul_add,zmul_one,← zmul_assoc,← zmul_assoc]
    rfl
  rw [eq] at u
  exact ⟨cancel4 tt,su,zle_of_nonneg_diff (zle_trans ts (cancel4 u)),cancel4 u⟩

theorem diagonalPin {p n r : Int} (hp : UnitSign p)
    (bound : (n+1)*2-2*p*r ≤ 2*n+1-r*r) : r = p := by
  have id : ((n+1)*2-2*p*r) - (2*n+1-r*r) =
      (r-p)*(r-p) + (1-p*p) := by
    let a := PExpr.var 0
    let b := PExpr.var 1
    let c := PExpr.var 2
    exact zring_eq (env := values [n,p,r])
      (e₁ := ((a+1)*2-2*b*c) - (2*a+1-c*c)) (e₂ := (c-b)*(c-b) + (1-b*b)) rfl
  rw [signSq hp,zsub_self,zadd_zero] at id
  have e := znonneg_diff_of_le bound
  rw [← zneg_sub,id] at e
  have u := zneg_le_neg e
  rw [zneg_neg,zneg_zero] at u
  exact zeq_of_sub_eq_zero ((zsq_eq_zero_iff _).mp (zle_antisymm u (zsq_nonneg _)))

theorem strictWall {n T S : Int} (large : 4 < n) (ht : T ≤ 2*n)
    (hp : 0 ≤ T) (hs : S ≤ 8*n) : T*T+2*S < 4*(n*(2*n)) := by
  have h := zle_trans (zle_mul_nonneg_left hp ht) (zle_mul_nonneg_right (zle_trans hp ht) ht)
  have above := zle_add_both h (zle_mul_nonneg_left (by decide : (0 : Int) ≤ 2) hs)
  apply zlt_of_le_of_lt above
  apply zlt_of_sub_pos
  have id : 4*(n*(2*n))-(2*n*(2*n)+2*(8*n)) = 4*n*(n-4) := by
    let a := PExpr.var 0
    exact zring_eq (env := values [n]) (e₁ := 4*(a*(2*a))-(2*a*(2*a)+2*(8*a)))
      (e₂ := 4*a*(a-4)) rfl
  rw [id]
  exact zpos_mul (zpos_mul (by decide) (zlt_trans (by decide) large)) (zsub_pos_of_lt large)

def orient (x : Int) : Int := if x < 0 then -1 else 1

theorem orientSign (x : Int) : UnitSign (orient x) := by
  cases dichotomy x with
  | inl h => exact .inr (ite_eq_left h)
  | inr h => exact .inl (ite_eq_right (fun e => znot_le_of_lt e h))

theorem orientPos {x : Int} (e : x ≠ 0) : 0 < orient x*x := by
  have h : orient x*x = mag x := by
    cases dichotomy x with
    | inl h => unfold orient mag; rw [ite_eq_left h,ite_eq_left h,zneg_mul,zone_mul]
    | inr h =>
      have k := fun hl => znot_le_of_lt hl h
      unfold orient mag
      rw [ite_eq_right k,ite_eq_right k,zone_mul]
  rw [h]
  have z := posSq e
  rw [← magSq x] at z
  obtain ⟨n,hn⟩ := zle_elim (magPos x)
  rw [zsub_zero] at hn
  rw [hn] at z ⊢
  cases n with
  | zero => exact False.elim (zlt_irrefl 0 z)
  | succ n => exact zpos_of_nat_succ n

theorem orientation {a b d n : Int} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : d = 2 ∨ d = -2) (h : mag (n*d-a*b) ≤ 2*n) :
    orient a*orient b*d = 2 := by
  let s := orient a * orient b
  have hs := signMul (orientSign a) (orientSign b)
  have p : 0 < s*(a*b) := by unfold s; rw [zmul_swap_pair]; exact zpos_mul (orientPos ha) (orientPos hb)
  have small : -(s*(n*d-a*b)) ≤ 2*n := by
    apply zle_trans (negLeMag _)
    rw [magMul,magUnit hs,zone_mul] <;> exact h
  have alt : s*d = 2 ∨ s*d = -2 := by
    change UnitSign s at hs
    rcases hs with e|e <;> rcases hd with f|f <;> rw [e,f] <;> decide
  cases alt with
  | inl e => exact e
  | inr e =>
    rw [zmul_sub,← zmul_assoc s n,zmul_comm s n,zmul_assoc n s,e,zmul_neg,
      zmul_comm n,zneg_sub,zsub_eq_add_neg,zneg_neg] at small
    have large := zlt_add_right p (2*n)
    rw [zzero_add] at large
    exact False.elim (znot_le_of_lt large small)

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem residualBound (J : Index B) (R : B → B → Int) (u w : B → Int)
    (hu : ∀ j, UnitSign (u j)) (hw : ∀ j, UnitSign (w j)) :
    mag (dot J (fun j => dot J (R j) u) w) ≤ sum J (mass J R) := by
  apply zle_trans (magSum J _)
  apply sumLe
  intro j
  rw [magMul,magUnit (hw j),zmul_one]
  apply zle_trans (magSum J _)
  apply sumLe
  intro l
  rw [magMul,magUnit (hu l),zmul_one]
  exact zle_refl _

theorem nonzeroScore (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int)
    (h : ∀ i j, UnitSign (X i j)) (he : size I = size J+1) (large : 4 < size J)
    {p : A → Int} (hp : ∀ i, UnitSign (p i))
    (hd : ∀ i k, defect J X i k * defect J X i k = 2-2*p i*p k)
    (diag : ∀ j, residual I J X v j j = 0)
    (ht : sum J (mass J (residual I J X v)) ≤ 2*size J)
    (hs : energy J (residual I J X v) ≤ 8*size J)
    (hh : sum J (mass J (residual I J X v)) ≤ 2*size J+1-sum I p*sum I p)
    (i : A) : dot J (X i) v ≠ 0 := by
  intro z
  let R := residual I J X v
  have sym (j l : B) : R j l = R l j := by
    unfold R residual
    rw [dotSym,deltaSym,zmul_comm (v l)]
  have u := residualBound J R (X i) (X i) (h i) (h i)
  have b := zle_trans (leMag _) (zle_trans u hh)
  unfold R at b
  rw [cross,z,zmul_zero,zsub_zero,rowNorm I hd,he,defect,dotSelf J (X i) (h i),
    deltaSelf,zmul_one,zsub_self,zmul_zero,zadd_zero] at b
  have r := diagonalPin (hp i) b
  have w := weightedBound J R (X i) (h i)
  have l := zle_trans (zle_mul_nonneg_left (by decide : (0 : Int) ≤ 4) w)
    (overlap J R sym diag)
  have tn : 0 ≤ sum J (mass J R) := sumNonneg J (fun _ => sumNonneg J (fun _ => magPos _))
  have bad := zlt_of_le_of_lt l (strictWall large ht tn hs)
  change 4*dot J (fun j => dot J (residual I J X v j) (X i))
    (fun j => dot J (residual I J X v j) (X i)) < _ at bad
  have eq := zeroScore I J X v hp hd i z
  dsimp only at eq
  rw [eq,he,r,zmul_assoc 2,signSq (hp i),zmul_one,zadd_mul,zone_mul,
    zsub_eq_add_neg,zadd_assoc,zadd_neg_self,zadd_zero,zmul_comm (size J) 2] at bad
  exact zlt_irrefl _ bad

end Bedrock.Frame
