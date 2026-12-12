import BedrockTheorems.FrameBounds
import BedrockTheorems.ParityBound
import BedrockTheorems.PrimePower

/-! Switching the one-excess array and excluding impossible completions.
The upper bound uses only integer Gram identities and positivity. -/
namespace Bedrock.Frame
open CoreInit

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem switched (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int)
    {p : A → Int} (hp : ∀ i, UnitSign (p i))
    (hd : ∀ i k, defect J X i k * defect J X i k = 2-2*p i*p k)
    (hx : ∀ i j, UnitSign (X i j))
    (ht : sum J (mass J (residual I J X v)) ≤ 2*size J)
    (nz : ∀ i, dot J (X i) v ≠ 0) (i k : A) :
    orient (dot J (X i) v) * orient (dot J (X k) v) * defect J X i k = 1-p i*p k := by
  rcases bCases hp hd i k with ⟨e,z⟩|⟨e,d⟩
  · rw [z,zmul_zero,e,signSq (hp k),zsub_self]
  · have b := zle_trans (residualBound J (residual I J X v) (X i) (X k) (hx i) (hx k)) ht
    rw [cross,bipartite I hp hd e,zzero_add] at b
    rw [orientation (nz i) (nz k) d b,e,zneg_mul,signSq (hp k)]
    rfl

/-- The oriented rows have a sign border with Gram nI + J. -/
theorem completion (I : Index A) (J : Index B) (X : A → B → Int)
    (h : Admissible J X) (he : size I = size J+1) (large : 4 < size J)
    (h4 : ∃ k : Int, size J = 4*k) :
    ∃ (Z : A → B → Int) (p : A → Int), (∀ i j, UnitSign (Z i j)) ∧
      (∀ i, UnitSign (p i)) ∧ (sum I p * sum I p ≤ 2*size J+1) ∧
      ∀ i k, defect J Z i k = 1-p i*p k := by
  obtain ⟨p,v,hp,hv,hd,lo,t,s⟩ := parityBound I J X h he h4
  have nn : 0 ≤ sum J (mass J (residual I J X v)) :=
    sumNonneg J (fun _ => sumNonneg J (fun _ => magPos _))
  obtain ⟨ht,hs,hr,hh⟩ := numericBounds lo t s nn
  have nz := nonzeroScore I J X v h.1 he large hp hd (residualSelf I J X v h.1 he hv) ht hs hh
  let a (i : A) := orient (dot J (X i) v)
  let Z (i : A) (j : B) := a i * X i j
  have hz (i j) : UnitSign (Z i j) := signMul (orientSign _) (h.1 i j)
  refine ⟨Z,p,hz,hp,hr,?_⟩
  intro i k
  cases decEq i k with
  | isTrue e =>
    rw [e,defect,dotSelf J _ (hz k),signSq (hp k),deltaSelf,zmul_one,zsub_self,zsub_self]
  | isFalse e =>
    have b := switched I J X v hp hd h.1 ht nz i k
    rw [defect,deltaNe e,zmul_zero,zsub_zero] at b
    rw [defect,deltaNe e,zmul_zero,zsub_zero]
    change dot J (fun j => a i*X i j) (fun j => a k*X k j) = _
    rw [dotScale,dotSym,dotScale,dotSym J (X k),← zmul_assoc]
    exact b

/-- Test the switched Gram on u = (n+m) p - r 1, where r is the parity sum. -/
theorem testVector (I : Index A) (J : Index B) (Z : A → B → Int) (p : A → Int)
    (he : size I = size J+1) (hp : ∀ i, UnitSign (p i))
    (hz : ∀ i k, defect J Z i k = 1-p i*p k) :
    0 ≤ ((size J+size I)*size I - sum I p*sum I p) *
      (sum I p*sum I p - (2*size J+1)) := by
  let n := size J
  let m := size I
  let r := sum I p
  let u (i : A) := (n+m)*p i-r
  have h1 : sum I u = (n+m)*r-m*r := by unfold u; rw [sumSub,mulSum,sumConst]
  have h2 : dot I u p = (n+m)*m-r*r := by
    unfold u
    rw [dotSub,dotScale,dotSelf I p hp]
    have c : dot I (fun _ => r) p = r*r := mulSum I r p
    rw [c]
  have step (i : A) : dot I (defect J Z i) u + n*u i = p i*(r*r - (2*n+1)) := by
    rw [dotExt I (hz i),dotSub,dotScale,dotSym I p u,h2]
    have c : dot I (fun _ => 1) u = sum I u := (mulSum I 1 u).trans (zone_mul _)
    rw [c,h1]
    change (n+m)*r-m*r - p i*((n+m)*m-r*r) + n*((n+m)*p i-r) = _
    rw [show m = n+1 from he]
    let x := PExpr.var 0
    let y := PExpr.var 1
    let z := PExpr.var 2
    exact zring_eq (env := values [n,r,p i])
      (e₁ := (x+(x+1))*y-(x+1)*y - z*((x+(x+1))*(x+1)-y*y) + x*((x+(x+1))*z-y))
      (e₂ := z*(y*y-(2*x+1))) rfl
  have pos : 0 ≤ dot J (combine I Z u) (combine I Z u) :=
    sumNonneg J (fun _ => zsq_nonneg _)
  rw [integrated] at pos
  have q (i : A) : u i * (dot I (defect J Z i) u + size J*u i) = u i*p i*(r*r-(2*n+1)) := by
    rw [zmul_assoc (u i),← step]
  rw [sumExt I q,sumMul,show sum I (fun i => u i * p i) = _ from h2] at pos
  exact pos

theorem paritySquare {n r : Int} (big : 4 < n) (upper : r*r ≤ 2*n+1)
    (pos : 0 ≤ ((n+(n+1))*(n+1)-r*r)*(r*r-(2*n+1))) : 2*n+1 = r*r := by
  have larger : 2*n+1 < (n+(n+1))*(n+1) := by
    apply zlt_of_sub_pos
    have eq : (n+(n+1))*(n+1) - (2*n+1) = n*(2*n+1) := by
      let a := PExpr.var 0
      exact zring_eq (env := values [n]) (e₁ := (a+(a+1))*(a+1)-(2*a+1)) (e₂ := a*(2*a+1)) rfl
    rw [eq]
    have np : 0 < n := zlt_trans (by decide) big
    exact zpos_mul np (zpos_add_pos (zpos_mul (by decide) np) (by decide))
  exact zle_antisymm (zle_of_nonneg_diff
    (znonneg_of_pos_mul_nonneg (zsub_pos_of_lt (zlt_of_le_of_lt upper larger)) pos)) upper

theorem squareNecessary (I : Index A) (J : Index B) (X : A → B → Int)
    (h : Admissible J X) (he : size I = size J+1) (large : 4 < size J)
    (h4 : ∃ k : Int, size J = 4*k) : Width.Square J.xs.length := by
  obtain ⟨Z,p,_,hp,upper,hz⟩ := completion I J X h he large h4
  have pos := testVector I J Z p he hp hz
  rw [he] at pos
  have eq := paritySquare large upper pos
  rw [← magSq] at eq
  obtain ⟨k,hk⟩ := zle_elim (magPos (sum I p))
  rw [zsub_zero] at hk
  rw [hk] at eq
  exact ⟨k,Int.ofNat_inj.mp eq⟩
end Bedrock.Frame
