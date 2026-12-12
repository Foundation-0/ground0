import BedrockTheorems.Sums

/-! Factor the row and column defects through the original sign array. -/
namespace Bedrock.Frame
open CoreInit

variable {A B : Type} [DecidableEq A] [DecidableEq B]

theorem dotExt (I : Index A) {f g : A → Int} (h : ∀ i, f i = g i) (u : A → Int) :
    dot I f u = dot I g u := sumExt I (fun i => congrArg (· * u i) (h i))

theorem dotSub (I : Index A) (f g u : A → Int) :
    dot I (fun i => f i - g i) u = dot I f u - dot I g u := by
  unfold dot
  rw [sumExt I (fun i => zsub_mul (f i) (g i) (u i)),sumSub]

theorem dotScale (I : Index A) (a : Int) (f g : A → Int) :
    dot I (fun i => a*f i) g = a*dot I f g := by
  unfold dot
  rw [sumExt I (fun i => zmul_assoc a (f i) (g i)),mulSum]

theorem dotDelta (I : Index A) (i : A) (f : A → Int) : dot I (delta i) f = f i := pick I i f

def combine (I : Index A) (X : A → B → Int) (u : A → Int) (j : B) := dot I u (trans X j)

theorem dual (I : Index A) (J : Index B) (X : A → B → Int) (u : A → Int) (v : B → Int) :
    dot J (combine I X u) v = dot I u (fun i => dot J (X i) v) := by
  unfold dot combine trans
  change sum J (fun j => sum I (fun i => u i * X i j) * v j) = _
  rw [sumExt J (fun j => (sumMul I (v j) (fun i => u i * X i j)).symm),sumSwap]
  refine sumExt I (fun i => ?_)
  rw [← mulSum]
  exact sumExt J (fun j => zmul_assoc ..)

theorem transfer (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int)
    (i : A) (j : B) : dot J (residual I J X v j) (X i) =
    combine I X (defect J X i) j - v j * dot J (X i) v := by
  change dot J (fun l => (dot I (trans X j) (trans X l) - size J * delta j l)
      - v j*v l) (X i) = _
  rw [dotSub,dotScale,dotSym J v,dotSub,dotScale,dotDelta]
  change dot J (combine I X (trans X j)) (X i) - _ - _ =
      dot I (fun k => dot J (X i) (X k) - size J * delta i k) (trans X j) - _
  rw [dual,dotSub,dotScale,dotDelta,dotSym I (trans X j)]
  exact congrArg (fun a => a - size J * X i j - v j * dot J (X i) v)
    (dotExt I (fun k => dotSym J (X k) (X i)) (trans X j))

theorem applyDefect (I : Index A) (J : Index B) (X : A → B → Int) (a : A → Int) (k : A) :
    dot J (combine I X a) (X k) = dot I (defect J X k) a + size J*a k := by
  rw [dual,dotSym I a,dotExt I (fun l => dotSym J (X l) (X k))]
  unfold defect
  rw [dotSub,dotScale,dotDelta,zsub_eq_add_neg,zadd_assoc,zneg_add_self,zadd_zero]

theorem cross (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int)
    (i k : A) :
    dot J (fun j => dot J (residual I J X v j) (X i)) (X k) =
    dot I (defect J X k) (defect J X i) + size J * defect J X i k -
    dot J (X i) v * dot J (X k) v := by
  rw [dotExt J (transfer I J X v i), dotSub, applyDefect,
    dotExt J (fun j => zmul_comm (v j) (dot J (X i) v)), dotScale,dotSym J v]

theorem squareChoices {x a : Int} (e : x*x = a*a) : x = a ∨ x = -a := by
  have h : (x-a)*(x+a) = 0 := by
    rw [zsub_mul,zmul_add,zmul_add,zmul_comm a x,e,zadd_comm (a*a),zsub_self]
  cases (zmul_eq_zero).mp h with
  | inl h => exact .inl (zeq_of_sub_eq_zero h)
  | inr h => exact .inr (zeq_of_sub_eq_zero (by rw [zsub_eq_add_neg,zneg_neg,h]))

omit [DecidableEq A] in
theorem bCases {p : A → Int} {D : A → A → Int}
    (hp : ∀ i, UnitSign (p i)) (hd : ∀ i k, D i k * D i k = 2-2*p i*p k) (i k : A) :
    (p i = p k ∧ D i k = 0) ∨ (p i = -p k ∧ (D i k = 2 ∨ D i k = -2)) := by
  have e := hd i k
  rw [zmul_assoc] at e
  cases squareChoices ((signSq (hp i)).trans (signSq (hp k)).symm) with
  | inl h =>
    rw [h,signSq (hp k)] at e
    exact .inl ⟨h,(zsq_eq_zero_iff _).mp e⟩
  | inr h =>
    rw [h,zneg_mul,signSq (hp k)] at e
    exact .inr ⟨h,squareChoices (a := 2) e⟩

theorem bipartite (I : Index A) {p : A → Int} {D : A → A → Int}
    (hp : ∀ i, UnitSign (p i)) (hd : ∀ i k, D i k * D i k = 2-2*p i*p k)
    {i k : A} (opp : p i = -p k) : dot I (D k) (D i) = 0 := by
  refine (sumExt I (g := fun _ => 0) (fun l => ?_)).trans (sumZero I)
  rcases bCases hp hd k l with ⟨_,e⟩|⟨a,_⟩
  · rw [e,zzero_mul]
  rcases bCases hp hd i l with ⟨_,e⟩|⟨b,_⟩
  · rw [e,zmul_zero]
  rw [b,a,zneg_neg] at opp
  rcases hp l with e|e <;> rw [e] at opp <;> exact False.elim (by revert opp; decide)

theorem rowNorm (I : Index A) {p : A → Int} {D : A → A → Int}
    (hd : ∀ i k, D i k * D i k = 2-2*p i*p k) (i : A) :
    dot I (D i) (D i) = size I*2-2*p i*sum I p := by
  unfold dot
  rw [sumExt I (hd i),sumSub,sumConst,mulSum]

theorem integrated (I : Index A) (J : Index B) (X : A → B → Int) (u : A → Int) :
    dot J (combine I X u) (combine I X u) =
    sum I (fun k => u k * (dot I (defect J X k) u + size J * u k)) := by
  rw [dual]
  refine sumExt I (fun k => congrArg (u k * ·) ?_)
  exact (dotSym J (X k) _).trans (applyDefect I J X u k)

theorem zeroScore (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int)
    {p : A → Int} (hp : ∀ i, UnitSign (p i))
    (hd : ∀ i k, defect J X i k * defect J X i k = 2-2*p i*p k)
    (i : A) (e : dot J (X i) v = 0) :
    let u := fun j => dot J (residual I J X v j) (X i)
    dot J u u = size J * (size I*2-2*p i*sum I p) := by
  let u := fun j => dot J (residual I J X v j) (X i)
  let D := defect J X
  have eq (j : B) : u j = combine I X (D i) j := by
    unfold u D
    rw [transfer,e,zmul_zero,zsub_zero]
  change dot J u u = _
  rw [dotExt J eq, dotSym,dotExt J eq,integrated,← rowNorm I hd i]
  unfold dot
  rw [← mulSum]
  refine sumExt I (fun k => ?_)
  change D i k * (dot I (D k) (D i) + size J * D i k) = size J * (D i k * D i k)
  rcases bCases hp hd i k with ⟨_,h⟩|⟨h,_⟩
  · change D i k = 0 at h
    rw [h,zzero_mul,zzero_mul,zmul_zero]
  · rw [bipartite I hp hd h,zzero_add,← zmul_assoc,zmul_comm (D i k),zmul_assoc]

end Bedrock.Frame
