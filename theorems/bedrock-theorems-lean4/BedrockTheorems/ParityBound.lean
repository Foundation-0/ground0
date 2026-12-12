import BedrockTheorems.Sums

/-!
# A parity bound for one excess row

Row signs determine the squared defect. Column signs remove a rank-one
term from the dual defect. Each remaining entry is a multiple of four.
-/

namespace Bedrock.Frame
open CoreInit

variable {A B : Type}

def parity (f : A → Int) : List A → Int
  | [] => 1
  | i :: xs => f i * parity f xs

theorem signParity {f : A → Int} (h : ∀ i, UnitSign (f i)) (xs : List A) :
    UnitSign (parity f xs) := by
  induction xs with
  | nil => exact .inl rfl
  | cons i xs ih => exact signMul (h i) ih

theorem parityMul (f g : A → Int) (xs : List A) :
    parity (fun i => f i * g i) xs = parity f xs * parity g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [parity, parity, parity, ih, zmul_swap_pair]

theorem parityStep {a b : Int} (ha : UnitSign a) (hb : UnitSign b) :
    ∃ k : Int, a - 1 + b = a*b + 4*k := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨-1,rfl⟩

theorem paritySum {f : A → Int} (h : ∀ i, UnitSign (f i)) (xs : List A) :
    ∃ k : Int, sList f xs = Int.ofNat xs.length - 1 + parity f xs + 4*k := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons i xs ih =>
    obtain ⟨k,e⟩ := ih
    obtain ⟨j,w⟩ := parityStep (h i) (signParity h xs)
    refine ⟨j+k, ?_⟩
    change f i + sList f xs = Int.ofNat xs.length + 1 - 1 + f i * parity f xs + 4*(j+k)
    rw [e, zmul_add, ← zadd_assoc _ (4*j), zadd_assoc _ (f i * parity f xs), ← w]
    let v := PExpr.var
    exact zring_eq (env := values [f i, Int.ofNat xs.length, parity f xs, 4*k])
      (e₁ := v 0 + (v 1 - 1 + v 2 + v 3)) (e₂ := v 1 + 1 - 1 + (v 0 - 1 + v 2) + v 3) rfl

theorem fourLower {x : Int} (hx : x ≠ 0) : (16 : Int) ≤ (4*x)*(4*x) := by
  have p : 1 ≤ x*x := posSq hx
  have h := zle_mul_nonneg_left (znonneg_ofNat 16) p
  rw [zmul_one] at h
  rw [zmul_swap_pair]
  exact h

theorem integerGap (k : Int) : 0 ≤ k*(k-1) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact zle_refl _
    | succ n => exact znonneg_mul (znonneg_ofNat _) (znonneg_diff_of_le (zpos_of_nat_succ _))
  | negSucc n =>
    rw [← zneg_mul_neg]
    exact znonneg_mul (znonneg_ofNat (n+1))
      (by rw [zneg_sub, zsub_eq_add_neg]; exact znonneg_add (znonneg_ofNat 1) (znonneg_ofNat (n+1)))

theorem fourMag (k : Int) : 4*mag (4*k) ≤ (4*k)*(4*k) := by
  apply zle_of_nonneg_diff
  rcases magCases (4*k) with ⟨e,_⟩|⟨e,_⟩
  · rw [e]
    have p : (4*k)*(4*k) - 4*(4*k) = 16*(k*(k-1)) := by
      let x := PExpr.var 0
      exact zring_eq (env := values [k]) (e₁ := 4*x*(4*x)-4*(4*x)) (e₂ := 16*(x*(x-1))) rfl
    rw [p]
    exact znonneg_mul (znonneg_ofNat 16) (integerGap _)
  · rw [e]
    have p : (4*k)*(4*k) - 4*(-(4*k)) = 16*((-k)*((-k)-1)) := by
      let x := PExpr.var 0
      exact zring_eq (env := values [k]) (e₁ := 4*x*(4*x)-4*(-(4*x))) (e₂ := 16*((-x)*((-x)-1))) rfl
    rw [p]
    exact znonneg_mul (znonneg_ofNat 16) (integerGap _)

theorem gapSquare {x p k : Int} (h : mag x ≤ 2) (hp : UnitSign p)
    (e : x = 4*k - 1 + p) : x*x = 2-2*p := by
  have bound : x*x ≤ 4 := by
    rw [← magSq]
    exact zle_trans (zle_mul_nonneg_left (magPos x) h) (zle_mul_nonneg_right (znonneg_ofNat 2) h)
  rcases hp with rfl | rfl
  · rw [zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero] at e
    rw [e] at bound ⊢
    by_cases hk : k = 0
    · rw [hk]; rfl
    exact False.elim (znot_le_of_lt (show (4:Int) < 16 by decide) (zle_trans (fourLower hk) bound))
  · apply zle_antisymm bound
    apply zle_of_nonneg_diff
    rw [e]
    have q : (4*k-1+ -1)*(4*k-1+ -1) - 4 = 16*(k*(k-1)) := by
      let x := PExpr.var 0
      exact zring_eq (env := values [k]) (e₁ := (4*x-1+ -1)*(4*x-1+ -1)-4) (e₂ := 16*(x*(x-1))) rfl
    change (0 : Int) ≤ (4*k-1+ -1)*(4*k-1+ -1) - 4
    rw [q]
    exact znonneg_mul (znonneg_ofNat 16) (integerGap _)

theorem oddSquare {x p k : Int} (hp : UnitSign p) (e : x = 4*k+p) : 1 ≤ x*x := by
  apply posSq
  intro hx
  have r : 4*k = -p := by
    exact zadd_right_cancel (e.symm.trans (hx.trans (zneg_add_self p).symm))
  have q : (4*k)*(4*k) = 1 := by rw [r, zneg_mul_neg, signSq hp]
  by_cases hk : k = 0
  · rw [hk] at q
    exact (show (4*0: Int)*(4*0) ≠ 1 by decide) q
  have z := fourLower hk
  rw [q] at z
  exact znot_le_of_lt (show (1:Int) < 16 by decide) z

variable [DecidableEq A] [DecidableEq B]

theorem parityDot (J : Index B) (f g : B → Int) (hf : ∀ i, UnitSign (f i))
    (hg : ∀ i, UnitSign (g i)) :
    ∃ k : Int, dot J f g = size J - 1 + parity f J.xs * parity g J.xs + 4*k := by
  obtain ⟨k,e⟩ := paritySum (fun i => signMul (hf i) (hg i)) J.xs
  rw [parityMul] at e
  exact ⟨k,e⟩

theorem residualSelf (I : Index A) (J : Index B) (X : A → B → Int) (v : B → Int)
    (h : ∀ i j, UnitSign (X i j)) (he : size I = size J + 1) (hv : ∀ j, UnitSign (v j)) (j : B) :
    residual I J X v j j = 0 := by
  unfold residual
  rw [dotSelf I (trans X j) (fun i => h i j), deltaSelf, signSq (hv j), zmul_one, he]
  rw [zsub_eq_add_neg _ (size J), zadd_comm (size J), zadd_assoc, zadd_neg_self, zadd_zero, zsub_self]


theorem defectParity (J : Index B) (X : A → B → Int) (h : Admissible J X)
    (h4 : ∃ k : Int, size J = 4*k) (i k : A) :
    defect J X i k * defect J X i k = 2-2*parity (X i) J.xs*parity (X k) J.xs := by
  unfold defect
  rw [zmul_assoc]
  cases decEq i k with
  | isTrue e =>
    rw [e, deltaSelf, zmul_one, dotSelf J _ (h.1 k), zsub_self, signSq (signParity (h.1 k) J.xs)]
    rfl
  | isFalse ne =>
    obtain ⟨n,hn⟩ := h4
    obtain ⟨u,hu⟩ := parityDot J (X i) (X k) (h.1 i) (h.1 k)
    rw [deltaNe ne, zmul_zero, zsub_zero]
    apply gapSquare (k := n+u) (h.2 _ _ ne)
      (signMul (signParity (h.1 i) J.xs) (signParity (h.1 k) J.xs))
    rw [hu, hn]
    let v := PExpr.var
    exact zring_eq (env := values [n, parity (X i) J.xs * parity (X k) J.xs, u])
      (e₁ := 4*v 0 - 1 + v 1 + 4*v 2) (e₂ := 4*(v 0 + v 2) - 1 + v 1) rfl

theorem residualMultiple (I : Index A) (J : Index B) (X : A → B → Int)
    (h : ∀ i j, UnitSign (X i j)) (he : size I = size J + 1)
    (h4 : ∃ k : Int, size J = 4*k) (j l : B) :
    ∃ a : Int, residual I J X (fun b => parity (trans X b) I.xs) j l = 4*a := by
  cases decEq j l with
  | isTrue e =>
    rw [e, residualSelf I J X (fun b => parity (trans X b) I.xs) h he (fun b => signParity (fun i => h i b) I.xs)]
    exact ⟨0,rfl⟩
  | isFalse ne =>
    obtain ⟨n,hn⟩ := h4
    obtain ⟨u,hu⟩ := parityDot I (trans X j) (trans X l) (fun i => h i j) (fun i => h i l)
    refine ⟨n+u, ?_⟩
    unfold residual
    rw [hu, he, deltaNe ne, zmul_zero, zsub_zero, hn]
    let v := PExpr.var
    exact zring_eq (env := values [n,parity (trans X j) I.xs * parity (trans X l) I.xs,u])
      (e₁ := 4*v 0 + 1 - 1 + v 1 + 4*v 2 - v 1) (e₂ := 4*(v 0 + v 2)) rfl

theorem dualBound {x p : Int} (hp : UnitSign p) (h : 4*mag (x-p) ≤ (x-p)*(x-p)) :
    (x-p)*(x-p) ≤ 2*(x*x)-2 := by
  have e : -((x-p)*p) ≤ mag (x-p) := by
    rcases hp with rfl|rfl
    · rw [zmul_one]; exact negLeMag _
    · rw [zmul_neg,zmul_one,zneg_neg]; exact leMag _
  have k := zle_trans (zle_mul_nonneg_left (znonneg_ofNat 4) e) h
  apply zle_of_nonneg_diff
  have q : (2*(x*x)-2) - (x-p)*(x-p) =
      (x-p)*(x-p) - 4*(-((x-p)*p)) := by
    have l : (2*(x*x)-2*(p*p)) - (x-p)*(x-p) =
        (x-p)*(x-p) - 4*(-((x-p)*p)) := by
      let a := PExpr.var 0
      let b := PExpr.var 1
      exact zring_eq (env := values [x,p]) (e₁ := 2*(a*a)-2*(b*b)-(a-b)*(a-b))
        (e₂ := (a-b)*(a-b)-4*(-((a-b)*b))) rfl
    rw [signSq hp, zmul_one] at l
    exact l
  rw [q]
  exact znonneg_diff_of_le k

theorem dotSquared (I : Index A) (f g : A → Int) :
    dot I f g * dot I f g =
      sum I (fun i => sum I (fun j => (f i*f j)*(g i*g j))) := by
  unfold dot
  rw [← sumMul]
  apply sumExt
  intro i
  rw [← mulSum]
  exact sumExt _ (fun j => zmul_swap_pair _ _ _ _)

theorem doubleSwap (I : Index A) (J : Index B) (f : A → A → B → B → Int) :
    sum I (fun i => sum I (fun k => sum J (fun j => sum J (f i k j)))) =
      sum J (fun j => sum J (fun l => sum I (fun i => sum I (fun k => f i k j l)))) := by
  have aux (g : A → B → B → Int) :
      sum I (fun i => sum J (fun j => sum J (g i j))) =
        sum J (fun j => sum J (fun l => sum I (fun i => g i j l))) := by
    rw [sumSwap]
    exact sumExt J (fun j => sumSwap I J (fun i => g i j))
  rw [sumExt I (fun i => aux (f i))]
  exact aux (fun i j l => sum I (fun k => f i k j l))

def frobenius (I : Index A) (F : A → A → Int) :=
  sum I (fun i => sum I (fun k => F i k * F i k))

theorem gramTrace (I : Index A) (J : Index B) (X : A → B → Int) :
    frobenius I (fun i k => dot J (X i) (X k)) =
      frobenius J (fun j l => dot I (trans X j) (trans X l)) := by
  have aux (i k : A) :
      dot J (X i) (X k) * dot J (X i) (X k) =
        sum J (fun j => sum J (fun l => (X i j*X k j)*(X i l*X k l))) := by
    unfold dot
    rw [← sumMul]
    exact sumExt J (fun j => (mulSum J (X i j*X k j) (fun l => X i l*X k l)).symm)
  unfold frobenius
  rw [sumExt I (fun i => sumExt I (fun k => aux i k)), doubleSwap I J
    (fun i k j l => (X i j*X k j)*(X i l*X k l))]
  exact sumExt J (fun j => sumExt J (fun l => (dotSquared I (trans X j) (trans X l)).symm))


theorem shiftTrace (I : Index A) (F : A → A → Int) (n d : Int) (h : ∀ i, F i i = d) :
    frobenius I (fun i k => F i k - n * delta i k) =
      frobenius I F + size I * (n*n - 2*n*d) := by
  have aux (i k : A) : (F i k - n * delta i k) * (F i k - n * delta i k) =
      F i k * F i k + delta i k * (n*n - 2*n*d) := by
    cases decEq i k with
    | isTrue e =>
      rw [e, deltaSelf, h, zmul_one, zone_mul]
      let x := PExpr.var 0
      let y := PExpr.var 1
      exact zring_eq (env := values [d,n])
        (e₁ := (x-y)*(x-y)) (e₂ := x*x + (y*y - 2*y*x)) rfl
    | isFalse ne =>
      rw [deltaNe ne, zmul_zero, zsub_zero, zzero_mul, zadd_zero]
  unfold frobenius
  rw [sumExt I (fun i => sumExt I (fun k => aux i k)), ← sumConst, ← sumAdd]
  apply sumExt
  intro i
  rw [sumAdd, pick I i (fun _ => n*n-2*n*d)]

theorem defectTrace (I : Index A) (J : Index B) (X : A → B → Int)
    (h : ∀ i j, UnitSign (X i j)) (he : size I = size J + 1) :
    frobenius J (fun j l => dot I (trans X j) (trans X l) - size J * delta j l) =
      frobenius I (defect J X) - size J * size J := by
  unfold defect
  rw [shiftTrace J (fun j l => dot I (trans X j) (trans X l)) _ (size I)
         (fun j => dotSelf I (trans X j) (fun i => h i j)),
      shiftTrace I (fun i k => dot J (X i) (X k)) _ (size J)
         (fun i => dotSelf J (X i) (h i)), gramTrace I J X, he]
  let n := PExpr.var 0
  let g := PExpr.var 1
  exact zring_eq (env := values [size J, frobenius J (fun j l => dot I (trans X j) (trans X l))])
    (e₁ := g + n * (n*n - 2*n*(n+1))) (e₂ := g + (n+1)*(n*n - 2*n*n) - n*n) rfl

theorem parityTrace (I : Index A) (J : Index B) (X : A → B → Int) (p : A → Int)
    (h : ∀ i k, defect J X i k * defect J X i k = 2-2*p i*p k) :
    frobenius I (defect J X) = size I * (size I*2) - 2*sum I p*sum I p := by
  unfold frobenius
  rw [sumExt I (fun i => sumExt I (fun k => h i k))]
  have e (i : A) : sum I (fun k => 2-2*p i*p k) = size I*2 - 2*p i*sum I p := by
    rw [sumSub, sumConst, mulSum]
  rw [sumExt I e, sumSub, sumConst, sumMul, mulSum]

theorem traceUpper (J : Index B) (R F : B → B → Int) (h : ∀ j l, R j l * R j l ≤ 2*(F j l * F j l)-2) :
    frobenius J R ≤ 2*frobenius J F - size J*(size J*2) := by
  have e (j : B) : sum J (fun l => 2*(F j l * F j l)-2) =
      2*sum J (fun l => F j l * F j l) - size J*2 := by
    rw [sumSub, sumConst, mulSum]
  have k := sumLe J (fun j => sumLe J (fun l => h j l))
  rw [sumExt J e, sumSub, sumConst, mulSum] at k
  exact k


theorem oddParitySum (I : Index A) (p : A → Int) (hp : ∀ i, UnitSign (p i))
    (n : Int) (h : size I = 4*n + 1) : 1 ≤ sum I p * sum I p := by
  obtain ⟨k,e⟩ := paritySum hp I.xs
  change sum I p = size I - 1 + parity p I.xs + 4*k at e
  apply oddSquare (k := n+k) (signParity hp I.xs)
  rw [e,h]
  let v := PExpr.var
  exact zring_eq (env := values [n, parity p I.xs,k])
    (e₁ := 4*v 0 + 1 - 1 + v 1 + 4*v 2) (e₂ := 4*(v 0+v 2)+v 1) rfl

/-- The signed defect has small total magnitude and small squared norm.
The signs are products over the rows and columns, respectively. -/
theorem parityBound (I : Index A) (J : Index B) (X : A → B → Int)
    (h : Admissible J X) (he : size I = size J + 1) (h4 : ∃ k : Int, size J = 4*k) :
    ∃ (p : A → Int) (v : B → Int), (∀ i, UnitSign (p i)) ∧ (∀ j, UnitSign (v j)) ∧
      (∀ i k, defect J X i k * defect J X i k = 2-2*p i*p k) ∧
      (1 ≤ sum I p * sum I p) ∧
      (let R := residual I J X v
       4*sum J (fun j => sum J (fun l => mag (R j l))) ≤
         sum J (fun j => sum J (fun l => R j l * R j l)) ∧
       sum J (fun j => sum J (fun l => R j l * R j l)) ≤ 8*size J+4-4*sum I p*sum I p) := by
  let p (i : A) := parity (X i) J.xs
  let v (j : B) := parity (trans X j) I.xs
  let R := residual I J X v
  let C (j l : B) := dot I (trans X j) (trans X l) - size J * delta j l
  have hp (i : A) : UnitSign (p i) := signParity (h.1 i) _
  have hv (j : B) : UnitSign (v j) := signParity (fun i => h.1 i j) _
  have row := defectParity J X h h4
  have low (j l : B) : 4*mag (R j l) ≤ R j l * R j l := by
    obtain ⟨k,e⟩ := residualMultiple I J X h.1 he h4 j l
    change R j l = 4*k at e
    rw [e]
    exact fourMag k
  refine ⟨p, v, hp, hv, row, ?_, ?_, ?_⟩
  · obtain ⟨n,hn⟩ := h4
    exact oddParitySum I p hp n (he.trans (congrArg (fun t => t+1) hn))
  · rw [← mulSum]
    apply sumLe
    intro j
    rw [← mulSum]
    exact sumLe J (low j)
  · have upper := traceUpper J R C
      (fun j l => dualBound (x := C j l) (signMul (hv j) (hv l)) (low j l))
    apply zle_trans upper
    unfold C
    rw [defectTrace I J X h.1 he, parityTrace I J X p row, he]
    have e (n r : Int) :
        2*((n+1)*((n+1)*2)-2*r*r-n*n)-n*(n*2) = 8*n+4-4*r*r := by
      let a := PExpr.var 0
      let b := PExpr.var 1
      exact zring_eq (env := values [n,r])
        (e₁ := 2*((a+1)*((a+1)*2)-2*b*b-a*a)-a*(a*2)) (e₂ := 8*a+4-4*b*b) rfl
    rw [e]
    exact zle_refl _

end Bedrock.Frame
