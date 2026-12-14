/-
Pure-Init Lean 4.36.0 formal verification certificates for the
LEO Orbital Conjunction Wilkinson-Tube Guard:
  1. Division-free 2D B-plane Mahalanobis adjugate equivalence & Sylvester positivity
  2. 2D and 3D Dyadic Graded Diagonal Congruence invariance (det, quad, PSD, pencil)
  3. 2D O(2) orthogonal / swap invariance and 3D S3 frame-permutation invariance
  4. Equivariant Dekker det2x2 antisymmetry & 3-tier Wilkinson-tube adaptive guard soundness
  5. 3x3 Bareiss pivot identity, 3x3 Sylvester sum-of-squares PSD, S*adj(S) = det(S)*I,
     and exact 3D Rimon-Boyd / Alfano Primal-Dual ellipsoid separation soundness.

Pure Init formalization verified with leanchecker --fresh (axioms subseteq {propext}).
-/

namespace OrbitalConjunctionCerts

/- ================= Private Pure-Init Reflective Int Ring Prover ================= -/

private inductive RExpr where
  | lit (c : Int)
  | var (i : Nat)
  | add (a b : RExpr)
  | sub (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)

private instance : Add RExpr := ⟨RExpr.add⟩
private instance : Sub RExpr := ⟨RExpr.sub⟩
private instance : Neg RExpr := ⟨RExpr.neg⟩
private instance : Mul RExpr := ⟨RExpr.mul⟩
private instance (n : Nat) : OfNat RExpr n := ⟨RExpr.lit (Int.ofNat n)⟩

private def intIsZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

private theorem intIsZero_eq_true : ∀ c : Int, intIsZero c = true → c = 0
  | .ofNat 0, _ => rfl
  | .ofNat (_ + 1), h => Bool.noConfusion h
  | .negSucc _, h => Bool.noConfusion h

private def natCmp : Nat → Nat → Ordering
  | 0, y => match y with | 0 => .eq | _ + 1 => .lt
  | x + 1, y => match y with | 0 => .gt | y' + 1 => natCmp x y'

private theorem natCmp_eq : ∀ x y : Nat, natCmp x y = .eq → x = y
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Ordering.noConfusion h
  | _ + 1, 0, h => Ordering.noConfusion h
  | x + 1, y + 1, h => congrArg Nat.succ (natCmp_eq x y h)

private def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | x + 1, y => match y with | 0 => false | y' + 1 => natLeBool x y'

private def monCmp : List Nat → List Nat → Ordering
  | [], m2 => match m2 with | [] => .eq | _ :: _ => .lt
  | x :: xs, m2 => match m2 with
    | [] => .gt
    | y :: ys => match natCmp x y with | .lt => .lt | .gt => .gt | .eq => monCmp xs ys

private theorem monCmp_eq : ∀ m1 m2 : List Nat, monCmp m1 m2 = .eq → m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => Ordering.noConfusion h
  | _ :: _, [], h => Ordering.noConfusion h
  | x :: xs, y :: ys, h => by
    change (match natCmp x y with | Ordering.lt => Ordering.lt | Ordering.gt => Ordering.gt | Ordering.eq => monCmp xs ys) = Ordering.eq at h
    cases hc : natCmp x y with
    | lt => rw [hc] at h; exact Ordering.noConfusion h
    | gt => rw [hc] at h; exact Ordering.noConfusion h
    | eq => rw [hc] at h; rw [natCmp_eq x y hc, monCmp_eq xs ys h]

private def insertMon (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => match natLeBool x y with | true => x :: y :: ys | false => y :: insertMon x ys

private def mergeMon : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => insertMon x (mergeMon xs ys)

private def insertTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => match intIsZero c with | true => [] | false => [(m, c)]
  | (m', c') :: rest =>
    match monCmp m m' with
    | .lt => match intIsZero c with | true => (m', c') :: rest | false => (m, c) :: (m', c') :: rest
    | .gt => (m', c') :: insertTerm m c rest
    | .eq => match intIsZero (c + c') with | true => rest | false => (m', c + c') :: rest

private def negPoly : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m, c) :: rest => (m, -c) :: negPoly rest

private def addPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], q => q
  | (m, c) :: rest, q => insertTerm m c (addPoly rest q)

private def scaleTerm (m : List Nat) (c : Int) : List (List Nat × Int) → List (List Nat × Int)
  | [] => []
  | (m', c') :: rest => insertTerm (mergeMon m m') (c * c') (scaleTerm m c rest)

private def mulPoly : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], _ => []
  | (m, c) :: rest, q => addPoly (scaleTerm m c q) (mulPoly rest q)

private def norm : RExpr → List (List Nat × Int)
  | .lit c => match intIsZero c with | true => [] | false => [([], c)]
  | .var i => [([i], 1)]
  | .add a b => addPoly (norm a) (norm b)
  | .sub a b => addPoly (norm a) (negPoly (norm b))
  | .neg a => negPoly (norm a)
  | .mul a b => mulPoly (norm a) (norm b)

private def evalExpr (env : Nat → Int) : RExpr → Int
  | .lit c => c
  | .var i => env i
  | .add a b => evalExpr env a + evalExpr env b
  | .sub a b => evalExpr env a - evalExpr env b
  | .neg a => -(evalExpr env a)
  | .mul a b => evalExpr env a * evalExpr env b

private def evalMon (env : Nat → Int) : List Nat → Int
  | [] => 1
  | i :: ms => env i * evalMon env ms

private def evalPoly (env : Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (m, c) :: rest => c * evalMon env m + evalPoly env rest

private theorem evalMon_insert (env : Nat → Int) (x : Nat) :
    ∀ ms : List Nat, evalMon env (insertMon x ms) = env x * evalMon env ms
  | [] => rfl
  | y :: ys => by
    unfold insertMon
    cases natLeBool x y with
    | true => rfl
    | false =>
      simp only [evalMon]
      rw [evalMon_insert env x ys]
      rw [← Int.mul_assoc (env y) (env x), Int.mul_comm (env y) (env x), Int.mul_assoc]

private theorem evalMon_merge (env : Nat → Int) :
    ∀ m1 m2 : List Nat, evalMon env (mergeMon m1 m2) = evalMon env m1 * evalMon env m2
  | [], ys => by simp only [mergeMon, evalMon, Int.one_mul]
  | x :: xs, ys => by
    simp only [mergeMon, evalMon]
    rw [evalMon_insert, evalMon_merge env xs ys, Int.mul_assoc]

private theorem evalPoly_insert (env : Nat → Int) (m : List Nat) (c : Int) :
    ∀ p : List (List Nat × Int),
      evalPoly env (insertTerm m c p) = c * evalMon env m + evalPoly env p
  | [] => by
    unfold insertTerm
    cases hc : intIsZero c with
    | false => simp only [evalPoly]
    | true =>
      have hcz := intIsZero_eq_true c hc
      subst hcz
      simp only [evalPoly, Int.zero_mul, Int.zero_add]
  | (m', c') :: rest => by
    unfold insertTerm
    cases hcmp : monCmp m m' with
    | lt =>
      cases hc : intIsZero c with
      | false => rfl
      | true =>
        have hcz := intIsZero_eq_true c hc
        subst hcz
        simp only [evalPoly, Int.zero_mul, Int.zero_add]
    | eq =>
      have hm := monCmp_eq m m' hcmp
      subst hm
      cases hs : intIsZero (c + c') with
      | false => simp only [evalPoly, Int.add_mul, Int.add_assoc]
      | true =>
        have hsz := intIsZero_eq_true (c + c') hs
        simp only [evalPoly]
        rw [← Int.add_assoc, ← Int.add_mul, hsz, Int.zero_mul, Int.zero_add]
    | gt =>
      simp only [evalPoly]
      rw [evalPoly_insert env m c rest]
      rw [← Int.add_assoc, Int.add_comm (c' * evalMon env m') (c * evalMon env m), Int.add_assoc]

private theorem evalPoly_add (env : Nat → Int) :
    ∀ p q, evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q
  | [], q => by simp only [addPoly, evalPoly, Int.zero_add]
  | (m, c) :: rest, q => by
    simp only [addPoly, evalPoly]
    rw [evalPoly_insert, evalPoly_add env rest q, Int.add_assoc]

private theorem evalPoly_neg (env : Nat → Int) :
    ∀ p, evalPoly env (negPoly p) = -(evalPoly env p)
  | [] => by simp only [negPoly, evalPoly, Int.neg_zero]
  | (m, c) :: rest => by
    simp only [negPoly, evalPoly, Int.neg_mul, Int.neg_add]
    rw [evalPoly_neg env rest]

private theorem evalPoly_scaleTerm (env : Nat → Int) (m : List Nat) (c : Int) :
    ∀ q, evalPoly env (scaleTerm m c q) = (c * evalMon env m) * evalPoly env q
  | [] => by simp only [scaleTerm, evalPoly, Int.mul_zero]
  | (m', c') :: rest => by
    simp only [scaleTerm, evalPoly, Int.mul_add]
    rw [evalPoly_insert, evalPoly_scaleTerm env m c rest, evalMon_merge]
    have hterm : c * c' * (evalMon env m * evalMon env m') = c * evalMon env m * (c' * evalMon env m') := by
      rw [Int.mul_assoc c c', ← Int.mul_assoc c' (evalMon env m), Int.mul_comm c' (evalMon env m),
          Int.mul_assoc (evalMon env m), ← Int.mul_assoc c]
    rw [hterm]

private theorem evalPoly_mul (env : Nat → Int) :
    ∀ p q, evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q
  | [], q => by simp only [mulPoly, evalPoly, Int.zero_mul]
  | (m, c) :: rest, q => by
    simp only [mulPoly, evalPoly, Int.add_mul]
    rw [evalPoly_add, evalPoly_scaleTerm, evalPoly_mul env rest q]

private theorem evalPoly_norm (env : Nat → Int) : ∀ e : RExpr, evalPoly env (norm e) = evalExpr env e
  | .lit c => by
    unfold norm
    cases hc : intIsZero c with
    | false => simp only [evalPoly, evalMon, evalExpr, Int.mul_one, Int.add_zero]
    | true =>
      have hcz := intIsZero_eq_true c hc
      subst hcz
      simp only [evalPoly, evalExpr]
  | .var i => by simp only [norm, evalPoly, evalMon, evalExpr, Int.one_mul, Int.mul_one, Int.add_zero]
  | .add a b => by simp only [norm, evalExpr, evalPoly_add, evalPoly_norm]
  | .sub a b => by
    simp only [norm, evalExpr, evalPoly_add, evalPoly_neg, evalPoly_norm, Int.sub_eq_add_neg]
  | .neg a => by simp only [norm, evalExpr, evalPoly_neg, evalPoly_norm]
  | .mul a b => by simp only [norm, evalExpr, evalPoly_mul, evalPoly_norm]

private theorem poly_eq (env : Nat → Int) (e1 e2 : RExpr) (h : norm e1 = norm e2) :
    evalExpr env e1 = evalExpr env e2 := by
  rw [← evalPoly_norm env e1, ← evalPoly_norm env e2, h]

/- ================= Private Pure-Init Integer Order Helpers ================= -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hmul
    exact hmul

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases Int.lt_or_gt_of_ne hx with
  | inl hneg =>
    have hp : 0 < -x := Int.neg_pos_of_neg hneg
    have hm : 0 < (-x) * (-x) := Int.mul_pos hp hp
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hm
    exact hm
  | inr hpos => exact Int.mul_pos hpos hpos

private theorem int_lt_or_eq_of_le {a b : Int} (h : a ≤ b) : a < b ∨ a = b := by
  cases Decidable.em (a = b) with
  | inl heq => exact Or.inr heq
  | inr hne =>
    cases Int.lt_or_gt_of_ne hne with
    | inl hlt => exact Or.inl hlt
    | inr hgt => exact False.elim (Int.not_le_of_gt hgt h)

private theorem int_nonneg_of_pos_mul_nonneg {k x : Int} (hk : 0 < k) (hkx : 0 ≤ k * x) : 0 ≤ x := by
  cases Int.le_total 0 x with
  | inl h => exact h
  | inr hle =>
    cases int_lt_or_eq_of_le hle with
    | inr heq => exact Int.le_of_eq heq.symm
    | inl hneg =>
      have hpx : 0 < -x := Int.neg_pos_of_neg hneg
      have hm : 0 < k * (-x) := Int.mul_pos hk hpx
      rw [Int.mul_neg] at hm
      have hlt : k * x < 0 := Int.neg_pos.mp hm
      exact False.elim (Int.not_le_of_gt hlt hkx)

private theorem int_pos_of_pos_mul_pos {k x : Int} (hk : 0 < k) (hkx : 0 < k * x) : 0 < x := by
  cases Int.le_total x 0 with
  | inr hpos =>
    cases int_lt_or_eq_of_le hpos with
    | inl hlt => exact hlt
    | inr heq =>
      rw [← heq, Int.mul_zero] at hkx
      exact False.elim (Int.lt_irrefl 0 hkx)
  | inl hle =>
    have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos hle
    have hm : 0 ≤ k * (-x) := Int.mul_nonneg (Int.le_of_lt hk) hn
    rw [Int.mul_neg] at hm
    have hkx_le : k * x ≤ 0 := Int.neg_nonneg.mp hm
    exact False.elim (Int.not_le_of_gt hkx hkx_le)

private theorem int_sub_nonneg_iff {a b : Int} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := Int.add_le_add_right h b
    rw [Int.zero_add, Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_le_add_right h (-b)
    rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
    exact h1

private theorem int_sub_pos_iff {a b : Int} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := Int.add_lt_add_right h b
    rw [Int.zero_add, Int.sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := Int.add_lt_add_right h (-b)
    rw [Int.add_right_neg, ← Int.sub_eq_add_neg] at h1
    exact h1

private theorem int_le_of_mul_le_mul_pos {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  have hsub : 0 ≤ k * b - k * a := int_sub_nonneg_iff.mpr h
  rw [← Int.mul_sub] at hsub
  exact int_sub_nonneg_iff.mp (int_nonneg_of_pos_mul_nonneg hk hsub)

private theorem int_mul_le_mul_of_pos_left {k a b : Int} (hk : 0 < k) (h : a ≤ b) : k * a ≤ k * b := by
  have hsub : 0 ≤ b - a := int_sub_nonneg_iff.mpr h
  have hm : 0 ≤ k * (b - a) := Int.mul_nonneg (Int.le_of_lt hk) hsub
  rw [Int.mul_sub] at hm
  exact int_sub_nonneg_iff.mp hm

private theorem int_mul_le_mul_of_nonneg_left {k a b : Int} (hk : 0 ≤ k) (h : a ≤ b) : k * a ≤ k * b := by
  have hsub : 0 ≤ b - a := int_sub_nonneg_iff.mpr h
  have hm : 0 ≤ k * (b - a) := Int.mul_nonneg hk hsub
  rw [Int.mul_sub] at hm
  exact int_sub_nonneg_iff.mp hm

private theorem int_add_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := Int.add_le_add ha hb
  rw [Int.add_zero] at h
  exact h

private theorem int_add_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := Int.add_lt_add ha hb
  rw [Int.add_zero] at h
  exact h

/- ================= Section 1: 2D B-Plane Mahalanobis Exact Operators ================= -/

def det2 (a b c : Int) : Int := a * c - b * b

def quadAdj2 (a b c x y : Int) : Int :=
  c * x * x - 2 * b * x * y + a * y * y

def margin2 (a b c x y tau2 : Int) : Int :=
  tau2 * det2 a b c - quadAdj2 a b c x y

/-- Theorem 1: Exact 2x2 adjugate identity Sigma_B * adj(Sigma_B) = det(Sigma_B) * I_2. -/
theorem mahalanobis2_sigma_adj_identity (a b c : Int) :
    (a * c + b * (-b) = det2 a b c) ∧
    (a * (-b) + b * a = 0) ∧
    (b * c + c * (-b) = 0) ∧
    (b * (-b) + c * a = det2 a b c) := by
  let env : Nat → Int | 0 => a | 1 => b | _ => c
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact poly_eq env (va * vc + vb * (-vb)) (va * vc - vb * vb) rfl
  · exact poly_eq env (va * (-vb) + vb * va) 0 rfl
  · exact poly_eq env (vb * vc + vc * (-vb)) 0 rfl
  · exact poly_eq env (vb * (-vb) + vc * va) (va * vc - vb * vb) rfl

/-- Theorem 2: Exact 2D Sylvester / Lagrange sum-of-squares identity for r^T adj(Sigma_B) r. -/
theorem mahalanobis2_adjugate_lagrange_identity (a b c x y : Int) :
    a * quadAdj2 a b c x y = (a * y - b * x) * (a * y - b * x) + det2 a b c * (x * x) := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | 3 => x | _ => y
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
  let vx := RExpr.var 3; let vy := RExpr.var 4
  exact poly_eq env
    (va * (vc * vx * vx - 2 * vb * vx * vy + va * vy * vy))
    ((va * vy - vb * vx) * (va * vy - vb * vx) + (va * vc - vb * vb) * (vx * vx))
    rfl

/-- Theorem 3: Non-negativity of r^T adj(Sigma_B) r for every positive-definite 2x2 Sigma_B. -/
theorem mahalanobis2_quad_nonneg {a b c x y : Int}
    (ha : 0 < a) (hd : 0 < det2 a b c) :
    0 ≤ quadAdj2 a b c x y := by
  have hlag := mahalanobis2_adjugate_lagrange_identity a b c x y
  have h1 : 0 ≤ (a * y - b * x) * (a * y - b * x) := int_sq_nonneg (a * y - b * x)
  have h2 : 0 ≤ det2 a b c * (x * x) := Int.mul_nonneg (Int.le_of_lt hd) (int_sq_nonneg x)
  have hsum : 0 ≤ a * quadAdj2 a b c x y := by
    rw [hlag]
    exact int_add_nonneg_of_nonneg h1 h2
  exact int_nonneg_of_pos_mul_nonneg ha hsum

/-- Theorem 4: Division-free 2D Mahalanobis equivalence over rational thresholds tau^2 = tnum / tden. -/
theorem mahalanobis2_division_free_iff (a b c x y tnum tden : Int) :
    tden * quadAdj2 a b c x y ≤ tnum * det2 a b c ↔
    0 ≤ tnum * det2 a b c - tden * quadAdj2 a b c x y :=
  int_sub_nonneg_iff.symm

/-- Theorem 5: Invariance of the division-free Mahalanobis gate under any positive scale k > 0. -/
theorem mahalanobis2_pos_scale_iff {k : Int} (hk : 0 < k) (q d tnum tden : Int) :
    tden * (k * q) ≤ tnum * (k * d) ↔ tden * q ≤ tnum * d := by
  have hl : tden * (k * q) = k * (tden * q) := by
    rw [← Int.mul_assoc, Int.mul_comm tden k, Int.mul_assoc]
  have hr : tnum * (k * d) = k * (tnum * d) := by
    rw [← Int.mul_assoc, Int.mul_comm tnum k, Int.mul_assoc]
  rw [hl, hr]
  constructor
  · exact int_le_of_mul_le_mul_pos hk
  · exact int_mul_le_mul_of_pos_left hk

/-- Theorem 6: Zero miss vector r = (0, 0) always triggers ALERT for PD Sigma_B and tau^2 >= 0. -/
theorem mahalanobis2_zero_miss_alert {a b c tau2 : Int}
    (hd : 0 < det2 a b c) (ht : 0 ≤ tau2) :
    0 ≤ margin2 a b c 0 0 tau2 := by
  have hq : quadAdj2 a b c 0 0 = 0 := by
    unfold quadAdj2
    simp only [Int.mul_zero, Int.sub_zero, Int.add_zero]
  unfold margin2
  rw [hq, Int.sub_zero]
  exact Int.mul_nonneg ht (Int.le_of_lt hd)

/- ================= Section 2: 2D Dyadic Graded Diagonal Congruence ================= -/

/-- Theorem 7: Exact determinant scaling under 2D diagonal congruence D Sigma D. -/
theorem dyadic_congruence2_det (a b c d0 d1 : Int) :
    det2 (d0 * d0 * a) (d0 * d1 * b) (d1 * d1 * c) = (d0 * d1) * (d0 * d1) * det2 a b c := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | 3 => d0 | _ => d1
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
  let vd0 := RExpr.var 3; let vd1 := RExpr.var 4
  exact poly_eq env
    ((vd0 * vd0 * va) * (vd1 * vd1 * vc) - (vd0 * vd1 * vb) * (vd0 * vd1 * vb))
    ((vd0 * vd1) * (vd0 * vd1) * (va * vc - vb * vb))
    rfl

/-- Theorem 8: Exact adjugate quadratic-form scaling under 2D diagonal congruence (D Sigma D, D r). -/
theorem dyadic_congruence2_quad (a b c x y d0 d1 : Int) :
    quadAdj2 (d0 * d0 * a) (d0 * d1 * b) (d1 * d1 * c) (d0 * x) (d1 * y) =
    (d0 * d1) * (d0 * d1) * quadAdj2 a b c x y := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | 5 => d0 | _ => d1
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
  let vx := RExpr.var 3; let vy := RExpr.var 4; let vd0 := RExpr.var 5; let vd1 := RExpr.var 6
  exact poly_eq env
    ((vd1 * vd1 * vc) * (vd0 * vx) * (vd0 * vx) - 2 * (vd0 * vd1 * vb) * (vd0 * vx) * (vd1 * vy) +
      (vd0 * vd0 * va) * (vd1 * vy) * (vd1 * vy))
    ((vd0 * vd1) * (vd0 * vd1) * (vc * vx * vx - 2 * vb * vx * vy + va * vy * vy))
    rfl

/-- Theorem 9: Exact 2D Mahalanobis margin scaling under diagonal congruence. -/
theorem dyadic_congruence2_margin (a b c x y tau2 d0 d1 : Int) :
    margin2 (d0 * d0 * a) (d0 * d1 * b) (d1 * d1 * c) (d0 * x) (d1 * y) tau2 =
    (d0 * d1) * (d0 * d1) * margin2 a b c x y tau2 := by
  unfold margin2
  rw [dyadic_congruence2_det, dyadic_congruence2_quad, Int.mul_sub]
  rw [← Int.mul_assoc tau2, Int.mul_comm tau2 ((d0 * d1) * (d0 * d1)), Int.mul_assoc]

/-- Theorem 10: Positive-definiteness and Mahalanobis sign invariance under any nonzero diagonal D. -/
theorem dyadic_congruence2_pd_and_sign_invariant {a b c x y tau2 d0 d1 : Int}
    (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) :
    (0 < d0 * d0 * a ↔ 0 < a) ∧
    (0 < det2 (d0 * d0 * a) (d0 * d1 * b) (d1 * d1 * c) ↔ 0 < det2 a b c) ∧
    (0 ≤ margin2 (d0 * d0 * a) (d0 * d1 * b) (d1 * d1 * c) (d0 * x) (d1 * y) tau2 ↔
      0 ≤ margin2 a b c x y tau2) := by
  have hs0 : 0 < d0 * d0 := int_sq_pos_of_ne_zero hd0
  have hd01 : d0 * d1 ≠ 0 := by
    intro h
    cases Int.mul_eq_zero.mp h with
    | inl h0 => exact hd0 h0
    | inr h1 => exact hd1 h1
  have hs01 : 0 < (d0 * d1) * (d0 * d1) := int_sq_pos_of_ne_zero hd01
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · exact int_pos_of_pos_mul_pos hs0
    · intro ha; exact Int.mul_pos hs0 ha
  · rw [dyadic_congruence2_det]
    constructor
    · exact int_pos_of_pos_mul_pos hs01
    · intro hd; exact Int.mul_pos hs01 hd
  · rw [dyadic_congruence2_margin]
    constructor
    · exact int_nonneg_of_pos_mul_nonneg hs01
    · intro hm; exact Int.mul_nonneg (Int.le_of_lt hs01) hm

/- ================= Section 3: 2D O(2) Orthogonal & Swap Invariance ================= -/

private theorem mul3_expand_6 (x0 x1 x2 y0 y1 y2 : Int) :
    (x0 + x1 + x2) * (y0 + y1 + y2) =
    x0 * y0 + (x0 * y1 + x1 * y0) + (x0 * y2 + x2 * y0) +
    x1 * y1 + (x1 * y2 + x2 * y1) + x2 * y2 := by
  let env : Nat → Int | 0 => x0 | 1 => x1 | 2 => x2 | 3 => y0 | 4 => y1 | _ => y2
  let a0 := RExpr.var 0; let a1 := RExpr.var 1; let a2 := RExpr.var 2
  let b0 := RExpr.var 3; let b1 := RExpr.var 4; let b2 := RExpr.var 5
  exact poly_eq env
    ((a0 + a1 + a2) * (b0 + b1 + b2))
    (a0 * b0 + (a0 * b1 + a1 * b0) + (a0 * b2 + a2 * b0) +
     a1 * b1 + (a1 * b2 + a2 * b1) + a2 * b2) rfl

private theorem sub6_terms (u0 u1 u2 u3 u4 u5 v0 v1 v2 v3 v4 v5 : Int) :
    (u0 + u1 + u2 + u3 + u4 + u5) - (v0 + v1 + v2 + v3 + v4 + v5) =
    (u0 - v0) + (u1 - v1) + (u2 - v2) + (u3 - v3) + (u4 - v4) + (u5 - v5) := by
  have h2 : ∀ a b c d : Int, (a + b) - (c + d) = (a - c) + (b - d) := by
    intro a b c d
    let env : Nat → Int | 0 => a | 1 => b | 2 => c | _ => d
    exact poly_eq env ((RExpr.var 0 + RExpr.var 1) - (RExpr.var 2 + RExpr.var 3))
      ((RExpr.var 0 - RExpr.var 2) + (RExpr.var 1 - RExpr.var 3)) rfl
  rw [h2, h2, h2, h2, h2]

/-- Theorem 11: Exact determinant invariance under 2D rotation/reflection (cc^2 + ss^2 = 1). -/
theorem orthogonal2_det_invariant (a b c cc ss : Int) :
    let a' := cc * cc * a + 2 * cc * ss * b + ss * ss * c
    let b' := -(cc * ss) * a + (cc * cc - ss * ss) * b + cc * ss * c
    let c' := ss * ss * a - 2 * cc * ss * b + cc * cc * c
    det2 a' b' c' = (cc * cc + ss * ss) * (cc * cc + ss * ss) * det2 a b c := by
  let p := cc * cc
  let q := ss * ss
  let m := cc * ss
  have hm2 : m * m = p * q := by
    let env : Nat → Int | 0 => cc | _ => ss
    exact poly_eq env ((RExpr.var 0 * RExpr.var 1) * (RExpr.var 0 * RExpr.var 1))
      ((RExpr.var 0 * RExpr.var 0) * (RExpr.var 1 * RExpr.var 1)) rfl
  have ha' : cc * cc * a + 2 * cc * ss * b + ss * ss * c = p * a + 2 * m * b + q * c := by
    change cc * cc * a + 2 * cc * ss * b + ss * ss * c = cc * cc * a + 2 * (cc * ss) * b + ss * ss * c
    rw [Int.mul_assoc 2 cc ss]
  have hc' : ss * ss * a - 2 * cc * ss * b + cc * cc * c = q * a + (-(2 * m * b)) + p * c := by
    let env : Nat → Int | 0 => q * a | 1 => 2 * m * b | _ => p * c
    have h2m : 2 * cc * ss * b = 2 * m * b := by
      change 2 * cc * ss * b = 2 * (cc * ss) * b
      rw [Int.mul_assoc 2 cc ss]
    rw [h2m]
    exact poly_eq env (RExpr.var 0 - RExpr.var 1 + RExpr.var 2) (RExpr.var 0 + -(RExpr.var 1) + RExpr.var 2) rfl
  dsimp only
  unfold det2
  rw [ha', hc']
  change (p * a + 2 * m * b + q * c) * (q * a + -(2 * m * b) + p * c) -
         (-(m) * a + (p - q) * b + m * c) * (-(m) * a + (p - q) * b + m * c) =
         (p + q) * (p + q) * (a * c - b * b)
  rw [mul3_expand_6, mul3_expand_6, sub6_terms]
  have ht0 : (p * a) * (q * a) - (-m * a) * (-m * a) = 0 := by
    have h1 : (p * a) * (q * a) - (-m * a) * (-m * a) = (p * q - m * m) * (a * a) := by
      let env : Nat → Int | 0 => p | 1 => q | 2 => m | _ => a
      exact poly_eq env
        ((RExpr.var 0 * RExpr.var 3) * (RExpr.var 1 * RExpr.var 3) -
         (-RExpr.var 2 * RExpr.var 3) * (-RExpr.var 2 * RExpr.var 3))
        ((RExpr.var 0 * RExpr.var 1 - RExpr.var 2 * RExpr.var 2) * (RExpr.var 3 * RExpr.var 3)) rfl
    rw [h1, hm2, Int.sub_self, Int.zero_mul]
  have ht1 : ((p * a) * -(2 * m * b) + (2 * m * b) * (q * a)) -
             ((-m * a) * ((p - q) * b) + ((p - q) * b) * (-m * a)) = 0 := by
    let env : Nat → Int | 0 => p | 1 => q | 2 => m | 3 => a | _ => b
    let vp := RExpr.var 0; let vq := RExpr.var 1; let vm := RExpr.var 2
    let va := RExpr.var 3; let vb := RExpr.var 4
    exact poly_eq env
      (((vp * va) * -(2 * vm * vb) + (2 * vm * vb) * (vq * va)) -
       ((-vm * va) * ((vp - vq) * vb) + ((vp - vq) * vb) * (-vm * va)))
      (RExpr.lit 0) rfl
  have ht2 : ((p * a) * (p * c) + (q * c) * (q * a)) -
             ((-m * a) * (m * c) + (m * c) * (-m * a)) = (p + q) * (p + q) * (a * c) := by
    have h1 : ((p * a) * (p * c) + (q * c) * (q * a)) -
              ((-m * a) * (m * c) + (m * c) * (-m * a)) =
              (p * p + q * q + 2 * (m * m)) * (a * c) := by
      let env : Nat → Int | 0 => p | 1 => q | 2 => m | 3 => a | _ => c
      let vp := RExpr.var 0; let vq := RExpr.var 1; let vm := RExpr.var 2
      let va := RExpr.var 3; let vc := RExpr.var 4
      exact poly_eq env
        (((vp * va) * (vp * vc) + (vq * vc) * (vq * va)) -
         ((-vm * va) * (vm * vc) + (vm * vc) * (-vm * va)))
        ((vp * vp + vq * vq + 2 * (vm * vm)) * (va * vc)) rfl
    rw [h1, hm2]
    have h2 : p * p + q * q + 2 * (p * q) = (p + q) * (p + q) := by
      let env : Nat → Int | 0 => p | _ => q
      exact poly_eq env
        (RExpr.var 0 * RExpr.var 0 + RExpr.var 1 * RExpr.var 1 + 2 * (RExpr.var 0 * RExpr.var 1))
        ((RExpr.var 0 + RExpr.var 1) * (RExpr.var 0 + RExpr.var 1)) rfl
    rw [h2]
  have ht3 : (2 * m * b) * -(2 * m * b) - ((p - q) * b) * ((p - q) * b) =
             -((p + q) * (p + q) * (b * b)) := by
    have h1 : (2 * m * b) * -(2 * m * b) - ((p - q) * b) * ((p - q) * b) =
              -((4 * (m * m) + (p - q) * (p - q)) * (b * b)) := by
      let env : Nat → Int | 0 => p | 1 => q | 2 => m | _ => b
      let vp := RExpr.var 0; let vq := RExpr.var 1; let vm := RExpr.var 2; let vb := RExpr.var 3
      exact poly_eq env
        ((2 * vm * vb) * -(2 * vm * vb) - ((vp - vq) * vb) * ((vp - vq) * vb))
        (-((4 * (vm * vm) + (vp - vq) * (vp - vq)) * (vb * vb))) rfl
    rw [h1, hm2]
    have h2 : 4 * (p * q) + (p - q) * (p - q) = (p + q) * (p + q) := by
      let env : Nat → Int | 0 => p | _ => q
      exact poly_eq env
        (4 * (RExpr.var 0 * RExpr.var 1) + (RExpr.var 0 - RExpr.var 1) * (RExpr.var 0 - RExpr.var 1))
        ((RExpr.var 0 + RExpr.var 1) * (RExpr.var 0 + RExpr.var 1)) rfl
    rw [h2]
  have ht4 : ((2 * m * b) * (p * c) + (q * c) * -(2 * m * b)) -
             (((p - q) * b) * (m * c) + (m * c) * ((p - q) * b)) = 0 := by
    let env : Nat → Int | 0 => p | 1 => q | 2 => m | 3 => b | _ => c
    let vp := RExpr.var 0; let vq := RExpr.var 1; let vm := RExpr.var 2
    let vb := RExpr.var 3; let vc := RExpr.var 4
    exact poly_eq env
      (((2 * vm * vb) * (vp * vc) + (vq * vc) * -(2 * vm * vb)) -
       (((vp - vq) * vb) * (vm * vc) + (vm * vc) * ((vp - vq) * vb)))
      (RExpr.lit 0) rfl
  have ht5 : (q * c) * (p * c) - (m * c) * (m * c) = 0 := by
    have h1 : (q * c) * (p * c) - (m * c) * (m * c) = (p * q - m * m) * (c * c) := by
      let env : Nat → Int | 0 => p | 1 => q | 2 => m | _ => c
      exact poly_eq env
        ((RExpr.var 1 * RExpr.var 3) * (RExpr.var 0 * RExpr.var 3) -
         (RExpr.var 2 * RExpr.var 3) * (RExpr.var 2 * RExpr.var 3))
        ((RExpr.var 0 * RExpr.var 1 - RExpr.var 2 * RExpr.var 2) * (RExpr.var 3 * RExpr.var 3)) rfl
    rw [h1, hm2, Int.sub_self, Int.zero_mul]
  rw [ht0, ht1, ht2, ht3, ht4, ht5]
  let k := (p + q) * (p + q)
  let env : Nat → Int | 0 => k | 1 => a * c | _ => b * b
  exact poly_eq env
    (0 + 0 + RExpr.var 0 * RExpr.var 1 + -(RExpr.var 0 * RExpr.var 2) + 0 + 0)
    (RExpr.var 0 * (RExpr.var 1 - RExpr.var 2)) rfl

private theorem lin3_abc_combine (a0 b0 c0 a1 b1 c1 a2 b2 c2 r0 r1 r2 a b c : Int) :
    (a0 * a + b0 * b + c0 * c) * r0 + (a1 * a + b1 * b + c1 * c) * r1 + (a2 * a + b2 * b + c2 * c) * r2 =
    (a0 * r0 + a1 * r1 + a2 * r2) * a + (b0 * r0 + b1 * r1 + b2 * r2) * b + (c0 * r0 + c1 * r1 + c2 * r2) * c := by
  have hd : ∀ u v w r : Int, (u * a + v * b + w * c) * r = (u * r) * a + (v * r) * b + (w * r) * c := by
    intro u v w r
    let env : Nat → Int | 0 => u | 1 => v | 2 => w | 3 => r | 4 => a | 5 => b | _ => c
    exact poly_eq env
      ((RExpr.var 0 * RExpr.var 4 + RExpr.var 1 * RExpr.var 5 + RExpr.var 2 * RExpr.var 6) * RExpr.var 3)
      ((RExpr.var 0 * RExpr.var 3) * RExpr.var 4 + (RExpr.var 1 * RExpr.var 3) * RExpr.var 5 +
       (RExpr.var 2 * RExpr.var 3) * RExpr.var 6) rfl
  have hgrp : ∀ u0 v0 w0 u1 v1 w1 u2 v2 w2 : Int,
      (u0 + v0 + w0) + (u1 + v1 + w1) + (u2 + v2 + w2) =
      (u0 + u1 + u2) + (v0 + v1 + v2) + (w0 + w1 + w2) := by
    intro u0 v0 w0 u1 v1 w1 u2 v2 w2
    let env : Nat → Int
      | 0 => u0 | 1 => v0 | 2 => w0 | 3 => u1 | 4 => v1 | 5 => w1 | 6 => u2 | 7 => v2 | _ => w2
    exact poly_eq env
      ((RExpr.var 0 + RExpr.var 1 + RExpr.var 2) + (RExpr.var 3 + RExpr.var 4 + RExpr.var 5) +
       (RExpr.var 6 + RExpr.var 7 + RExpr.var 8))
      ((RExpr.var 0 + RExpr.var 3 + RExpr.var 6) + (RExpr.var 1 + RExpr.var 4 + RExpr.var 7) +
       (RExpr.var 2 + RExpr.var 5 + RExpr.var 8)) rfl
  have hfac : ∀ u v w t : Int, u * t + v * t + w * t = (u + v + w) * t := by
    intro u v w t
    let env : Nat → Int | 0 => u | 1 => v | 2 => w | _ => t
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 3 + RExpr.var 1 * RExpr.var 3 + RExpr.var 2 * RExpr.var 3)
      ((RExpr.var 0 + RExpr.var 1 + RExpr.var 2) * RExpr.var 3) rfl
  rw [hd, hd, hd, hgrp, hfac, hfac, hfac]

private theorem ortho2_coeff_xx (a b c p q m : Int) (hm2 : m * m = p * q) :
    let a' := p * a + 2 * m * b + q * c
    let b' := -m * a + (p - q) * b + m * c
    let c' := q * a - 2 * m * b + p * c
    c' * p + 2 * b' * m + a' * q = (p + q) * (p + q) * c := by
  dsimp only
  have hc_eq : q * a - 2 * m * b + p * c = q * a + (-(2 * m)) * b + p * c := by
    let env : Nat → Int | 0 => q * a | 1 => m | 2 => b | _ => p * c
    exact poly_eq env (RExpr.var 0 - 2 * RExpr.var 1 * RExpr.var 2 + RExpr.var 3)
      (RExpr.var 0 + (-(2 * RExpr.var 1)) * RExpr.var 2 + RExpr.var 3) rfl
  have h2b : 2 * (-m * a + (p - q) * b + m * c) * m = (-m * a + (p - q) * b + m * c) * (2 * m) := by
    let env : Nat → Int | 0 => -m * a + (p - q) * b + m * c | _ => m
    exact poly_eq env (2 * RExpr.var 0 * RExpr.var 1) (RExpr.var 0 * (2 * RExpr.var 1)) rfl
  rw [hc_eq, h2b, lin3_abc_combine]
  have hca : q * p + -m * (2 * m) + p * q = 0 := by
    have h1 : q * p + -m * (2 * m) + p * q = 2 * (p * q - m * m) := by
      let env : Nat → Int | 0 => p | 1 => q | _ => m
      exact poly_eq env (RExpr.var 1 * RExpr.var 0 + -RExpr.var 2 * (2 * RExpr.var 2) + RExpr.var 0 * RExpr.var 1)
        (2 * (RExpr.var 0 * RExpr.var 1 - RExpr.var 2 * RExpr.var 2)) rfl
    rw [h1, hm2, Int.sub_self, Int.mul_zero]
  have hcb : -(2 * m) * p + (p - q) * (2 * m) + 2 * m * q = 0 := by
    let env : Nat → Int | 0 => p | 1 => q | _ => m
    exact poly_eq env
      (-(2 * RExpr.var 2) * RExpr.var 0 + (RExpr.var 0 - RExpr.var 1) * (2 * RExpr.var 2) + 2 * RExpr.var 2 * RExpr.var 1)
      (RExpr.lit 0) rfl
  have hcc : p * p + m * (2 * m) + q * q = (p + q) * (p + q) := by
    have h1 : p * p + m * (2 * m) + q * q = p * p + q * q + 2 * (m * m) := by
      let env : Nat → Int | 0 => p | 1 => q | _ => m
      exact poly_eq env (RExpr.var 0 * RExpr.var 0 + RExpr.var 2 * (2 * RExpr.var 2) + RExpr.var 1 * RExpr.var 1)
        (RExpr.var 0 * RExpr.var 0 + RExpr.var 1 * RExpr.var 1 + 2 * (RExpr.var 2 * RExpr.var 2)) rfl
    rw [h1, hm2]
    let env : Nat → Int | 0 => p | _ => q
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 0 + RExpr.var 1 * RExpr.var 1 + 2 * (RExpr.var 0 * RExpr.var 1))
      ((RExpr.var 0 + RExpr.var 1) * (RExpr.var 0 + RExpr.var 1)) rfl
  rw [hca, hcb, hcc]
  simp only [Int.zero_mul, Int.zero_add]

private theorem ortho2_coeff_xy (a b c p q m : Int) (hm2 : m * m = p * q) :
    let a' := p * a + 2 * m * b + q * c
    let b' := -m * a + (p - q) * b + m * c
    let c' := q * a - 2 * m * b + p * c
    2 * c' * m - 2 * b' * (p - q) - 2 * a' * m = -(2 * ((p + q) * (p + q) * b)) := by
  dsimp only
  have hrew : ∀ x y z : Int, 2 * x * m - 2 * y * (p - q) - 2 * z * m =
      x * (2 * m) + y * (-(2 * (p - q))) + z * (-(2 * m)) := by
    intro x y z
    let env : Nat → Int | 0 => x | 1 => y | 2 => z | 3 => m | _ => p - q
    exact poly_eq env
      (2 * RExpr.var 0 * RExpr.var 3 - 2 * RExpr.var 1 * RExpr.var 4 - 2 * RExpr.var 2 * RExpr.var 3)
      (RExpr.var 0 * (2 * RExpr.var 3) + RExpr.var 1 * (-(2 * RExpr.var 4)) + RExpr.var 2 * (-(2 * RExpr.var 3))) rfl
  have hc_eq : q * a - 2 * m * b + p * c = q * a + (-(2 * m)) * b + p * c := by
    let env : Nat → Int | 0 => q * a | 1 => m | 2 => b | _ => p * c
    exact poly_eq env (RExpr.var 0 - 2 * RExpr.var 1 * RExpr.var 2 + RExpr.var 3)
      (RExpr.var 0 + (-(2 * RExpr.var 1)) * RExpr.var 2 + RExpr.var 3) rfl
  rw [hrew, hc_eq, lin3_abc_combine]
  have hca : q * (2 * m) + -m * -(2 * (p - q)) + p * -(2 * m) = 0 := by
    let env : Nat → Int | 0 => p | 1 => q | _ => m
    exact poly_eq env
      (RExpr.var 1 * (2 * RExpr.var 2) + -RExpr.var 2 * -(2 * (RExpr.var 0 - RExpr.var 1)) + RExpr.var 0 * -(2 * RExpr.var 2))
      (RExpr.lit 0) rfl
  have hcb : -(2 * m) * (2 * m) + (p - q) * -(2 * (p - q)) + 2 * m * -(2 * m) = -(2 * ((p + q) * (p + q))) := by
    have h1 : -(2 * m) * (2 * m) + (p - q) * -(2 * (p - q)) + 2 * m * -(2 * m) =
        -(2 * (4 * (m * m) + (p - q) * (p - q))) := by
      let env : Nat → Int | 0 => p | 1 => q | _ => m
      let vp := RExpr.var 0; let vq := RExpr.var 1; let vm := RExpr.var 2
      exact poly_eq env
        (-(2 * vm) * (2 * vm) + (vp - vq) * -(2 * (vp - vq)) + 2 * vm * -(2 * vm))
        (-(2 * (4 * (vm * vm) + (vp - vq) * (vp - vq)))) rfl
    rw [h1, hm2]
    have h2 : 4 * (p * q) + (p - q) * (p - q) = (p + q) * (p + q) := by
      let env : Nat → Int | 0 => p | _ => q
      exact poly_eq env
        (4 * (RExpr.var 0 * RExpr.var 1) + (RExpr.var 0 - RExpr.var 1) * (RExpr.var 0 - RExpr.var 1))
        ((RExpr.var 0 + RExpr.var 1) * (RExpr.var 0 + RExpr.var 1)) rfl
    rw [h2]
  have hcc : p * (2 * m) + m * -(2 * (p - q)) + q * -(2 * m) = 0 := by
    let env : Nat → Int | 0 => p | 1 => q | _ => m
    exact poly_eq env
      (RExpr.var 0 * (2 * RExpr.var 2) + RExpr.var 2 * -(2 * (RExpr.var 0 - RExpr.var 1)) + RExpr.var 1 * -(2 * RExpr.var 2))
      (RExpr.lit 0) rfl
  rw [hca, hcb, hcc]
  simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
  let env : Nat → Int | 0 => (p + q) * (p + q) | _ => b
  exact poly_eq env
    (-(2 * RExpr.var 0) * RExpr.var 1)
    (-(2 * (RExpr.var 0 * RExpr.var 1))) rfl

private theorem ortho2_coeff_yy (a b c p q m : Int) (hm2 : m * m = p * q) :
    let a' := p * a + 2 * m * b + q * c
    let b' := -m * a + (p - q) * b + m * c
    let c' := q * a - 2 * m * b + p * c
    c' * q - 2 * b' * m + a' * p = (p + q) * (p + q) * a := by
  dsimp only
  have hrew : ∀ x y z : Int, x * q - 2 * y * m + z * p =
      x * q + y * (-(2 * m)) + z * p := by
    intro x y z
    let env : Nat → Int | 0 => x * q | 1 => y | 2 => m | _ => z * p
    exact poly_eq env (RExpr.var 0 - 2 * RExpr.var 1 * RExpr.var 2 + RExpr.var 3)
      (RExpr.var 0 + RExpr.var 1 * (-(2 * RExpr.var 2)) + RExpr.var 3) rfl
  have hc_eq : q * a - 2 * m * b + p * c = q * a + (-(2 * m)) * b + p * c := by
    let env : Nat → Int | 0 => q * a | 1 => m | 2 => b | _ => p * c
    exact poly_eq env (RExpr.var 0 - 2 * RExpr.var 1 * RExpr.var 2 + RExpr.var 3)
      (RExpr.var 0 + (-(2 * RExpr.var 1)) * RExpr.var 2 + RExpr.var 3) rfl
  rw [hrew, hc_eq, lin3_abc_combine]
  have hca : q * q + -m * -(2 * m) + p * p = (p + q) * (p + q) := by
    have h1 : q * q + -m * -(2 * m) + p * p = p * p + q * q + 2 * (m * m) := by
      let env : Nat → Int | 0 => p | 1 => q | _ => m
      exact poly_eq env (RExpr.var 1 * RExpr.var 1 + -RExpr.var 2 * -(2 * RExpr.var 2) + RExpr.var 0 * RExpr.var 0)
        (RExpr.var 0 * RExpr.var 0 + RExpr.var 1 * RExpr.var 1 + 2 * (RExpr.var 2 * RExpr.var 2)) rfl
    rw [h1, hm2]
    let env : Nat → Int | 0 => p | _ => q
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 0 + RExpr.var 1 * RExpr.var 1 + 2 * (RExpr.var 0 * RExpr.var 1))
      ((RExpr.var 0 + RExpr.var 1) * (RExpr.var 0 + RExpr.var 1)) rfl
  have hcb : -(2 * m) * q + (p - q) * -(2 * m) + 2 * m * p = 0 := by
    let env : Nat → Int | 0 => p | 1 => q | _ => m
    exact poly_eq env
      (-(2 * RExpr.var 2) * RExpr.var 1 + (RExpr.var 0 - RExpr.var 1) * -(2 * RExpr.var 2) + 2 * RExpr.var 2 * RExpr.var 0)
      (RExpr.lit 0) rfl
  have hcc : p * q + m * -(2 * m) + q * p = 0 := by
    have h1 : p * q + m * -(2 * m) + q * p = 2 * (p * q - m * m) := by
      let env : Nat → Int | 0 => p | 1 => q | _ => m
      exact poly_eq env (RExpr.var 0 * RExpr.var 1 + RExpr.var 2 * -(2 * RExpr.var 2) + RExpr.var 1 * RExpr.var 0)
        (2 * (RExpr.var 0 * RExpr.var 1 - RExpr.var 2 * RExpr.var 2)) rfl
    rw [h1, hm2, Int.sub_self, Int.mul_zero]
  rw [hca, hcb, hcc]
  simp only [Int.zero_mul, Int.add_zero]

private theorem ortho2_quad_expand (a' b' c' x y cc ss : Int) :
    let p := cc * cc
    let q := ss * ss
    let m := cc * ss
    quadAdj2 a' b' c' (cc * x + ss * y) (-ss * x + cc * y) =
      (c' * p + 2 * b' * m + a' * q) * (x * x) +
      (2 * c' * m - 2 * b' * (p - q) - 2 * a' * m) * (x * y) +
      (c' * q - 2 * b' * m + a' * p) * (y * y) := by
  let p := cc * cc
  let q := ss * ss
  let m := cc * ss
  let x' := cc * x + ss * y
  let y' := -ss * x + cc * y
  have hex2 : x' * x' = p * (x * x) + 2 * m * (x * y) + q * (y * y) := by
    let env : Nat → Int | 0 => cc | 1 => ss | 2 => x | _ => y
    let vc := RExpr.var 0; let vs := RExpr.var 1; let vx := RExpr.var 2; let vy := RExpr.var 3
    exact poly_eq env ((vc * vx + vs * vy) * (vc * vx + vs * vy))
      ((vc * vc) * (vx * vx) + 2 * (vc * vs) * (vx * vy) + (vs * vs) * (vy * vy)) rfl
  have hexy : x' * y' = -m * (x * x) + (p - q) * (x * y) + m * (y * y) := by
    let env : Nat → Int | 0 => cc | 1 => ss | 2 => x | _ => y
    let vc := RExpr.var 0; let vs := RExpr.var 1; let vx := RExpr.var 2; let vy := RExpr.var 3
    exact poly_eq env ((vc * vx + vs * vy) * (-vs * vx + vc * vy))
      (-(vc * vs) * (vx * vx) + (vc * vc - vs * vs) * (vx * vy) + (vc * vs) * (vy * vy)) rfl
  have hey2 : y' * y' = q * (x * x) - 2 * m * (x * y) + p * (y * y) := by
    let env : Nat → Int | 0 => cc | 1 => ss | 2 => x | _ => y
    let vc := RExpr.var 0; let vs := RExpr.var 1; let vx := RExpr.var 2; let vy := RExpr.var 3
    exact poly_eq env ((-vs * vx + vc * vy) * (-vs * vx + vc * vy))
      ((vs * vs) * (vx * vx) - 2 * (vc * vs) * (vx * vy) + (vc * vc) * (vy * vy)) rfl
  have hqassoc : quadAdj2 a' b' c' x' y' = c' * (x' * x') - 2 * b' * (x' * y') + a' * (y' * y') := by
    let env : Nat → Int | 0 => a' | 1 => b' | 2 => c' | 3 => x' | _ => y'
    let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
    let vx := RExpr.var 3; let vy := RExpr.var 4
    exact poly_eq env (vc * vx * vx - 2 * vb * vx * vy + va * vy * vy)
      (vc * (vx * vx) - 2 * vb * (vx * vy) + va * (vy * vy)) rfl
  have hdist1 : c' * (p * (x * x) + 2 * m * (x * y) + q * (y * y)) =
      (c' * p) * (x * x) + (2 * c' * m) * (x * y) + (c' * q) * (y * y) := by
    let env : Nat → Int | 0 => c' | 1 => p | 2 => m | 3 => q | 4 => x * x | 5 => x * y | _ => y * y
    let vc := RExpr.var 0; let vp := RExpr.var 1; let vm := RExpr.var 2; let vq := RExpr.var 3
    let xx := RExpr.var 4; let xy := RExpr.var 5; let yy := RExpr.var 6
    exact poly_eq env (vc * (vp * xx + 2 * vm * xy + vq * yy))
      ((vc * vp) * xx + (2 * vc * vm) * xy + (vc * vq) * yy) rfl
  have hdist2 : 2 * b' * (-m * (x * x) + (p - q) * (x * y) + m * (y * y)) =
      (-(2 * b' * m)) * (x * x) + (2 * b' * (p - q)) * (x * y) + (2 * b' * m) * (y * y) := by
    let env : Nat → Int | 0 => b' | 1 => m | 2 => p - q | 3 => x * x | 4 => x * y | _ => y * y
    let vb := RExpr.var 0; let vm := RExpr.var 1; let vpq := RExpr.var 2
    let xx := RExpr.var 3; let xy := RExpr.var 4; let yy := RExpr.var 5
    exact poly_eq env (2 * vb * (-vm * xx + vpq * xy + vm * yy))
      ((-(2 * vb * vm)) * xx + (2 * vb * vpq) * xy + (2 * vb * vm) * yy) rfl
  have hdist3 : a' * (q * (x * x) - 2 * m * (x * y) + p * (y * y)) =
      (a' * q) * (x * x) + (-(2 * a' * m)) * (x * y) + (a' * p) * (y * y) := by
    let env : Nat → Int | 0 => a' | 1 => q | 2 => m | 3 => p | 4 => x * x | 5 => x * y | _ => y * y
    let va := RExpr.var 0; let vq := RExpr.var 1; let vm := RExpr.var 2; let vp := RExpr.var 3
    let xx := RExpr.var 4; let xy := RExpr.var 5; let yy := RExpr.var 6
    exact poly_eq env (va * (vq * xx - 2 * vm * xy + vp * yy))
      ((va * vq) * xx + (-(2 * va * vm)) * xy + (va * vp) * yy) rfl
  have hsub3 : ∀ u0 v0 w0 u1 v1 w1 : Int,
      (u0 + v0 + w0) - (u1 + v1 + w1) = (u0 - u1) + (v0 - v1) + (w0 - w1) := by
    intro u0 v0 w0 u1 v1 w1
    let env : Nat → Int | 0 => u0 | 1 => v0 | 2 => w0 | 3 => u1 | 4 => v1 | _ => w1
    exact poly_eq env
      ((RExpr.var 0 + RExpr.var 1 + RExpr.var 2) - (RExpr.var 3 + RExpr.var 4 + RExpr.var 5))
      ((RExpr.var 0 - RExpr.var 3) + (RExpr.var 1 - RExpr.var 4) + (RExpr.var 2 - RExpr.var 5)) rfl
  have hadd3 : ∀ u0 v0 w0 u1 v1 w1 : Int,
      (u0 + v0 + w0) + (u1 + v1 + w1) = (u0 + u1) + (v0 + v1) + (w0 + w1) := by
    intro u0 v0 w0 u1 v1 w1
    let env : Nat → Int | 0 => u0 | 1 => v0 | 2 => w0 | 3 => u1 | 4 => v1 | _ => w1
    exact poly_eq env
      ((RExpr.var 0 + RExpr.var 1 + RExpr.var 2) + (RExpr.var 3 + RExpr.var 4 + RExpr.var 5))
      ((RExpr.var 0 + RExpr.var 3) + (RExpr.var 1 + RExpr.var 4) + (RExpr.var 2 + RExpr.var 5)) rfl
  have hfac : ∀ u v w t : Int, u * t - v * t + w * t = (u - v + w) * t := by
    intro u v w t
    let env : Nat → Int | 0 => u | 1 => v | 2 => w | _ => t
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 3 - RExpr.var 1 * RExpr.var 3 + RExpr.var 2 * RExpr.var 3)
      ((RExpr.var 0 - RExpr.var 1 + RExpr.var 2) * RExpr.var 3) rfl
  change quadAdj2 a' b' c' x' y' =
    (c' * p + 2 * b' * m + a' * q) * (x * x) +
    (2 * c' * m - 2 * b' * (p - q) - 2 * a' * m) * (x * y) +
    (c' * q - 2 * b' * m + a' * p) * (y * y)
  rw [hqassoc, hex2, hexy, hey2, hdist1, hdist2, hdist3, hsub3, hadd3, hfac, hfac, hfac]
  have hc1 : c' * p - -(2 * b' * m) + a' * q = c' * p + 2 * b' * m + a' * q := by
    let env : Nat → Int | 0 => c' * p | 1 => 2 * b' * m | _ => a' * q
    exact poly_eq env (RExpr.var 0 - -RExpr.var 1 + RExpr.var 2)
      (RExpr.var 0 + RExpr.var 1 + RExpr.var 2) rfl
  have hc2 : 2 * c' * m - 2 * b' * (p - q) + -(2 * a' * m) =
      2 * c' * m - 2 * b' * (p - q) - 2 * a' * m := by
    let env : Nat → Int | 0 => 2 * c' * m | 1 => 2 * b' * (p - q) | _ => 2 * a' * m
    exact poly_eq env (RExpr.var 0 - RExpr.var 1 + -RExpr.var 2)
      (RExpr.var 0 - RExpr.var 1 - RExpr.var 2) rfl
  rw [hc1, hc2]

/-- Theorem 12: Exact 2D adjugate quadratic-form invariance under 2D rotation (Q Sigma Q^T, Q r). -/
theorem orthogonal2_quad_invariant (a b c x y cc ss : Int) :
    let a' := cc * cc * a + 2 * cc * ss * b + ss * ss * c
    let b' := -(cc * ss) * a + (cc * cc - ss * ss) * b + cc * ss * c
    let c' := ss * ss * a - 2 * cc * ss * b + cc * cc * c
    let x' := cc * x + ss * y
    let y' := -ss * x + cc * y
    quadAdj2 a' b' c' x' y' = (cc * cc + ss * ss) * (cc * cc + ss * ss) * quadAdj2 a b c x y := by
  let p := cc * cc
  let q := ss * ss
  let m := cc * ss
  have hm2 : m * m = p * q := by
    let env : Nat → Int | 0 => cc | _ => ss
    exact poly_eq env ((RExpr.var 0 * RExpr.var 1) * (RExpr.var 0 * RExpr.var 1))
      ((RExpr.var 0 * RExpr.var 0) * (RExpr.var 1 * RExpr.var 1)) rfl
  let a' := p * a + 2 * m * b + q * c
  let b' := -m * a + (p - q) * b + m * c
  let c' := q * a - 2 * m * b + p * c
  have ha'eq : cc * cc * a + 2 * cc * ss * b + ss * ss * c = a' := by
    change cc * cc * a + 2 * cc * ss * b + ss * ss * c = cc * cc * a + 2 * (cc * ss) * b + ss * ss * c
    rw [Int.mul_assoc 2 cc ss]
  have hc'eq : ss * ss * a - 2 * cc * ss * b + cc * cc * c = c' := by
    change ss * ss * a - 2 * cc * ss * b + cc * cc * c = ss * ss * a - 2 * (cc * ss) * b + cc * cc * c
    rw [Int.mul_assoc 2 cc ss]
  dsimp only
  rw [ha'eq, hc'eq]
  change quadAdj2 a' b' c' (cc * x + ss * y) (-ss * x + cc * y) = (p + q) * (p + q) * quadAdj2 a b c x y
  rw [ortho2_quad_expand a' b' c' x y cc ss]
  rw [ortho2_coeff_xx a b c p q m hm2, ortho2_coeff_xy a b c p q m hm2, ortho2_coeff_yy a b c p q m hm2]
  let k := (p + q) * (p + q)
  let envF : Nat → Int | 0 => k | 1 => a | 2 => b | 3 => c | 4 => x | _ => y
  let vk := RExpr.var 0; let fa := RExpr.var 1; let fb := RExpr.var 2
  let fc := RExpr.var 3; let fx := RExpr.var 4; let fy := RExpr.var 5
  exact poly_eq envF
    (vk * fc * (fx * fx) + -(2 * (vk * fb)) * (fx * fy) + vk * fa * (fy * fy))
    (vk * (fc * fx * fx - 2 * fb * fx * fy + fa * fy * fy))
    rfl

/-- Theorem 13: Exact 2D coordinate-swap (x <-> y, a <-> c) invariance of det2, quadAdj2, margin2. -/
theorem swap2_margin_invariant (a b c x y tau2 : Int) :
    det2 c b a = det2 a b c ∧
    quadAdj2 c b a y x = quadAdj2 a b c x y ∧
    margin2 c b a y x tau2 = margin2 a b c x y tau2 := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | 3 => x | 4 => y | _ => tau2
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
  let vx := RExpr.var 3; let vy := RExpr.var 4; let vt := RExpr.var 5
  refine ⟨?_, ?_, ?_⟩
  · exact poly_eq env (vc * va - vb * vb) (va * vc - vb * vb) rfl
  · exact poly_eq env
      (va * vy * vy - 2 * vb * vy * vx + vc * vx * vx)
      (vc * vx * vx - 2 * vb * vx * vy + va * vy * vy)
      rfl
  · exact poly_eq env
      (vt * (vc * va - vb * vb) - (va * vy * vy - 2 * vb * vy * vx + vc * vx * vx))
      (vt * (va * vc - vb * vb) - (vc * vx * vx - 2 * vb * vx * vy + va * vy * vy))
      rfl

/- ================= Section 4: Equivariant Dekker det2x2 & Wilkinson-Tube Guard ================= -/

def det2x2 (a b c d : Int) : Int := a * d - b * c

/-- Theorem 14: Exact row-swap antisymmetry of 2x2 determinant. -/
theorem dekker_det2x2_row_antisymmetric (a b c d : Int) :
    det2x2 c d a b = -(det2x2 a b c d) := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | _ => d
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2; let vd := RExpr.var 3
  exact poly_eq env (vc * vb - vd * va) (-(va * vd - vb * vc)) rfl

/-- Theorem 15: Exact column-swap antisymmetry of 2x2 determinant. -/
theorem dekker_det2x2_col_antisymmetric (a b c d : Int) :
    det2x2 b a d c = -(det2x2 a b c d) := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | _ => d
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2; let vd := RExpr.var 3
  exact poly_eq env (vb * vc - va * vd) (-(va * vd - vb * vc)) rfl

/-- Theorem 16: Exact transpose invariance of 2x2 determinant. -/
theorem dekker_det2x2_transpose_invariant (a b c d : Int) :
    det2x2 a c b d = det2x2 a b c d := by
  let env : Nat → Int | 0 => a | 1 => b | 2 => c | _ => d
  let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2; let vd := RExpr.var 3
  exact poly_eq env (va * vd - vc * vb) (va * vd - vb * vc) rfl

/-- Theorem 17: Positive-margin Wilkinson-tube soundness certificate. -/
theorem wilkinson_tube_positive_cert_sound {mHat mTrue eps : Int}
    (herr : mHat - mTrue ≤ eps) (hguard : eps < mHat) :
    0 < mTrue := by
  have h1 : mHat - eps ≤ mTrue := by
    have hadd := Int.add_le_add_right herr (mTrue - eps)
    have hl : mHat - mTrue + (mTrue - eps) = mHat - eps := by
      let env : Nat → Int | 0 => mHat | 1 => mTrue | _ => eps
      exact poly_eq env ((RExpr.var 0 - RExpr.var 1) + (RExpr.var 1 - RExpr.var 2)) (RExpr.var 0 - RExpr.var 2) rfl
    have hr : eps + (mTrue - eps) = mTrue := by
      let env : Nat → Int | 0 => mTrue | _ => eps
      exact poly_eq env (RExpr.var 1 + (RExpr.var 0 - RExpr.var 1)) (RExpr.var 0) rfl
    rw [hl, hr] at hadd
    exact hadd
  have hpos : 0 < mHat - eps := int_sub_pos_iff.mpr hguard
  exact Int.lt_of_lt_of_le hpos h1

/-- Theorem 18: Negative-margin Wilkinson-tube soundness certificate. -/
theorem wilkinson_tube_negative_cert_sound {mHat mTrue eps : Int}
    (herr : mTrue - mHat ≤ eps) (hguard : mHat < -eps) :
    mTrue < 0 := by
  have h1 : mTrue ≤ mHat + eps := by
    have hadd := Int.add_le_add_right herr mHat
    have hl : mTrue - mHat + mHat = mTrue := Int.sub_add_cancel mTrue mHat
    rw [hl, Int.add_comm eps mHat] at hadd
    exact hadd
  have hlt : mHat + eps < 0 := by
    have hadd := Int.add_lt_add_right hguard eps
    rw [Int.add_left_neg] at hadd
    exact hadd
  exact Int.lt_of_le_of_lt h1 hlt

def adaptiveGuardDecision (m1 e1 m2 e2 mTrue : Int) : Bool :=
  if e1 < m1 then true
  else if m1 < -e1 then false
  else if e2 < m2 then true
  else if m2 < -e2 then false
  else decide (0 ≤ mTrue)

/-- Theorem 19: Zero false decisions across the 3-tier adaptive Wilkinson-tube guard. -/
theorem adaptive_guard_3tier_zero_false_decisions {m1 e1 m2 e2 mTrue : Int}
    (h1u : m1 - mTrue ≤ e1) (h1l : mTrue - m1 ≤ e1)
    (h2u : m2 - mTrue ≤ e2) (h2l : mTrue - m2 ≤ e2) :
    adaptiveGuardDecision m1 e1 m2 e2 mTrue = decide (0 ≤ mTrue) := by
  unfold adaptiveGuardDecision
  cases Decidable.em (e1 < m1) with
  | inl hg1p =>
    simp only [hg1p, ↓reduceIte]
    have ht : 0 < mTrue := wilkinson_tube_positive_cert_sound h1u hg1p
    exact (decide_eq_true (Int.le_of_lt ht)).symm
  | inr hg1p =>
    simp only [hg1p, ↓reduceIte]
    cases Decidable.em (m1 < -e1) with
    | inl hg1n =>
      simp only [hg1n, ↓reduceIte]
      have ht : mTrue < 0 := wilkinson_tube_negative_cert_sound h1l hg1n
      exact (decide_eq_false (Int.not_le_of_gt ht)).symm
    | inr hg1n =>
      simp only [hg1n, ↓reduceIte]
      cases Decidable.em (e2 < m2) with
      | inl hg2p =>
        simp only [hg2p, ↓reduceIte]
        have ht : 0 < mTrue := wilkinson_tube_positive_cert_sound h2u hg2p
        exact (decide_eq_true (Int.le_of_lt ht)).symm
      | inr hg2p =>
        simp only [hg2p, ↓reduceIte]
        cases Decidable.em (m2 < -e2) with
        | inl hg2n =>
          simp only [hg2n, ↓reduceIte]
          have ht : mTrue < 0 := wilkinson_tube_negative_cert_sound h2l hg2n
          exact (decide_eq_false (Int.not_le_of_gt ht)).symm
        | inr hg2n =>
          simp only [hg2n, ↓reduceIte]

/- ================= Section 5: 3D Bareiss, Sylvester PSD, Adjugate & Rimon-Boyd ================= -/

structure Sym3 where
  s00 : Int
  s01 : Int
  s02 : Int
  s11 : Int
  s12 : Int
  s22 : Int

structure Vec3 where
  x : Int
  y : Int
  z : Int

def det3 (S : Sym3) : Int :=
  S.s00 * (S.s11 * S.s22 - S.s12 * S.s12) -
  S.s01 * (S.s01 * S.s22 - S.s12 * S.s02) +
  S.s02 * (S.s01 * S.s12 - S.s11 * S.s02)

def adj3 (S : Sym3) : Sym3 where
  s00 := S.s11 * S.s22 - S.s12 * S.s12
  s01 := S.s02 * S.s12 - S.s01 * S.s22
  s02 := S.s01 * S.s12 - S.s02 * S.s11
  s11 := S.s00 * S.s22 - S.s02 * S.s02
  s12 := S.s01 * S.s02 - S.s00 * S.s12
  s22 := S.s00 * S.s11 - S.s01 * S.s01

def matVec3 (S : Sym3) (v : Vec3) : Vec3 where
  x := S.s00 * v.x + S.s01 * v.y + S.s02 * v.z
  y := S.s01 * v.x + S.s11 * v.y + S.s12 * v.z
  z := S.s02 * v.x + S.s12 * v.y + S.s22 * v.z

def dot3 (u v : Vec3) : Int := u.x * v.x + u.y * v.y + u.z * v.z

def add3 (u v : Vec3) : Vec3 where
  x := u.x + v.x
  y := u.y + v.y
  z := u.z + v.z

def sub3 (u v : Vec3) : Vec3 where
  x := u.x - v.x
  y := u.y - v.y
  z := u.z - v.z

def scale3 (k : Int) (v : Vec3) : Vec3 where
  x := k * v.x
  y := k * v.y
  z := k * v.z

def quad3 (S : Sym3) (v : Vec3) : Int := dot3 v (matVec3 S v)

def quadAdj3 (S : Sym3) (v : Vec3) : Int := quad3 (adj3 S) v

def comb3 (c1 : Int) (S1 : Sym3) (c2 : Int) (S2 : Sym3) : Sym3 where
  s00 := c1 * S1.s00 + c2 * S2.s00
  s01 := c1 * S1.s01 + c2 * S2.s01
  s02 := c1 * S1.s02 + c2 * S2.s02
  s11 := c1 * S1.s11 + c2 * S2.s11
  s12 := c1 * S1.s12 + c2 * S2.s12
  s22 := c1 * S1.s22 + c2 * S2.s22

def dyadicSym3 (d0 d1 d2 : Int) (S : Sym3) : Sym3 where
  s00 := d0 * d0 * S.s00
  s01 := d0 * d1 * S.s01
  s02 := d0 * d2 * S.s02
  s11 := d1 * d1 * S.s11
  s12 := d1 * d2 * S.s12
  s22 := d2 * d2 * S.s22

def dyadicVec3 (d0 d1 d2 : Int) (v : Vec3) : Vec3 where
  x := d0 * v.x
  y := d1 * v.y
  z := d2 * v.z

def swap01Sym3 (S : Sym3) : Sym3 where
  s00 := S.s11
  s01 := S.s01
  s02 := S.s12
  s11 := S.s00
  s12 := S.s02
  s22 := S.s22

def swap01Vec3 (v : Vec3) : Vec3 where
  x := v.y
  y := v.x
  z := v.z

def swap12Sym3 (S : Sym3) : Sym3 where
  s00 := S.s00
  s01 := S.s02
  s02 := S.s01
  s11 := S.s22
  s12 := S.s12
  s22 := S.s11

def swap12Vec3 (v : Vec3) : Vec3 where
  x := v.x
  y := v.z
  z := v.y

/-- Division-free 3D Rimon-Boyd / Alfano ellipsoid separation pencil at lambda = u / (u + v). -/
def pencilF3 (u v : Int) (S1 S2 : Sym3) (r : Vec3) : Int :=
  let P := comb3 v S1 u S2
  u * v * quadAdj3 P r - (u + v) * det3 P

/- Private RExpr helpers for Sym3 & Vec3 -/

private def envS (S : Sym3) (v : Vec3) : Nat → Int
  | 0 => S.s00 | 1 => S.s01 | 2 => S.s02 | 3 => S.s11 | 4 => S.s12 | 5 => S.s22
  | 6 => v.x | 7 => v.y | _ => v.z

private def rDet3 (s00 s01 s02 s11 s12 s22 : RExpr) : RExpr :=
  s00 * (s11 * s22 - s12 * s12) -
  s01 * (s01 * s22 - s12 * s02) +
  s02 * (s01 * s12 - s11 * s02)

private def rQuad3 (s00 s01 s02 s11 s12 s22 vx vy vz : RExpr) : RExpr :=
  vx * (s00 * vx + s01 * vy + s02 * vz) +
  vy * (s01 * vx + s11 * vy + s12 * vz) +
  vz * (s02 * vx + s12 * vy + s22 * vz)

private def rQuadAdj3 (s00 s01 s02 s11 s12 s22 vx vy vz : RExpr) : RExpr :=
  rQuad3
    (s11 * s22 - s12 * s12)
    (s02 * s12 - s01 * s22)
    (s01 * s12 - s02 * s11)
    (s00 * s22 - s02 * s02)
    (s01 * s02 - s00 * s12)
    (s00 * s11 - s01 * s01)
    vx vy vz

/-- Theorem 20: Exact 3x3 Bareiss fraction-free pivot identity B11*B22 - B12^2 = s00 * det3(S). -/
theorem bareiss3_pivot_identity (S : Sym3) :
    let B11 := S.s00 * S.s11 - S.s01 * S.s01
    let B12 := S.s00 * S.s12 - S.s01 * S.s02
    let B22 := S.s00 * S.s22 - S.s02 * S.s02
    B11 * B22 - B12 * B12 = S.s00 * det3 S := by
  have hgen : ∀ a b c d e f : Int,
      (a - b) * (c - d) - (e - f) * (e - f) = (a * c - e * e) - a * d - b * c + 2 * e * f + (b * d - f * f) := by
    intro a b c d e f
    let env : Nat → Int | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f
    let va := RExpr.var 0; let vb := RExpr.var 1; let vc := RExpr.var 2
    let vd := RExpr.var 3; let ve := RExpr.var 4; let vf := RExpr.var 5
    exact poly_eq env ((va - vb) * (vc - vd) - (ve - vf) * (ve - vf))
      ((va * vc - ve * ve) - va * vd - vb * vc + 2 * ve * vf + (vb * vd - vf * vf)) rfl
  dsimp only
  rw [hgen]
  have hcancel : (S.s01 * S.s01) * (S.s02 * S.s02) - (S.s01 * S.s02) * (S.s01 * S.s02) = 0 := by
    let env : Nat → Int | 0 => S.s01 | _ => S.s02
    exact poly_eq env
      ((RExpr.var 0 * RExpr.var 0) * (RExpr.var 1 * RExpr.var 1) -
       (RExpr.var 0 * RExpr.var 1) * (RExpr.var 0 * RExpr.var 1)) (RExpr.lit 0) rfl
  have ht1 : (S.s00 * S.s11) * (S.s00 * S.s22) - (S.s00 * S.s12) * (S.s00 * S.s12) =
      S.s00 * (S.s00 * (S.s11 * S.s22 - S.s12 * S.s12)) := by
    let env : Nat → Int | 0 => S.s00 | 1 => S.s11 | 2 => S.s22 | _ => S.s12
    let v0 := RExpr.var 0; let v1 := RExpr.var 1; let v2 := RExpr.var 2; let v3 := RExpr.var 3
    exact poly_eq env ((v0 * v1) * (v0 * v2) - (v0 * v3) * (v0 * v3))
      (v0 * (v0 * (v1 * v2 - v3 * v3))) rfl
  have ht2 : -(S.s00 * S.s11 * (S.s02 * S.s02)) - S.s01 * S.s01 * (S.s00 * S.s22) +
      2 * (S.s00 * S.s12) * (S.s01 * S.s02) =
      S.s00 * (-(S.s01 * (S.s01 * S.s22 - S.s12 * S.s02)) + S.s02 * (S.s01 * S.s12 - S.s11 * S.s02)) := by
    have hfac : -(S.s00 * S.s11 * (S.s02 * S.s02)) - S.s01 * S.s01 * (S.s00 * S.s22) +
        2 * (S.s00 * S.s12) * (S.s01 * S.s02) =
        S.s00 * (-(S.s11 * (S.s02 * S.s02)) - (S.s01 * S.s01) * S.s22 + 2 * S.s12 * (S.s01 * S.s02)) := by
      let env : Nat → Int
        | 0 => S.s00 | 1 => S.s11 | 2 => S.s02 * S.s02 | 3 => S.s01 * S.s01 | 4 => S.s22
        | 5 => S.s12 | _ => S.s01 * S.s02
      let v0 := RExpr.var 0; let v1 := RExpr.var 1; let v2 := RExpr.var 2
      let v3 := RExpr.var 3; let v4 := RExpr.var 4; let v5 := RExpr.var 5; let v6 := RExpr.var 6
      exact poly_eq env
        (-(v0 * v1 * v2) - v3 * (v0 * v4) + 2 * (v0 * v5) * v6)
        (v0 * (-(v1 * v2) - v3 * v4 + 2 * v5 * v6)) rfl
    have hmid : -(S.s11 * (S.s02 * S.s02)) - (S.s01 * S.s01) * S.s22 + 2 * S.s12 * (S.s01 * S.s02) =
        -(S.s01 * (S.s01 * S.s22 - S.s12 * S.s02)) + S.s02 * (S.s01 * S.s12 - S.s11 * S.s02) := by
      let env : Nat → Int | 0 => S.s01 | 1 => S.s02 | 2 => S.s11 | 3 => S.s12 | _ => S.s22
      let v01 := RExpr.var 0; let v02 := RExpr.var 1; let v11 := RExpr.var 2
      let v12 := RExpr.var 3; let v22 := RExpr.var 4
      exact poly_eq env
        (-(v11 * (v02 * v02)) - (v01 * v01) * v22 + 2 * v12 * (v01 * v02))
        (-(v01 * (v01 * v22 - v12 * v02)) + v02 * (v01 * v12 - v11 * v02)) rfl
    rw [hfac, hmid]
  rw [hcancel, Int.add_zero, ht1]
  have hre : S.s00 * (S.s00 * (S.s11 * S.s22 - S.s12 * S.s12)) - S.s00 * S.s11 * (S.s02 * S.s02) -
      S.s01 * S.s01 * (S.s00 * S.s22) + 2 * (S.s00 * S.s12) * (S.s01 * S.s02) =
      S.s00 * (S.s00 * (S.s11 * S.s22 - S.s12 * S.s12)) +
      (-(S.s00 * S.s11 * (S.s02 * S.s02)) - S.s01 * S.s01 * (S.s00 * S.s22) +
       2 * (S.s00 * S.s12) * (S.s01 * S.s02)) := by
    let env : Nat → Int
      | 0 => S.s00 * (S.s00 * (S.s11 * S.s22 - S.s12 * S.s12))
      | 1 => S.s00 * S.s11 * (S.s02 * S.s02)
      | 2 => S.s01 * S.s01 * (S.s00 * S.s22)
      | _ => 2 * (S.s00 * S.s12) * (S.s01 * S.s02)
    exact poly_eq env (RExpr.var 0 - RExpr.var 1 - RExpr.var 2 + RExpr.var 3)
      (RExpr.var 0 + (-RExpr.var 1 - RExpr.var 2 + RExpr.var 3)) rfl
  rw [hre, ht2]
  unfold det3
  let env : Nat → Int
    | 0 => S.s00
    | 1 => S.s00 * (S.s11 * S.s22 - S.s12 * S.s12)
    | 2 => S.s01 * (S.s01 * S.s22 - S.s12 * S.s02)
    | _ => S.s02 * (S.s01 * S.s12 - S.s11 * S.s02)
  exact poly_eq env
    (RExpr.var 0 * RExpr.var 1 + RExpr.var 0 * (-RExpr.var 2 + RExpr.var 3))
    (RExpr.var 0 * (RExpr.var 1 - RExpr.var 2 + RExpr.var 3)) rfl

/-- Theorem 21: Exact 3D Sylvester sum-of-squares Lagrange identity for v^T S v. -/
theorem sylvester3_quad_lagrange_identity (S : Sym3) (v : Vec3) :
    let m2 := S.s00 * S.s11 - S.s01 * S.s01
    let B12 := S.s00 * S.s12 - S.s01 * S.s02
    let l1 := S.s00 * v.x + S.s01 * v.y + S.s02 * v.z
    let l2 := m2 * v.y + B12 * v.z
    S.s00 * m2 * quad3 S v = m2 * (l1 * l1) + l2 * l2 + S.s00 * det3 S * (v.z * v.z) := by
  let m2 := S.s00 * S.s11 - S.s01 * S.s01
  let B12 := S.s00 * S.s12 - S.s01 * S.s02
  let B22 := S.s00 * S.s22 - S.s02 * S.s02
  let l1 := S.s00 * v.x + S.s01 * v.y + S.s02 * v.z
  have hstep1 : S.s00 * quad3 S v =
      l1 * l1 + m2 * (v.y * v.y) + 2 * B12 * (v.y * v.z) + B22 * (v.z * v.z) := by
    let t := S.s01 * v.y + S.s02 * v.z
    have hq_split : quad3 S v =
        S.s00 * (v.x * v.x) + 2 * v.x * t +
        (S.s11 * (v.y * v.y) + 2 * S.s12 * (v.y * v.z) + S.s22 * (v.z * v.z)) := by
      let env : Nat → Int
        | 0 => S.s00 | 1 => S.s01 | 2 => S.s02 | 3 => S.s11 | 4 => S.s12 | 5 => S.s22
        | 6 => v.x | 7 => v.y | _ => v.z
      let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
      let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
      let vx := RExpr.var 6; let vy := RExpr.var 7; let vz := RExpr.var 8
      exact poly_eq env
        (rQuad3 s00 s01 s02 s11 s12 s22 vx vy vz)
        (s00 * (vx * vx) + 2 * vx * (s01 * vy + s02 * vz) +
         (s11 * (vy * vy) + 2 * s12 * (vy * vz) + s22 * (vz * vz))) rfl
    have hl1_sq : l1 * l1 = S.s00 * (S.s00 * (v.x * v.x) + 2 * v.x * t) + t * t := by
      have hl1_eq : l1 = S.s00 * v.x + t := Int.add_assoc (S.s00 * v.x) (S.s01 * v.y) (S.s02 * v.z)
      rw [hl1_eq]
      let env : Nat → Int | 0 => S.s00 | 1 => v.x | _ => t
      let v0 := RExpr.var 0; let vx := RExpr.var 1; let vt := RExpr.var 2
      exact poly_eq env ((v0 * vx + vt) * (v0 * vx + vt))
        (v0 * (v0 * (vx * vx) + 2 * vx * vt) + vt * vt) rfl
    have ht_rem : t * t + m2 * (v.y * v.y) + 2 * B12 * (v.y * v.z) + B22 * (v.z * v.z) =
        S.s00 * (S.s11 * (v.y * v.y) + 2 * S.s12 * (v.y * v.z) + S.s22 * (v.z * v.z)) := by
      have ht_sq : t * t = (S.s01 * S.s01) * (v.y * v.y) + 2 * (S.s01 * S.s02) * (v.y * v.z) +
          (S.s02 * S.s02) * (v.z * v.z) := by
        let env : Nat → Int | 0 => S.s01 | 1 => S.s02 | 2 => v.y | _ => v.z
        let a := RExpr.var 0; let b := RExpr.var 1; let y := RExpr.var 2; let z := RExpr.var 3
        exact poly_eq env ((a * y + b * z) * (a * y + b * z))
          ((a * a) * (y * y) + 2 * (a * b) * (y * z) + (b * b) * (z * z)) rfl
      rw [ht_sq]
      let env : Nat → Int
        | 0 => S.s00 | 1 => S.s01 * S.s01 | 2 => S.s01 * S.s02 | 3 => S.s02 * S.s02
        | 4 => S.s11 | 5 => S.s12 | 6 => S.s22 | 7 => v.y * v.y | 8 => v.y * v.z | _ => v.z * v.z
      let v0 := RExpr.var 0; let p1 := RExpr.var 1; let p2 := RExpr.var 2; let p3 := RExpr.var 3
      let s11 := RExpr.var 4; let s12 := RExpr.var 5; let s22 := RExpr.var 6
      let yy := RExpr.var 7; let yz := RExpr.var 8; let zz := RExpr.var 9
      exact poly_eq env
        ((p1 * yy + 2 * p2 * yz + p3 * zz) + (v0 * s11 - p1) * yy + 2 * (v0 * s12 - p2) * yz + (v0 * s22 - p3) * zz)
        (v0 * (s11 * yy + 2 * s12 * yz + s22 * zz)) rfl
    rw [hq_split, hl1_sq]
    have hre : S.s00 * (S.s00 * (v.x * v.x) + 2 * v.x * t) + t * t + m2 * (v.y * v.y) +
        2 * B12 * (v.y * v.z) + B22 * (v.z * v.z) =
        S.s00 * (S.s00 * (v.x * v.x) + 2 * v.x * t) +
        (t * t + m2 * (v.y * v.y) + 2 * B12 * (v.y * v.z) + B22 * (v.z * v.z)) := by
      let env : Nat → Int
        | 0 => S.s00 * (S.s00 * (v.x * v.x) + 2 * v.x * t)
        | 1 => t * t | 2 => m2 * (v.y * v.y) | 3 => 2 * B12 * (v.y * v.z) | _ => B22 * (v.z * v.z)
      exact poly_eq env
        (RExpr.var 0 + RExpr.var 1 + RExpr.var 2 + RExpr.var 3 + RExpr.var 4)
        (RExpr.var 0 + (RExpr.var 1 + RExpr.var 2 + RExpr.var 3 + RExpr.var 4)) rfl
    rw [hre, ht_rem, ← Int.mul_add]
  have hstep2 : m2 * (l1 * l1 + m2 * (v.y * v.y) + 2 * B12 * (v.y * v.z) + B22 * (v.z * v.z)) =
      m2 * (l1 * l1) + (m2 * v.y + B12 * v.z) * (m2 * v.y + B12 * v.z) +
      (m2 * B22 - B12 * B12) * (v.z * v.z) := by
    let env : Nat → Int | 0 => m2 | 1 => l1 | 2 => B12 | 3 => B22 | 4 => v.y | _ => v.z
    let vm := RExpr.var 0; let vl := RExpr.var 1; let vb12 := RExpr.var 2
    let vb22 := RExpr.var 3; let vy := RExpr.var 4; let vz := RExpr.var 5
    exact poly_eq env
      (vm * (vl * vl + vm * (vy * vy) + 2 * vb12 * (vy * vz) + vb22 * (vz * vz)))
      (vm * (vl * vl) + (vm * vy + vb12 * vz) * (vm * vy + vb12 * vz) +
       (vm * vb22 - vb12 * vb12) * (vz * vz))
      rfl
  have hbareiss : m2 * B22 - B12 * B12 = S.s00 * det3 S := bareiss3_pivot_identity S
  have hassoc : S.s00 * m2 * quad3 S v = m2 * (S.s00 * quad3 S v) := by
    let env : Nat → Int | 0 => S.s00 | 1 => m2 | _ => quad3 S v
    exact poly_eq env (RExpr.var 0 * RExpr.var 1 * RExpr.var 2) (RExpr.var 1 * (RExpr.var 0 * RExpr.var 2)) rfl
  change S.s00 * m2 * quad3 S v = m2 * (l1 * l1) + (m2 * v.y + B12 * v.z) * (m2 * v.y + B12 * v.z) + S.s00 * det3 S * (v.z * v.z)
  rw [hassoc, hstep1, hstep2, hbareiss]

/-- Theorem 22: Exact 3x3 Sylvester / Bareiss PSD soundness (positive principal minors => v^T S v >= 0). -/
theorem sylvester3_psd_sound {S : Sym3} (h1 : 0 < S.s00)
    (h2 : 0 < S.s00 * S.s11 - S.s01 * S.s01) (h3 : 0 < det3 S) (v : Vec3) :
    0 ≤ quad3 S v := by
  let m2 := S.s00 * S.s11 - S.s01 * S.s01
  let B12 := S.s00 * S.s12 - S.s01 * S.s02
  let l1 := S.s00 * v.x + S.s01 * v.y + S.s02 * v.z
  let l2 := m2 * v.y + B12 * v.z
  have hlag := sylvester3_quad_lagrange_identity S v
  have hp : 0 < S.s00 * m2 := Int.mul_pos h1 h2
  have ht1 : 0 ≤ m2 * (l1 * l1) := Int.mul_nonneg (Int.le_of_lt h2) (int_sq_nonneg l1)
  have ht2 : 0 ≤ l2 * l2 := int_sq_nonneg l2
  have ht3 : 0 ≤ S.s00 * det3 S * (v.z * v.z) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt h1) (Int.le_of_lt h3)) (int_sq_nonneg v.z)
  have hsum : 0 ≤ S.s00 * m2 * quad3 S v := by
    rw [hlag]
    exact int_add_nonneg_of_nonneg (int_add_nonneg_of_nonneg ht1 ht2) ht3
  exact int_nonneg_of_pos_mul_nonneg hp hsum

private theorem mat3_row_lincomb
    (r0 r1 r2 c00 c01 c02 c10 c11 c12 c20 c21 c22 vx vy vz k0 k1 k2 : Int)
    (h0 : r0 * c00 + r1 * c10 + r2 * c20 = k0)
    (h1 : r0 * c01 + r1 * c11 + r2 * c21 = k1)
    (h2 : r0 * c02 + r1 * c12 + r2 * c22 = k2) :
    r0 * (c00 * vx + c01 * vy + c02 * vz) +
    r1 * (c10 * vx + c11 * vy + c12 * vz) +
    r2 * (c20 * vx + c21 * vy + c22 * vz) = k0 * vx + k1 * vy + k2 * vz := by
  have hd : ∀ r a b c : Int, r * (a * vx + b * vy + c * vz) = (r * a) * vx + (r * b) * vy + (r * c) * vz := by
    intro r a b c
    let env : Nat → Int | 0 => r | 1 => a | 2 => b | 3 => c | 4 => vx | 5 => vy | _ => vz
    exact poly_eq env
      (RExpr.var 0 * (RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5 + RExpr.var 3 * RExpr.var 6))
      ((RExpr.var 0 * RExpr.var 1) * RExpr.var 4 + (RExpr.var 0 * RExpr.var 2) * RExpr.var 5 +
       (RExpr.var 0 * RExpr.var 3) * RExpr.var 6)
      rfl
  have hgrp : ∀ u0 v0 w0 u1 v1 w1 u2 v2 w2 : Int,
      (u0 + v0 + w0) + (u1 + v1 + w1) + (u2 + v2 + w2) =
      (u0 + u1 + u2) + (v0 + v1 + v2) + (w0 + w1 + w2) := by
    intro u0 v0 w0 u1 v1 w1 u2 v2 w2
    let env : Nat → Int
      | 0 => u0 | 1 => v0 | 2 => w0 | 3 => u1 | 4 => v1 | 5 => w1 | 6 => u2 | 7 => v2 | _ => w2
    exact poly_eq env
      ((RExpr.var 0 + RExpr.var 1 + RExpr.var 2) + (RExpr.var 3 + RExpr.var 4 + RExpr.var 5) +
       (RExpr.var 6 + RExpr.var 7 + RExpr.var 8))
      ((RExpr.var 0 + RExpr.var 3 + RExpr.var 6) + (RExpr.var 1 + RExpr.var 4 + RExpr.var 7) +
       (RExpr.var 2 + RExpr.var 5 + RExpr.var 8))
      rfl
  have hfac : ∀ a b c t : Int, a * t + b * t + c * t = (a + b + c) * t := by
    intro a b c t
    let env : Nat → Int | 0 => a | 1 => b | 2 => c | _ => t
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 3 + RExpr.var 1 * RExpr.var 3 + RExpr.var 2 * RExpr.var 3)
      ((RExpr.var 0 + RExpr.var 1 + RExpr.var 2) * RExpr.var 3)
      rfl
  rw [hd, hd, hd, hgrp, hfac, hfac, hfac, h0, h1, h2]

private theorem sym3_mul_adj_entries (S : Sym3) :
    let A := adj3 S
    (S.s00 * A.s00 + S.s01 * A.s01 + S.s02 * A.s02 = det3 S) ∧
    (S.s00 * A.s01 + S.s01 * A.s11 + S.s02 * A.s12 = 0) ∧
    (S.s00 * A.s02 + S.s01 * A.s12 + S.s02 * A.s22 = 0) ∧
    (S.s01 * A.s00 + S.s11 * A.s01 + S.s12 * A.s02 = 0) ∧
    (S.s01 * A.s01 + S.s11 * A.s11 + S.s12 * A.s12 = det3 S) ∧
    (S.s01 * A.s02 + S.s11 * A.s12 + S.s12 * A.s22 = 0) ∧
    (S.s02 * A.s00 + S.s12 * A.s01 + S.s22 * A.s02 = 0) ∧
    (S.s02 * A.s01 + S.s12 * A.s11 + S.s22 * A.s12 = 0) ∧
    (S.s02 * A.s02 + S.s12 * A.s12 + S.s22 * A.s22 = det3 S) := by
  let env := envS S ⟨0, 0, 0⟩
  let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
  let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
  let a00 := s11 * s22 - s12 * s12
  let a01 := s02 * s12 - s01 * s22
  let a02 := s01 * s12 - s02 * s11
  let a11 := s00 * s22 - s02 * s02
  let a12 := s01 * s02 - s00 * s12
  let a22 := s00 * s11 - s01 * s01
  let d := rDet3 s00 s01 s02 s11 s12 s22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact poly_eq env (s00 * a00 + s01 * a01 + s02 * a02) d rfl
  · exact poly_eq env (s00 * a01 + s01 * a11 + s02 * a12) (RExpr.lit 0) rfl
  · exact poly_eq env (s00 * a02 + s01 * a12 + s02 * a22) (RExpr.lit 0) rfl
  · exact poly_eq env (s01 * a00 + s11 * a01 + s12 * a02) (RExpr.lit 0) rfl
  · exact poly_eq env (s01 * a01 + s11 * a11 + s12 * a12) d rfl
  · exact poly_eq env (s01 * a02 + s11 * a12 + s12 * a22) (RExpr.lit 0) rfl
  · exact poly_eq env (s02 * a00 + s12 * a01 + s22 * a02) (RExpr.lit 0) rfl
  · exact poly_eq env (s02 * a01 + s12 * a11 + s22 * a12) (RExpr.lit 0) rfl
  · exact poly_eq env (s02 * a02 + s12 * a12 + s22 * a22) d rfl

/-- Theorem 23: Exact 3x3 adjugate identities S * adj(S) * v = det(S) * v and det(S) * v^T adj(S) v = (adj(S) v)^T S (adj(S) v). -/
theorem sym3_mul_adj_eq_det_id (S : Sym3) (v : Vec3) :
    matVec3 S (matVec3 (adj3 S) v) = scale3 (det3 S) v ∧
    det3 S * quadAdj3 S v = quad3 S (matVec3 (adj3 S) v) := by
  have ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩ := sym3_mul_adj_entries S
  have hx : (matVec3 S (matVec3 (adj3 S) v)).x = det3 S * v.x := by
    unfold matVec3
    dsimp only
    rw [mat3_row_lincomb S.s00 S.s01 S.s02
        (adj3 S).s00 (adj3 S).s01 (adj3 S).s02
        (adj3 S).s01 (adj3 S).s11 (adj3 S).s12
        (adj3 S).s02 (adj3 S).s12 (adj3 S).s22
        v.x v.y v.z (det3 S) 0 0 e00 e01 e02]
    simp only [Int.zero_mul, Int.add_zero]
  have hy : (matVec3 S (matVec3 (adj3 S) v)).y = det3 S * v.y := by
    unfold matVec3
    dsimp only
    rw [mat3_row_lincomb S.s01 S.s11 S.s12
        (adj3 S).s00 (adj3 S).s01 (adj3 S).s02
        (adj3 S).s01 (adj3 S).s11 (adj3 S).s12
        (adj3 S).s02 (adj3 S).s12 (adj3 S).s22
        v.x v.y v.z 0 (det3 S) 0 e10 e11 e12]
    simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
  have hz : (matVec3 S (matVec3 (adj3 S) v)).z = det3 S * v.z := by
    unfold matVec3
    dsimp only
    rw [mat3_row_lincomb S.s02 S.s12 S.s22
        (adj3 S).s00 (adj3 S).s01 (adj3 S).s02
        (adj3 S).s01 (adj3 S).s11 (adj3 S).s12
        (adj3 S).s02 (adj3 S).s12 (adj3 S).s22
        v.x v.y v.z 0 0 (det3 S) e20 e21 e22]
    simp only [Int.zero_mul, Int.zero_add]
  have hmv : matVec3 S (matVec3 (adj3 S) v) = scale3 (det3 S) v := by
    cases h : matVec3 S (matVec3 (adj3 S) v) with
    | mk rx ry rz =>
      rw [h] at hx hy hz
      dsimp only at hx hy hz
      simp only [scale3]
      rw [hx, hy, hz]
  refine ⟨hmv, ?_⟩
  have hdot : quad3 S (matVec3 (adj3 S) v) = dot3 (matVec3 (adj3 S) v) (scale3 (det3 S) v) := by
    unfold quad3
    rw [hmv]
  rw [hdot]
  let w := matVec3 (adj3 S) v
  let env2 : Nat → Int | 0 => det3 S | 1 => v.x | 2 => v.y | 3 => v.z | 4 => w.x | 5 => w.y | _ => w.z
  exact poly_eq env2
    (RExpr.var 0 * (RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5 + RExpr.var 3 * RExpr.var 6))
    (RExpr.var 4 * (RExpr.var 0 * RExpr.var 1) + RExpr.var 5 * (RExpr.var 0 * RExpr.var 2) +
      RExpr.var 6 * (RExpr.var 0 * RExpr.var 3))
    rfl

private theorem sym3_adj_mul_eq_det_id (S : Sym3) (v : Vec3) :
    matVec3 (adj3 S) (matVec3 S v) = scale3 (det3 S) v := by
  have ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22⟩ := sym3_mul_adj_entries S
  have hc : ∀ a b c d e f k : Int, a * b + c * d + e * f = k → b * a + d * c + f * e = k := by
    intro a b c d e f k h
    rw [Int.mul_comm b a, Int.mul_comm d c, Int.mul_comm f e]
    exact h
  have hx : (matVec3 (adj3 S) (matVec3 S v)).x = det3 S * v.x := by
    unfold matVec3
    dsimp only
    rw [mat3_row_lincomb (adj3 S).s00 (adj3 S).s01 (adj3 S).s02
        S.s00 S.s01 S.s02 S.s01 S.s11 S.s12 S.s02 S.s12 S.s22
        v.x v.y v.z (det3 S) 0 0 (hc _ _ _ _ _ _ _ e00) (hc _ _ _ _ _ _ _ e10) (hc _ _ _ _ _ _ _ e20)]
    simp only [Int.zero_mul, Int.add_zero]
  have hy : (matVec3 (adj3 S) (matVec3 S v)).y = det3 S * v.y := by
    unfold matVec3
    dsimp only
    rw [mat3_row_lincomb (adj3 S).s01 (adj3 S).s11 (adj3 S).s12
        S.s00 S.s01 S.s02 S.s01 S.s11 S.s12 S.s02 S.s12 S.s22
        v.x v.y v.z 0 (det3 S) 0 (hc _ _ _ _ _ _ _ e01) (hc _ _ _ _ _ _ _ e11) (hc _ _ _ _ _ _ _ e21)]
    simp only [Int.zero_mul, Int.zero_add, Int.add_zero]
  have hz : (matVec3 (adj3 S) (matVec3 S v)).z = det3 S * v.z := by
    unfold matVec3
    dsimp only
    rw [mat3_row_lincomb (adj3 S).s02 (adj3 S).s12 (adj3 S).s22
        S.s00 S.s01 S.s02 S.s01 S.s11 S.s12 S.s02 S.s12 S.s22
        v.x v.y v.z 0 0 (det3 S) (hc _ _ _ _ _ _ _ e02) (hc _ _ _ _ _ _ _ e12) (hc _ _ _ _ _ _ _ e22)]
    simp only [Int.zero_mul, Int.zero_add]
  cases h : matVec3 (adj3 S) (matVec3 S v) with
  | mk rx ry rz =>
    rw [h] at hx hy hz
    dsimp only at hx hy hz
    simp only [scale3]
    rw [hx, hy, hz]

/-- Theorem 24: Non-negativity of r^T adj(S) r for any Sylvester-positive-definite 3x3 S. -/
theorem sylvester3_adj_quad_nonneg {S : Sym3} (h1 : 0 < S.s00)
    (h2 : 0 < S.s00 * S.s11 - S.s01 * S.s01) (h3 : 0 < det3 S) (v : Vec3) :
    0 ≤ quadAdj3 S v := by
  have hid := (sym3_mul_adj_eq_det_id S v).2
  have hq : 0 ≤ quad3 S (matVec3 (adj3 S) v) := sylvester3_psd_sound h1 h2 h3 (matVec3 (adj3 S) v)
  rw [← hid] at hq
  exact int_nonneg_of_pos_mul_nonneg h3 hq

private theorem dyadic_adj3_entries (d0 d1 d2 : Int) (S : Sym3) :
    let A := adj3 S
    let A' := adj3 (dyadicSym3 d0 d1 d2 S)
    A'.s00 = (d1 * d2) * (d1 * d2) * A.s00 ∧
    A'.s01 = (d0 * d2) * (d1 * d2) * A.s01 ∧
    A'.s02 = (d0 * d1) * (d1 * d2) * A.s02 ∧
    A'.s11 = (d0 * d2) * (d0 * d2) * A.s11 ∧
    A'.s12 = (d0 * d1) * (d0 * d2) * A.s12 ∧
    A'.s22 = (d0 * d1) * (d0 * d1) * A.s22 := by
  let env : Nat → Int
    | 0 => S.s00 | 1 => S.s01 | 2 => S.s02 | 3 => S.s11 | 4 => S.s12 | 5 => S.s22
    | 6 => d0 | 7 => d1 | _ => d2
  let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
  let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
  let vd0 := RExpr.var 6; let vd1 := RExpr.var 7; let vd2 := RExpr.var 8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact poly_eq env
      ((vd1 * vd1 * s11) * (vd2 * vd2 * s22) - (vd1 * vd2 * s12) * (vd1 * vd2 * s12))
      ((vd1 * vd2) * (vd1 * vd2) * (s11 * s22 - s12 * s12)) rfl
  · exact poly_eq env
      ((vd0 * vd2 * s02) * (vd1 * vd2 * s12) - (vd0 * vd1 * s01) * (vd2 * vd2 * s22))
      ((vd0 * vd2) * (vd1 * vd2) * (s02 * s12 - s01 * s22)) rfl
  · exact poly_eq env
      ((vd0 * vd1 * s01) * (vd1 * vd2 * s12) - (vd0 * vd2 * s02) * (vd1 * vd1 * s11))
      ((vd0 * vd1) * (vd1 * vd2) * (s01 * s12 - s02 * s11)) rfl
  · exact poly_eq env
      ((vd0 * vd0 * s00) * (vd2 * vd2 * s22) - (vd0 * vd2 * s02) * (vd0 * vd2 * s02))
      ((vd0 * vd2) * (vd0 * vd2) * (s00 * s22 - s02 * s02)) rfl
  · exact poly_eq env
      ((vd0 * vd1 * s01) * (vd0 * vd2 * s02) - (vd0 * vd0 * s00) * (vd1 * vd2 * s12))
      ((vd0 * vd1) * (vd0 * vd2) * (s01 * s02 - s00 * s12)) rfl
  · exact poly_eq env
      ((vd0 * vd0 * s00) * (vd1 * vd1 * s11) - (vd0 * vd1 * s01) * (vd0 * vd1 * s01))
      ((vd0 * vd1) * (vd0 * vd1) * (s00 * s11 - s01 * s01)) rfl

/-- Theorem 25: Exact 3D Dyadic Graded Diagonal Congruence invariance for det3, quadAdj3, and pencilF3. -/
theorem dyadic_congruence3_det_and_pencil_invariant (d0 d1 d2 u v : Int) (S1 S2 : Sym3) (r : Vec3) :
    let D := d0 * d1 * d2
    det3 (dyadicSym3 d0 d1 d2 S1) = D * D * det3 S1 ∧
    quadAdj3 (dyadicSym3 d0 d1 d2 S1) (dyadicVec3 d0 d1 d2 r) = D * D * quadAdj3 S1 r ∧
    pencilF3 u v (dyadicSym3 d0 d1 d2 S1) (dyadicSym3 d0 d1 d2 S2) (dyadicVec3 d0 d1 d2 r) =
      D * D * pencilF3 u v S1 S2 r := by
  have hdet : ∀ S : Sym3, det3 (dyadicSym3 d0 d1 d2 S) = (d0 * d1 * d2) * (d0 * d1 * d2) * det3 S := by
    intro S
    have hdet_cof : ∀ M : Sym3, det3 M = M.s00 * (adj3 M).s00 + M.s01 * (adj3 M).s01 + M.s02 * (adj3 M).s02 := by
      intro M
      exact (sym3_mul_adj_entries M).1.symm
    have ⟨ha00, ha01, ha02, _, _, _⟩ := dyadic_adj3_entries d0 d1 d2 S
    rw [hdet_cof (dyadicSym3 d0 d1 d2 S), hdet_cof S]
    rw [ha00, ha01, ha02]
    dsimp only [dyadicSym3]
    let env : Nat → Int
      | 0 => d0 | 1 => d1 | 2 => d2
      | 3 => S.s00 | 4 => S.s01 | 5 => S.s02
      | 6 => (adj3 S).s00 | 7 => (adj3 S).s01 | _ => (adj3 S).s02
    let vd0 := RExpr.var 0; let vd1 := RExpr.var 1; let vd2 := RExpr.var 2
    let s0 := RExpr.var 3; let s1 := RExpr.var 4; let s2 := RExpr.var 5
    let a0 := RExpr.var 6; let a1 := RExpr.var 7; let a2 := RExpr.var 8
    let vD := vd0 * vd1 * vd2
    exact poly_eq env
      ((vd0 * vd0 * s0) * ((vd1 * vd2) * (vd1 * vd2) * a0) +
       (vd0 * vd1 * s1) * ((vd0 * vd2) * (vd1 * vd2) * a1) +
       (vd0 * vd2 * s2) * ((vd0 * vd1) * (vd1 * vd2) * a2))
      (vD * vD * (s0 * a0 + s1 * a1 + s2 * a2))
      rfl
  have hquad : ∀ S : Sym3,
      quadAdj3 (dyadicSym3 d0 d1 d2 S) (dyadicVec3 d0 d1 d2 r) =
      (d0 * d1 * d2) * (d0 * d1 * d2) * quadAdj3 S r := by
    intro S
    have ⟨ha00, ha01, ha02, ha11, ha12, ha22⟩ := dyadic_adj3_entries d0 d1 d2 S
    have hrow : ∀ p0 p1 p2 a b c x y z : Int,
        (p0 * x) * (((p1 * p2) * (p1 * p2) * a) * (p0 * x) +
                    ((p0 * p2) * (p1 * p2) * b) * (p1 * y) +
                    ((p0 * p1) * (p1 * p2) * c) * (p2 * z)) =
        (p0 * p1 * p2) * (p0 * p1 * p2) * (x * (a * x + b * y + c * z)) := by
      intro p0 p1 p2 a b c x y z
      have ht1 : (p0 * x) * (((p1 * p2) * (p1 * p2) * a) * (p0 * x)) =
          (p0 * p1 * p2) * (p0 * p1 * p2) * (x * (a * x)) := by
        let env : Nat → Int | 0 => p0 | 1 => p1 | 2 => p2 | 3 => a | _ => x
        let v0 := RExpr.var 0; let v1 := RExpr.var 1; let v2 := RExpr.var 2
        let va := RExpr.var 3; let vx := RExpr.var 4
        exact poly_eq env
          ((v0 * vx) * (((v1 * v2) * (v1 * v2) * va) * (v0 * vx)))
          ((v0 * v1 * v2) * (v0 * v1 * v2) * (vx * (va * vx))) rfl
      have ht2 : (p0 * x) * (((p0 * p2) * (p1 * p2) * b) * (p1 * y)) =
          (p0 * p1 * p2) * (p0 * p1 * p2) * (x * (b * y)) := by
        let env : Nat → Int | 0 => p0 | 1 => p1 | 2 => p2 | 3 => b | 4 => x | _ => y
        let v0 := RExpr.var 0; let v1 := RExpr.var 1; let v2 := RExpr.var 2
        let vb := RExpr.var 3; let vx := RExpr.var 4; let vy := RExpr.var 5
        exact poly_eq env
          ((v0 * vx) * (((v0 * v2) * (v1 * v2) * vb) * (v1 * vy)))
          ((v0 * v1 * v2) * (v0 * v1 * v2) * (vx * (vb * vy))) rfl
      have ht3 : (p0 * x) * (((p0 * p1) * (p1 * p2) * c) * (p2 * z)) =
          (p0 * p1 * p2) * (p0 * p1 * p2) * (x * (c * z)) := by
        let env : Nat → Int | 0 => p0 | 1 => p1 | 2 => p2 | 3 => c | 4 => x | _ => z
        let v0 := RExpr.var 0; let v1 := RExpr.var 1; let v2 := RExpr.var 2
        let vc := RExpr.var 3; let vx := RExpr.var 4; let vz := RExpr.var 5
        exact poly_eq env
          ((v0 * vx) * (((v0 * v1) * (v1 * v2) * vc) * (v2 * vz)))
          ((v0 * v1 * v2) * (v0 * v1 * v2) * (vx * (vc * vz))) rfl
      rw [Int.mul_add, Int.mul_add, ht1, ht2, ht3]
      let k := (p0 * p1 * p2) * (p0 * p1 * p2)
      let env : Nat → Int | 0 => k | 1 => x | 2 => a * x | 3 => b * y | _ => c * z
      exact poly_eq env
        (RExpr.var 0 * (RExpr.var 1 * RExpr.var 2) + RExpr.var 0 * (RExpr.var 1 * RExpr.var 3) +
         RExpr.var 0 * (RExpr.var 1 * RExpr.var 4))
        (RExpr.var 0 * (RExpr.var 1 * (RExpr.var 2 + RExpr.var 3 + RExpr.var 4))) rfl
    have hperm1 : (d1 * d0 * d2) * (d1 * d0 * d2) = (d0 * d1 * d2) * (d0 * d1 * d2) := by
      let env : Nat → Int | 0 => d0 | 1 => d1 | _ => d2
      exact poly_eq env
        ((RExpr.var 1 * RExpr.var 0 * RExpr.var 2) * (RExpr.var 1 * RExpr.var 0 * RExpr.var 2))
        ((RExpr.var 0 * RExpr.var 1 * RExpr.var 2) * (RExpr.var 0 * RExpr.var 1 * RExpr.var 2)) rfl
    have hperm2 : (d2 * d0 * d1) * (d2 * d0 * d1) = (d0 * d1 * d2) * (d0 * d1 * d2) := by
      let env : Nat → Int | 0 => d0 | 1 => d1 | _ => d2
      exact poly_eq env
        ((RExpr.var 2 * RExpr.var 0 * RExpr.var 1) * (RExpr.var 2 * RExpr.var 0 * RExpr.var 1))
        ((RExpr.var 0 * RExpr.var 1 * RExpr.var 2) * (RExpr.var 0 * RExpr.var 1 * RExpr.var 2)) rfl
    unfold quadAdj3 quad3 dot3 matVec3 dyadicVec3
    dsimp only
    rw [ha00, ha01, ha02, ha11, ha12, ha22]
    have hr0 := hrow d0 d1 d2 (adj3 S).s00 (adj3 S).s01 (adj3 S).s02 r.x r.y r.z
    have hr1 : (d1 * r.y) * (((d0 * d2) * (d1 * d2) * (adj3 S).s01) * (d0 * r.x) +
                             ((d0 * d2) * (d0 * d2) * (adj3 S).s11) * (d1 * r.y) +
                             ((d0 * d1) * (d0 * d2) * (adj3 S).s12) * (d2 * r.z)) =
        (d0 * d1 * d2) * (d0 * d1 * d2) * (r.y * ((adj3 S).s01 * r.x + (adj3 S).s11 * r.y + (adj3 S).s12 * r.z)) := by
      have h1' := hrow d1 d0 d2 (adj3 S).s11 (adj3 S).s01 (adj3 S).s12 r.y r.x r.z
      rw [hperm1] at h1'
      have hcomm_l : ((d0 * d2) * (d1 * d2) * (adj3 S).s01) * (d0 * r.x) +
                     ((d0 * d2) * (d0 * d2) * (adj3 S).s11) * (d1 * r.y) +
                     ((d0 * d1) * (d0 * d2) * (adj3 S).s12) * (d2 * r.z) =
                     ((d0 * d2) * (d0 * d2) * (adj3 S).s11) * (d1 * r.y) +
                     ((d1 * d2) * (d0 * d2) * (adj3 S).s01) * (d0 * r.x) +
                     ((d1 * d0) * (d0 * d2) * (adj3 S).s12) * (d2 * r.z) := by
        have hm1 : (d0 * d2) * (d1 * d2) = (d1 * d2) * (d0 * d2) := Int.mul_comm _ _
        have hm2 : d0 * d1 = d1 * d0 := Int.mul_comm _ _
        rw [hm1, hm2, Int.add_comm (((d1 * d2) * (d0 * d2) * (adj3 S).s01) * (d0 * r.x))]
      have hcomm_r : (adj3 S).s01 * r.x + (adj3 S).s11 * r.y + (adj3 S).s12 * r.z =
                     (adj3 S).s11 * r.y + (adj3 S).s01 * r.x + (adj3 S).s12 * r.z := by
        rw [Int.add_comm ((adj3 S).s01 * r.x)]
      rw [hcomm_l, hcomm_r]
      exact h1'
    have hr2 : (d2 * r.z) * (((d0 * d1) * (d1 * d2) * (adj3 S).s02) * (d0 * r.x) +
                             ((d0 * d1) * (d0 * d2) * (adj3 S).s12) * (d1 * r.y) +
                             ((d0 * d1) * (d0 * d1) * (adj3 S).s22) * (d2 * r.z)) =
        (d0 * d1 * d2) * (d0 * d1 * d2) * (r.z * ((adj3 S).s02 * r.x + (adj3 S).s12 * r.y + (adj3 S).s22 * r.z)) := by
      have h2' := hrow d2 d0 d1 (adj3 S).s22 (adj3 S).s02 (adj3 S).s12 r.z r.x r.y
      rw [hperm2] at h2'
      have hcomm_l : ((d0 * d1) * (d1 * d2) * (adj3 S).s02) * (d0 * r.x) +
                     ((d0 * d1) * (d0 * d2) * (adj3 S).s12) * (d1 * r.y) +
                     ((d0 * d1) * (d0 * d1) * (adj3 S).s22) * (d2 * r.z) =
                     ((d0 * d1) * (d0 * d1) * (adj3 S).s22) * (d2 * r.z) +
                     ((d2 * d1) * (d0 * d1) * (adj3 S).s02) * (d0 * r.x) +
                     ((d2 * d0) * (d0 * d1) * (adj3 S).s12) * (d1 * r.y) := by
        have hm1 : (d0 * d1) * (d1 * d2) = (d2 * d1) * (d0 * d1) := by
          rw [Int.mul_comm d1 d2, Int.mul_comm (d0 * d1) (d2 * d1)]
        have hm2 : (d0 * d1) * (d0 * d2) = (d2 * d0) * (d0 * d1) := by
          rw [Int.mul_comm d0 d2, Int.mul_comm (d0 * d1) (d2 * d0)]
        rw [hm1, hm2]
        let env : Nat → Int
          | 0 => ((d2 * d1) * (d0 * d1) * (adj3 S).s02) * (d0 * r.x)
          | 1 => ((d2 * d0) * (d0 * d1) * (adj3 S).s12) * (d1 * r.y)
          | _ => ((d0 * d1) * (d0 * d1) * (adj3 S).s22) * (d2 * r.z)
        exact poly_eq env
          (RExpr.var 0 + RExpr.var 1 + RExpr.var 2)
          (RExpr.var 2 + RExpr.var 0 + RExpr.var 1) rfl
      have hcomm_r : (adj3 S).s02 * r.x + (adj3 S).s12 * r.y + (adj3 S).s22 * r.z =
                     (adj3 S).s22 * r.z + (adj3 S).s02 * r.x + (adj3 S).s12 * r.y := by
        let env : Nat → Int
          | 0 => (adj3 S).s02 * r.x | 1 => (adj3 S).s12 * r.y | _ => (adj3 S).s22 * r.z
        exact poly_eq env
          (RExpr.var 0 + RExpr.var 1 + RExpr.var 2)
          (RExpr.var 2 + RExpr.var 0 + RExpr.var 1) rfl
      rw [hcomm_l, hcomm_r]
      exact h2'
    rw [hr0, hr1, hr2]
    let k := (d0 * d1 * d2) * (d0 * d1 * d2)
    let t0 := r.x * ((adj3 S).s00 * r.x + (adj3 S).s01 * r.y + (adj3 S).s02 * r.z)
    let t1 := r.y * ((adj3 S).s01 * r.x + (adj3 S).s11 * r.y + (adj3 S).s12 * r.z)
    let t2 := r.z * ((adj3 S).s02 * r.x + (adj3 S).s12 * r.y + (adj3 S).s22 * r.z)
    let env : Nat → Int | 0 => k | 1 => t0 | 2 => t1 | _ => t2
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 1 + RExpr.var 0 * RExpr.var 2 + RExpr.var 0 * RExpr.var 3)
      (RExpr.var 0 * (RExpr.var 1 + RExpr.var 2 + RExpr.var 3)) rfl
  have hcomb : comb3 v (dyadicSym3 d0 d1 d2 S1) u (dyadicSym3 d0 d1 d2 S2) =
      dyadicSym3 d0 d1 d2 (comb3 v S1 u S2) := by
    unfold comb3 dyadicSym3
    have h0 : ∀ a b k : Int, v * (k * a) + u * (k * b) = k * (v * a + u * b) := by
      intro a b k
      let env : Nat → Int | 0 => v | 1 => u | 2 => a | 3 => b | _ => k
      exact poly_eq env
        (RExpr.var 0 * (RExpr.var 4 * RExpr.var 2) + RExpr.var 1 * (RExpr.var 4 * RExpr.var 3))
        (RExpr.var 4 * (RExpr.var 0 * RExpr.var 2 + RExpr.var 1 * RExpr.var 3))
        rfl
    simp only [h0]
  refine ⟨hdet S1, hquad S1, ?_⟩
  unfold pencilF3
  dsimp only
  rw [hcomb, hdet (comb3 v S1 u S2), hquad (comb3 v S1 u S2)]
  let D2 := (d0 * d1 * d2) * (d0 * d1 * d2)
  let q := quadAdj3 (comb3 v S1 u S2) r
  let d := det3 (comb3 v S1 u S2)
  let env : Nat → Int | 0 => u | 1 => v | 2 => D2 | 3 => q | _ => d
  exact poly_eq env
    (RExpr.var 0 * RExpr.var 1 * (RExpr.var 2 * RExpr.var 3) - (RExpr.var 0 + RExpr.var 1) * (RExpr.var 2 * RExpr.var 4))
    (RExpr.var 2 * (RExpr.var 0 * RExpr.var 1 * RExpr.var 3 - (RExpr.var 0 + RExpr.var 1) * RExpr.var 4))
    rfl

private theorem adj3_swap01 (S : Sym3) : adj3 (swap01Sym3 S) = swap01Sym3 (adj3 S) := by
  unfold adj3 swap01Sym3
  dsimp only
  have h1 : S.s12 * S.s02 - S.s01 * S.s22 = S.s02 * S.s12 - S.s01 * S.s22 := by rw [Int.mul_comm S.s12 S.s02]
  have h2 : S.s01 * S.s02 - S.s12 * S.s00 = S.s01 * S.s02 - S.s00 * S.s12 := by rw [Int.mul_comm S.s12 S.s00]
  have h3 : S.s01 * S.s12 - S.s11 * S.s02 = S.s01 * S.s12 - S.s02 * S.s11 := by rw [Int.mul_comm S.s11 S.s02]
  have h4 : S.s11 * S.s00 - S.s01 * S.s01 = S.s00 * S.s11 - S.s01 * S.s01 := by rw [Int.mul_comm S.s11 S.s00]
  rw [h1, h2, h3, h4]

private theorem adj3_swap12 (S : Sym3) : adj3 (swap12Sym3 S) = swap12Sym3 (adj3 S) := by
  unfold adj3 swap12Sym3
  dsimp only
  have h1 : S.s22 * S.s11 - S.s12 * S.s12 = S.s11 * S.s22 - S.s12 * S.s12 := by rw [Int.mul_comm S.s22 S.s11]
  have h2 : S.s01 * S.s12 - S.s02 * S.s11 = S.s01 * S.s12 - S.s02 * S.s11 := rfl
  have h3 : S.s02 * S.s12 - S.s01 * S.s22 = S.s02 * S.s12 - S.s01 * S.s22 := rfl
  have h4 : S.s02 * S.s01 - S.s00 * S.s12 = S.s01 * S.s02 - S.s00 * S.s12 := by rw [Int.mul_comm S.s02 S.s01]
  rw [h1, h4]

private theorem quad3_swap01 (A : Sym3) (r : Vec3) : quad3 (swap01Sym3 A) (swap01Vec3 r) = quad3 A r := by
  let env := envS A r
  let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
  let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
  let rx := RExpr.var 6; let ry := RExpr.var 7; let rz := RExpr.var 8
  exact poly_eq env
    (rQuad3 s11 s01 s12 s00 s02 s22 ry rx rz)
    (rQuad3 s00 s01 s02 s11 s12 s22 rx ry rz) rfl

private theorem quad3_swap12 (A : Sym3) (r : Vec3) : quad3 (swap12Sym3 A) (swap12Vec3 r) = quad3 A r := by
  let env := envS A r
  let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
  let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
  let rx := RExpr.var 6; let ry := RExpr.var 7; let rz := RExpr.var 8
  exact poly_eq env
    (rQuad3 s00 s02 s01 s22 s12 s11 rx rz ry)
    (rQuad3 s00 s01 s02 s11 s12 s22 rx ry rz) rfl

/-- Theorem 26: Exact S3 frame-permutation invariance (generated by transpositions (0 1) and (1 2)). -/
theorem s3_permutations_det3_quad3_invariant (u v : Int) (S1 S2 : Sym3) (r : Vec3) :
    (det3 (swap01Sym3 S1) = det3 S1 ∧
      quadAdj3 (swap01Sym3 S1) (swap01Vec3 r) = quadAdj3 S1 r ∧
      pencilF3 u v (swap01Sym3 S1) (swap01Sym3 S2) (swap01Vec3 r) = pencilF3 u v S1 S2 r) ∧
    (det3 (swap12Sym3 S1) = det3 S1 ∧
      quadAdj3 (swap12Sym3 S1) (swap12Vec3 r) = quadAdj3 S1 r ∧
      pencilF3 u v (swap12Sym3 S1) (swap12Sym3 S2) (swap12Vec3 r) = pencilF3 u v S1 S2 r) := by
  have hd01 : ∀ S : Sym3, det3 (swap01Sym3 S) = det3 S := by
    intro S
    let env := envS S r
    let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
    let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
    exact poly_eq env (rDet3 s11 s01 s12 s00 s02 s22) (rDet3 s00 s01 s02 s11 s12 s22) rfl
  have hq01 : ∀ S : Sym3, quadAdj3 (swap01Sym3 S) (swap01Vec3 r) = quadAdj3 S r := by
    intro S
    unfold quadAdj3
    rw [adj3_swap01, quad3_swap01]
  have hc01 : comb3 v (swap01Sym3 S1) u (swap01Sym3 S2) = swap01Sym3 (comb3 v S1 u S2) := rfl
  have hd12 : ∀ S : Sym3, det3 (swap12Sym3 S) = det3 S := by
    intro S
    let env := envS S r
    let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
    let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
    exact poly_eq env (rDet3 s00 s02 s01 s22 s12 s11) (rDet3 s00 s01 s02 s11 s12 s22) rfl
  have hq12 : ∀ S : Sym3, quadAdj3 (swap12Sym3 S) (swap12Vec3 r) = quadAdj3 S r := by
    intro S
    unfold quadAdj3
    rw [adj3_swap12, quad3_swap12]
  have hc12 : comb3 v (swap12Sym3 S1) u (swap12Sym3 S2) = swap12Sym3 (comb3 v S1 u S2) := rfl
  refine ⟨⟨hd01 S1, hq01 S1, ?_⟩, ⟨hd12 S1, hq12 S1, ?_⟩⟩
  · unfold pencilF3
    dsimp only
    rw [hc01, hd01 (comb3 v S1 u S2), hq01 (comb3 v S1 u S2)]
  · unfold pencilF3
    dsimp only
    rw [hc12, hd12 (comb3 v S1 u S2), hq12 (comb3 v S1 u S2)]

/- Private abstract linear-algebra lemmas for the 3D Rimon-Boyd Primal-Dual theorem -/

private theorem dot3_symm (a b : Vec3) : dot3 a b = dot3 b a := by
  let env : Nat → Int | 0 => a.x | 1 => a.y | 2 => a.z | 3 => b.x | 4 => b.y | _ => b.z
  exact poly_eq env
    (RExpr.var 0 * RExpr.var 3 + RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5)
    (RExpr.var 3 * RExpr.var 0 + RExpr.var 4 * RExpr.var 1 + RExpr.var 5 * RExpr.var 2)
    rfl

private theorem dot3_add_left (a b c : Vec3) : dot3 (add3 a b) c = dot3 a c + dot3 b c := by
  let env : Nat → Int
    | 0 => a.x | 1 => a.y | 2 => a.z | 3 => b.x | 4 => b.y | 5 => b.z
    | 6 => c.x | 7 => c.y | _ => c.z
  exact poly_eq env
    ((RExpr.var 0 + RExpr.var 3) * RExpr.var 6 + (RExpr.var 1 + RExpr.var 4) * RExpr.var 7 +
      (RExpr.var 2 + RExpr.var 5) * RExpr.var 8)
    ((RExpr.var 0 * RExpr.var 6 + RExpr.var 1 * RExpr.var 7 + RExpr.var 2 * RExpr.var 8) +
      (RExpr.var 3 * RExpr.var 6 + RExpr.var 4 * RExpr.var 7 + RExpr.var 5 * RExpr.var 8))
    rfl

private theorem dot3_add_right (a b c : Vec3) : dot3 a (add3 b c) = dot3 a b + dot3 a c := by
  rw [dot3_symm, dot3_add_left, dot3_symm b a, dot3_symm c a]

private theorem dot3_sub_left (a b c : Vec3) : dot3 (sub3 a b) c = dot3 a c - dot3 b c := by
  let env : Nat → Int
    | 0 => a.x | 1 => a.y | 2 => a.z | 3 => b.x | 4 => b.y | 5 => b.z
    | 6 => c.x | 7 => c.y | _ => c.z
  exact poly_eq env
    ((RExpr.var 0 - RExpr.var 3) * RExpr.var 6 + (RExpr.var 1 - RExpr.var 4) * RExpr.var 7 +
      (RExpr.var 2 - RExpr.var 5) * RExpr.var 8)
    ((RExpr.var 0 * RExpr.var 6 + RExpr.var 1 * RExpr.var 7 + RExpr.var 2 * RExpr.var 8) -
      (RExpr.var 3 * RExpr.var 6 + RExpr.var 4 * RExpr.var 7 + RExpr.var 5 * RExpr.var 8))
    rfl

private theorem dot3_sub_right (a b c : Vec3) : dot3 a (sub3 b c) = dot3 a b - dot3 a c := by
  rw [dot3_symm, dot3_sub_left, dot3_symm b a, dot3_symm c a]

private theorem dot3_scale_left (k : Int) (a b : Vec3) : dot3 (scale3 k a) b = k * dot3 a b := by
  let env : Nat → Int | 0 => k | 1 => a.x | 2 => a.y | 3 => a.z | 4 => b.x | 5 => b.y | _ => b.z
  exact poly_eq env
    ((RExpr.var 0 * RExpr.var 1) * RExpr.var 4 + (RExpr.var 0 * RExpr.var 2) * RExpr.var 5 +
      (RExpr.var 0 * RExpr.var 3) * RExpr.var 6)
    (RExpr.var 0 * (RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5 + RExpr.var 3 * RExpr.var 6))
    rfl

private theorem dot3_scale_right (k : Int) (a b : Vec3) : dot3 a (scale3 k b) = k * dot3 a b := by
  rw [dot3_symm, dot3_scale_left, dot3_symm]

private theorem matVec3_symm_dot (S : Sym3) (a b : Vec3) :
    dot3 a (matVec3 S b) = dot3 b (matVec3 S a) := by
  let env : Nat → Int
    | 0 => S.s00 | 1 => S.s01 | 2 => S.s02 | 3 => S.s11 | 4 => S.s12 | 5 => S.s22
    | 6 => a.x | 7 => a.y | 8 => a.z | 9 => b.x | 10 => b.y | _ => b.z
  let s00 := RExpr.var 0; let s01 := RExpr.var 1; let s02 := RExpr.var 2
  let s11 := RExpr.var 3; let s12 := RExpr.var 4; let s22 := RExpr.var 5
  let ax := RExpr.var 6; let ay := RExpr.var 7; let az := RExpr.var 8
  let bx := RExpr.var 9; let by_ := RExpr.var 10; let bz := RExpr.var 11
  exact poly_eq env
    (ax * (s00 * bx + s01 * by_ + s02 * bz) + ay * (s01 * bx + s11 * by_ + s12 * bz) +
      az * (s02 * bx + s12 * by_ + s22 * bz))
    (bx * (s00 * ax + s01 * ay + s02 * az) + by_ * (s01 * ax + s11 * ay + s12 * az) +
      bz * (s02 * ax + s12 * ay + s22 * az))
    rfl

private theorem matVec3_add (S : Sym3) (a b : Vec3) :
    matVec3 S (add3 a b) = add3 (matVec3 S a) (matVec3 S b) := by
  unfold matVec3 add3
  have h : ∀ s0 s1 s2 ax ay az bx by_ bz : Int,
      s0 * (ax + bx) + s1 * (ay + by_) + s2 * (az + bz) =
      (s0 * ax + s1 * ay + s2 * az) + (s0 * bx + s1 * by_ + s2 * bz) := by
    intro s0 s1 s2 ax ay az bx by_ bz
    let env : Nat → Int
      | 0 => s0 | 1 => s1 | 2 => s2 | 3 => ax | 4 => ay | 5 => az | 6 => bx | 7 => by_ | _ => bz
    exact poly_eq env
      (RExpr.var 0 * (RExpr.var 3 + RExpr.var 6) + RExpr.var 1 * (RExpr.var 4 + RExpr.var 7) +
        RExpr.var 2 * (RExpr.var 5 + RExpr.var 8))
      ((RExpr.var 0 * RExpr.var 3 + RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5) +
        (RExpr.var 0 * RExpr.var 6 + RExpr.var 1 * RExpr.var 7 + RExpr.var 2 * RExpr.var 8))
      rfl
  simp only [h]

private theorem matVec3_sub (S : Sym3) (a b : Vec3) :
    matVec3 S (sub3 a b) = sub3 (matVec3 S a) (matVec3 S b) := by
  unfold matVec3 sub3
  have h : ∀ s0 s1 s2 ax ay az bx by_ bz : Int,
      s0 * (ax - bx) + s1 * (ay - by_) + s2 * (az - bz) =
      (s0 * ax + s1 * ay + s2 * az) - (s0 * bx + s1 * by_ + s2 * bz) := by
    intro s0 s1 s2 ax ay az bx by_ bz
    let env : Nat → Int
      | 0 => s0 | 1 => s1 | 2 => s2 | 3 => ax | 4 => ay | 5 => az | 6 => bx | 7 => by_ | _ => bz
    exact poly_eq env
      (RExpr.var 0 * (RExpr.var 3 - RExpr.var 6) + RExpr.var 1 * (RExpr.var 4 - RExpr.var 7) +
        RExpr.var 2 * (RExpr.var 5 - RExpr.var 8))
      ((RExpr.var 0 * RExpr.var 3 + RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5) -
        (RExpr.var 0 * RExpr.var 6 + RExpr.var 1 * RExpr.var 7 + RExpr.var 2 * RExpr.var 8))
      rfl
  simp only [h]

private theorem matVec3_scale (S : Sym3) (k : Int) (v : Vec3) :
    matVec3 S (scale3 k v) = scale3 k (matVec3 S v) := by
  unfold matVec3 scale3
  have h : ∀ s0 s1 s2 x y z : Int,
      s0 * (k * x) + s1 * (k * y) + s2 * (k * z) = k * (s0 * x + s1 * y + s2 * z) := by
    intro s0 s1 s2 x y z
    let env : Nat → Int | 0 => k | 1 => s0 | 2 => s1 | 3 => s2 | 4 => x | 5 => y | _ => z
    exact poly_eq env
      (RExpr.var 1 * (RExpr.var 0 * RExpr.var 4) + RExpr.var 2 * (RExpr.var 0 * RExpr.var 5) +
        RExpr.var 3 * (RExpr.var 0 * RExpr.var 6))
      (RExpr.var 0 * (RExpr.var 1 * RExpr.var 4 + RExpr.var 2 * RExpr.var 5 + RExpr.var 3 * RExpr.var 6))
      rfl
  simp only [h]

private theorem matVec3_comb (c1 : Int) (S1 : Sym3) (c2 : Int) (S2 : Sym3) (v : Vec3) :
    matVec3 (comb3 c1 S1 c2 S2) v = add3 (scale3 c1 (matVec3 S1 v)) (scale3 c2 (matVec3 S2 v)) := by
  unfold matVec3 comb3 add3 scale3
  have h : ∀ a0 a1 a2 b0 b1 b2 x y z : Int,
      (c1 * a0 + c2 * b0) * x + (c1 * a1 + c2 * b1) * y + (c1 * a2 + c2 * b2) * z =
      c1 * (a0 * x + a1 * y + a2 * z) + c2 * (b0 * x + b1 * y + b2 * z) := by
    intro a0 a1 a2 b0 b1 b2 x y z
    let env : Nat → Int
      | 0 => c1 | 1 => c2 | 2 => a0 | 3 => a1 | 4 => a2 | 5 => b0 | 6 => b1 | 7 => b2
      | 8 => x | 9 => y | _ => z
    exact poly_eq env
      ((RExpr.var 0 * RExpr.var 2 + RExpr.var 1 * RExpr.var 5) * RExpr.var 8 +
       (RExpr.var 0 * RExpr.var 3 + RExpr.var 1 * RExpr.var 6) * RExpr.var 9 +
       (RExpr.var 0 * RExpr.var 4 + RExpr.var 1 * RExpr.var 7) * RExpr.var 10)
      (RExpr.var 0 * (RExpr.var 2 * RExpr.var 8 + RExpr.var 3 * RExpr.var 9 + RExpr.var 4 * RExpr.var 10) +
       RExpr.var 1 * (RExpr.var 5 * RExpr.var 8 + RExpr.var 6 * RExpr.var 9 + RExpr.var 7 * RExpr.var 10))
      rfl
  simp only [h]

private theorem quad3_scale (S : Sym3) (k : Int) (v : Vec3) :
    quad3 S (scale3 k v) = k * k * quad3 S v := by
  unfold quad3
  rw [matVec3_scale, dot3_scale_left, dot3_scale_right, Int.mul_assoc]

private theorem quad3_add (S : Sym3) (a b : Vec3) :
    quad3 S (add3 a b) = quad3 S a + 2 * dot3 a (matVec3 S b) + quad3 S b := by
  unfold quad3
  rw [matVec3_add, dot3_add_left, dot3_add_right, dot3_add_right, matVec3_symm_dot S b a]
  let env : Nat → Int
    | 0 => dot3 a (matVec3 S a) | 1 => dot3 a (matVec3 S b) | _ => dot3 b (matVec3 S b)
  exact poly_eq env
    ((RExpr.var 0 + RExpr.var 1) + (RExpr.var 1 + RExpr.var 2))
    (RExpr.var 0 + 2 * RExpr.var 1 + RExpr.var 2)
    rfl

private theorem quad3_sub (S : Sym3) (a b : Vec3) :
    quad3 S (sub3 a b) = quad3 S a - 2 * dot3 a (matVec3 S b) + quad3 S b := by
  unfold quad3
  rw [matVec3_sub, dot3_sub_left, dot3_sub_right, dot3_sub_right, matVec3_symm_dot S b a]
  let env : Nat → Int
    | 0 => dot3 a (matVec3 S a) | 1 => dot3 a (matVec3 S b) | _ => dot3 b (matVec3 S b)
  exact poly_eq env
    ((RExpr.var 0 - RExpr.var 1) - (RExpr.var 1 - RExpr.var 2))
    (RExpr.var 0 - 2 * RExpr.var 1 + RExpr.var 2)
    rfl

private theorem vec3_add_sub_cancel (a b : Vec3) : add3 (sub3 a b) b = a := by
  cases a with | mk ax ay az =>
  cases b with | mk bx by_ bz =>
    unfold add3 sub3
    simp only [Int.sub_add_cancel]

private theorem vec3_decomp_shifted (z r w1 w2 : Vec3) (dP : Int)
    (hsum : add3 w1 w2 = scale3 dP r) :
    scale3 dP (sub3 z r) = sub3 (sub3 (scale3 dP z) w1) w2 := by
  cases z with | mk zx zy zz =>
  cases r with | mk rx ry rz =>
  cases w1 with | mk x1 y1 z1 =>
  cases w2 with | mk x2 y2 z2 =>
    unfold add3 scale3 at hsum
    injection hsum with hx hy hz
    unfold scale3 sub3
    have h1 : dP * (zx - rx) = dP * zx - x1 - x2 := by
      have hr : dP * rx = x1 + x2 := hx.symm
      rw [Int.mul_sub, hr]
      let env : Nat → Int | 0 => dP * zx | 1 => x1 | _ => x2
      exact poly_eq env (RExpr.var 0 - (RExpr.var 1 + RExpr.var 2)) (RExpr.var 0 - RExpr.var 1 - RExpr.var 2) rfl
    have h2 : dP * (zy - ry) = dP * zy - y1 - y2 := by
      have hr : dP * ry = y1 + y2 := hy.symm
      rw [Int.mul_sub, hr]
      let env : Nat → Int | 0 => dP * zy | 1 => y1 | _ => y2
      exact poly_eq env (RExpr.var 0 - (RExpr.var 1 + RExpr.var 2)) (RExpr.var 0 - RExpr.var 1 - RExpr.var 2) rfl
    have h3 : dP * (zz - rz) = dP * zz - z1 - z2 := by
      have hr : dP * rz = z1 + z2 := hz.symm
      rw [Int.mul_sub, hr]
      let env : Nat → Int | 0 => dP * zz | 1 => z1 | _ => z2
      exact poly_eq env (RExpr.var 0 - (RExpr.var 1 + RExpr.var 2)) (RExpr.var 0 - RExpr.var 1 - RExpr.var 2) rfl
    rw [h1, h2, h3]

/-- Theorem 27: Exact 3D Rimon-Boyd / Alfano Primal-Dual identity and refutation certificate.
    Any common overlap point z in E_1 cap E_2 forces pencilF3(u, v, S1, S2, r) <= 0 for all u, v > 0. -/
theorem primal_ellipsoid_overlap_refutes_dual {u v : Int} {S1 S2 : Sym3} {r z : Vec3}
    (hu : 0 < u) (hv : 0 < v)
    (h1a : 0 < S1.s00) (h1b : 0 < S1.s00 * S1.s11 - S1.s01 * S1.s01) (h1c : 0 < det3 S1)
    (h2a : 0 < S2.s00) (h2b : 0 < S2.s00 * S2.s11 - S2.s01 * S2.s01) (h2c : 0 < det3 S2)
    (hPd : 0 < det3 (comb3 v S1 u S2))
    (hz1 : quadAdj3 S1 z ≤ det3 S1)
    (hz2 : quadAdj3 S2 (sub3 z r) ≤ det3 S2) :
    pencilF3 u v S1 S2 r ≤ 0 := by
  let P := comb3 v S1 u S2
  let d1 := det3 S1
  let d2 := det3 S2
  let dP := det3 P
  let w := matVec3 (adj3 P) r
  let w1 := scale3 v (matVec3 S1 w)
  let w2 := scale3 u (matVec3 S2 w)
  let e := sub3 (scale3 dP z) w1
  -- Step 1: P * w = dP * r => w1 + w2 = dP * r
  have hPw : matVec3 P w = scale3 dP r := (sym3_mul_adj_eq_det_id P r).1
  have hsum_w : add3 w1 w2 = scale3 dP r := by
    have hcomb := matVec3_comb v S1 u S2 w
    rw [← hcomb]
    exact hPw
  -- Step 2: Decompose dP * z = e + w1 and dP * (z - r) = e - w2
  have hdz1 : scale3 dP z = add3 e w1 := (vec3_add_sub_cancel (scale3 dP z) w1).symm
  have hdz2 : scale3 dP (sub3 z r) = sub3 e w2 := vec3_decomp_shifted z r w1 w2 dP hsum_w
  -- Step 3: Action of adj(S1) on w1 and adj(S2) on w2
  have hadj1 : matVec3 (adj3 S1) w1 = scale3 (v * d1) w := by
    change matVec3 (adj3 S1) (scale3 v (matVec3 S1 w)) = scale3 (v * d1) w
    rw [matVec3_scale, sym3_adj_mul_eq_det_id S1 w]
    cases w with | mk wx wy wz =>
      unfold scale3
      simp only [Int.mul_assoc]
      rfl
  have hadj2 : matVec3 (adj3 S2) w2 = scale3 (u * d2) w := by
    change matVec3 (adj3 S2) (scale3 u (matVec3 S2 w)) = scale3 (u * d2) w
    rw [matVec3_scale, sym3_adj_mul_eq_det_id S2 w]
    cases w with | mk wx wy wz =>
      unfold scale3
      simp only [Int.mul_assoc]
      rfl
  -- Step 4: Expand dP^2 * quadAdj3(S1, z) and dP^2 * quadAdj3(S2, z - r)
  have hq1 : dP * dP * quadAdj3 S1 z =
      quadAdj3 S1 e + 2 * (v * d1 * dot3 e w) + (v * d1 * dot3 w1 w) := by
    have hs := (quad3_scale (adj3 S1) dP z).symm
    change dP * dP * quad3 (adj3 S1) z = _
    rw [hs, hdz1, quad3_add]
    unfold quadAdj3 quad3
    rw [hadj1, dot3_scale_right, dot3_scale_right]
  have hq2 : dP * dP * quadAdj3 S2 (sub3 z r) =
      quadAdj3 S2 e - 2 * (u * d2 * dot3 e w) + (u * d2 * dot3 w2 w) := by
    have hs := (quad3_scale (adj3 S2) dP (sub3 z r)).symm
    change dP * dP * quad3 (adj3 S2) (sub3 z r) = _
    rw [hs, hdz2, quad3_sub]
    unfold quadAdj3 quad3
    rw [hadj2, dot3_scale_right, dot3_scale_right]
  -- Step 5: Combine the two constant terms via w1 + w2 = dP * r
  have hdot_sum : dot3 w1 w + dot3 w2 w = dP * quadAdj3 P r := by
    rw [← dot3_add_left, hsum_w, dot3_scale_left]
    rfl
  -- Step 6: Exact completing-the-square algebraic identity
  have hmaster :
      u * d2 * (dP * dP * quadAdj3 S1 z) + v * d1 * (dP * dP * quadAdj3 S2 (sub3 z r)) =
      u * d2 * quadAdj3 S1 e + v * d1 * quadAdj3 S2 e + u * v * d1 * d2 * (dP * quadAdj3 P r) := by
    rw [hq1, hq2, ← hdot_sum]
    let env : Nat → Int
      | 0 => u | 1 => v | 2 => d1 | 3 => d2
      | 4 => quadAdj3 S1 e | 5 => quadAdj3 S2 e
      | 6 => dot3 e w | 7 => dot3 w1 w | _ => dot3 w2 w
    let vu := RExpr.var 0; let vv := RExpr.var 1; let vd1 := RExpr.var 2; let vd2 := RExpr.var 3
    let qe1 := RExpr.var 4; let qe2 := RExpr.var 5
    let dew := RExpr.var 6; let dw1 := RExpr.var 7; let dw2 := RExpr.var 8
    exact poly_eq env
      (vu * vd2 * (qe1 + 2 * (vv * vd1 * dew) + (vv * vd1 * dw1)) +
       vv * vd1 * (qe2 - 2 * (vu * vd2 * dew) + (vu * vd2 * dw2)))
      (vu * vd2 * qe1 + vv * vd1 * qe2 + vu * vv * vd1 * vd2 * (dw1 + dw2))
      rfl
  -- Step 7: Upper bound LHS using overlap hypotheses hz1, hz2
  have hdp2 : 0 < dP * dP := Int.mul_pos hPd hPd
  have h_ud2 : 0 < u * d2 := Int.mul_pos hu h2c
  have h_vd1 : 0 < v * d1 := Int.mul_pos hv h1c
  have hle1 : u * d2 * (dP * dP * quadAdj3 S1 z) ≤ u * d2 * (dP * dP * d1) :=
    int_mul_le_mul_of_pos_left h_ud2 (int_mul_le_mul_of_pos_left hdp2 hz1)
  have hle2 : v * d1 * (dP * dP * quadAdj3 S2 (sub3 z r)) ≤ v * d1 * (dP * dP * d2) :=
    int_mul_le_mul_of_pos_left h_vd1 (int_mul_le_mul_of_pos_left hdp2 hz2)
  have hupper : u * d2 * (dP * dP * quadAdj3 S1 z) + v * d1 * (dP * dP * quadAdj3 S2 (sub3 z r)) ≤
      (u + v) * d1 * d2 * (dP * dP) := by
    have hsum_le := Int.add_le_add hle1 hle2
    have hrhs_eq : u * d2 * (dP * dP * d1) + v * d1 * (dP * dP * d2) =
        (u + v) * d1 * d2 * (dP * dP) := by
      let env : Nat → Int | 0 => u | 1 => v | 2 => d1 | 3 => d2 | _ => dP
      exact poly_eq env
        (RExpr.var 0 * RExpr.var 3 * (RExpr.var 4 * RExpr.var 4 * RExpr.var 2) +
         RExpr.var 1 * RExpr.var 2 * (RExpr.var 4 * RExpr.var 4 * RExpr.var 3))
        ((RExpr.var 0 + RExpr.var 1) * RExpr.var 2 * RExpr.var 3 * (RExpr.var 4 * RExpr.var 4))
        rfl
    rw [hrhs_eq] at hsum_le
    exact hsum_le
  -- Step 8: Lower bound RHS via Sylvester PSD of adj(S1) and adj(S2)
  have hqe1 : 0 ≤ quadAdj3 S1 e := sylvester3_adj_quad_nonneg h1a h1b h1c e
  have hqe2 : 0 ≤ quadAdj3 S2 e := sylvester3_adj_quad_nonneg h2a h2b h2c e
  have hrem_nn : 0 ≤ u * d2 * quadAdj3 S1 e + v * d1 * quadAdj3 S2 e :=
    int_add_nonneg_of_nonneg (Int.mul_nonneg (Int.le_of_lt h_ud2) hqe1)
                             (Int.mul_nonneg (Int.le_of_lt h_vd1) hqe2)
  have hlower : u * v * d1 * d2 * (dP * quadAdj3 P r) ≤
      u * d2 * quadAdj3 S1 e + v * d1 * quadAdj3 S2 e + u * v * d1 * d2 * (dP * quadAdj3 P r) := by
    have h := Int.add_le_add_right hrem_nn (u * v * d1 * d2 * (dP * quadAdj3 P r))
    rw [Int.zero_add] at h
    exact h
  -- Step 9: Chain inequalities and cancel positive factor d1 * d2 * dP > 0
  rw [hmaster] at hupper
  have hchain := Int.le_trans hlower hupper
  have hfac_pos : 0 < d1 * d2 * dP := Int.mul_pos (Int.mul_pos h1c h2c) hPd
  have hfac_l : u * v * d1 * d2 * (dP * quadAdj3 P r) = (d1 * d2 * dP) * (u * v * quadAdj3 P r) := by
    let env : Nat → Int | 0 => u | 1 => v | 2 => d1 | 3 => d2 | 4 => dP | _ => quadAdj3 P r
    exact poly_eq env
      (RExpr.var 0 * RExpr.var 1 * RExpr.var 2 * RExpr.var 3 * (RExpr.var 4 * RExpr.var 5))
      ((RExpr.var 2 * RExpr.var 3 * RExpr.var 4) * (RExpr.var 0 * RExpr.var 1 * RExpr.var 5))
      rfl
  have hfac_r : (u + v) * d1 * d2 * (dP * dP) = (d1 * d2 * dP) * ((u + v) * dP) := by
    let env : Nat → Int | 0 => u | 1 => v | 2 => d1 | 3 => d2 | _ => dP
    exact poly_eq env
      ((RExpr.var 0 + RExpr.var 1) * RExpr.var 2 * RExpr.var 3 * (RExpr.var 4 * RExpr.var 4))
      ((RExpr.var 2 * RExpr.var 3 * RExpr.var 4) * ((RExpr.var 0 + RExpr.var 1) * RExpr.var 4))
      rfl
  rw [hfac_l, hfac_r] at hchain
  have hle : u * v * quadAdj3 P r ≤ (u + v) * dP := int_le_of_mul_le_mul_pos hfac_pos hchain
  have hsub : 0 ≤ (u + v) * dP - u * v * quadAdj3 P r := int_sub_nonneg_iff.mpr hle
  have hneg : pencilF3 u v S1 S2 r = -((u + v) * dP - u * v * quadAdj3 P r) := by
    unfold pencilF3
    dsimp only
    let env : Nat → Int | 0 => u * v * quadAdj3 P r | _ => (u + v) * dP
    exact poly_eq env (RExpr.var 0 - RExpr.var 1) (-(RExpr.var 1 - RExpr.var 0)) rfl
  rw [hneg]
  exact Int.neg_nonpos_of_nonneg hsub

/-- Theorem 28: Exact 3D Rimon-Boyd / Alfano Dual Ellipsoid Separation Soundness Theorem.
    If pencilF3(u, v, S1, S2, r) > 0 for any u, v > 0 with positive-definite S1, S2, P,
    then the closed ellipsoids E_1 and E_2 are strictly disjoint (no common point z exists). -/
theorem rimon_boyd_dual_separation_sound {u v : Int} {S1 S2 : Sym3} {r : Vec3}
    (hu : 0 < u) (hv : 0 < v)
    (h1a : 0 < S1.s00) (h1b : 0 < S1.s00 * S1.s11 - S1.s01 * S1.s01) (h1c : 0 < det3 S1)
    (h2a : 0 < S2.s00) (h2b : 0 < S2.s00 * S2.s11 - S2.s01 * S2.s01) (h2c : 0 < det3 S2)
    (hPd : 0 < det3 (comb3 v S1 u S2))
    (hsep : 0 < pencilF3 u v S1 S2 r) :
    ∀ z : Vec3, ¬ (quadAdj3 S1 z ≤ det3 S1 ∧ quadAdj3 S2 (sub3 z r) ≤ det3 S2) := by
  intro z ⟨hz1, hz2⟩
  have hle := primal_ellipsoid_overlap_refutes_dual hu hv h1a h1b h1c h2a h2b h2c hPd hz1 hz2
  exact Int.not_le_of_gt hsep hle

end OrbitalConjunctionCerts
