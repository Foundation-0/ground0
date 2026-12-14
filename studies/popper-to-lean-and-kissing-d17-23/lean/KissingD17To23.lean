/-!
# Exact Zero-Float Delsarte–Gegenbauer Kissing-Number Atlas (`d = 17..23`)

Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `native_decide`, zero `sorry`,
zero custom axioms, zero floating point) completing the 22-dimension `d = 3..24`
Delsarte–Gegenbauer kissing-number certificate atlas alongside the `d = 3..16, 24` package.

For every dimension `d ∈ {17, 18, 19, 20, 21, 22, 23}` (`ub = 12218, 17877, 25900, 37974,
56851, 86537, 128095`, including the Odlyzko–Sloane `d = 23` sharpening `128096 -> 128095`),
this module proves inside the Lean 4.36.0 kernel:
1. Exact three-term integer-scaled Gegenbauer polynomials `P_k^(d)(t) = S_k G_k^(d)(t)`
   with kernel-checked normalization `G_k^(d)(1) = 1`.
2. Coefficient normalization `c_0 = 1`, nonnegativity `c_k ≥ 0`, exact evaluation
   `f_d(1) = ∑ c_k`, and exact integer floor `ub_d ≤ f_d(1) < ub_d + 1`.
3. Exact polynomial identity in `ℤ[t]` matching `-f_d(t)` to the exact factored
   sum-of-squares certificate (`R = 0` across all 7 dimensions).
4. Universal rational nonpositivity `∀ p q : ℤ, 0 < q → -q ≤ p → 2*p ≤ q → f_d(p/q) ≤ 0`
   proved algebraically over `ℤ` by induction on the factored terms.
5. Universal Delsarte finite-sum upper-bound theorem `M ≤ ub_d` for any spherical code
   satisfying the Schoenberg PSD sum inequality with pairwise inner products in `[-1, 1/2]`.
-/

namespace PopperLeanKissing.KissingD17To23

/-! ## Exact Integer Polynomial Arithmetic (`List Int`, low-degree first) -/

def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => (c * x) :: polyScale c xs

def polyNeg (xs : List Int) : List Int :=
  polyScale (-1) xs

def polyShift (xs : List Int) : List Int :=
  0 :: xs

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => polyAdd (polyScale x ys) (polyShift (polyMul xs ys))

def polyTrimRev : List Int → List Int
  | [] => []
  | x :: xs => if decide (x = 0) then polyTrimRev xs else x :: xs

def polyNorm (xs : List Int) : List Int :=
  (polyTrimRev xs.reverse).reverse

/-- Exact integer-scaled Gegenbauer polynomials `P_k^(d)(t) = S_k * G_k^(d)(t)`
    where `S_0 = 1, S_1 = 1, S_{k+1} = (k + d - 2) * S_k`. -/
def gegenbauerStep (d : Nat) (k : Nat) (pPrev pCur : List Int) : List Int :=
  let a : Int := Int.ofNat (2 * k + d - 2)
  let b : Int := if k == 1 then -1 else -Int.ofNat (k * (k + d - 3))
  polyAdd (polyShift (polyScale a pCur)) (polyScale b pPrev)

def gegenbauerListAux (d : Nat) : Nat → Nat → List Int → List Int → List (List Int)
  | 0, _, _, _ => []
  | n + 1, k, pPrev, pCur =>
    let pNext := gegenbauerStep d k pPrev pCur
    pNext :: gegenbauerListAux d n (k + 1) pCur pNext

def gegenbauerPolys (d deg : Nat) : List (List Int) :=
  match deg with
  | 0 => [[1]]
  | 1 => [[1], [0, 1]]
  | n + 2 => [1] :: [0, 1] :: gegenbauerListAux d (n + 1) 1 [1] [0, 1]

def gegenbauerDenomsAux (d : Nat) : Nat → Nat → Int → List Int
  | 0, _, _ => []
  | n + 1, k, sCur =>
    let sNext := Int.ofNat (k + d - 2) * sCur
    sNext :: gegenbauerDenomsAux d n (k + 1) sNext

def gegenbauerDenoms (d deg : Nat) : List Int :=
  match deg with
  | 0 => [1]
  | 1 => [1, 1]
  | n + 2 => 1 :: 1 :: gegenbauerDenomsAux d (n + 1) 1 1

/-- Builds `dLhs * f_d(t) ∈ ℤ[t]` from `cScaled[k] = c_k * dLhs` and `S_k`,
    with exact divisibility `cScaled[k] % S_k == 0` verified in `DelsarteCert.Valid`. -/
def combineGegenbauer : List Int → List Int → List (List Int) → List Int
  | [], _, _ => []
  | _, [], _ => []
  | _, _, [] => []
  | cs :: css, sk :: sks, pk :: pks =>
    polyAdd (polyScale (cs / sk) pk) (combineGegenbauer css sks pks)

def delsarteIntPoly (d deg : Nat) (_dLhs : Int) (cScaled : List Int) : List Int :=
  combineGegenbauer cScaled (gegenbauerDenoms d deg) (gegenbauerPolys d deg)

/-- Integer factored polynomial matching `-f_d(t)` up to positive denominator:
    `cNum * ∏(an - ad*t) * ∏(bd*t - bn) * ∏((qd*t - rn)^2 + sn^2)`. -/
def rightLinPoly : List (Int × Int) → List Int
  | [] => [1]
  | (an, ad) :: rest => polyMul [an, -ad] (rightLinPoly rest)

def leftLinPoly : List (Int × Int) → List Int
  | [] => [1]
  | (bn, bd) :: rest => polyMul [-bn, bd] (leftLinPoly rest)

def quadFactorPoly (rn sn qd : Int) : List Int :=
  [rn * rn + sn * sn, -2 * rn * qd, qd * qd]

def quadsPoly : List (Int × Int × Int) → List Int
  | [] => [1]
  | (rn, sn, qd) :: rest => polyMul (quadFactorPoly rn sn qd) (quadsPoly rest)

def factoredIntPoly (cNum : Int) (rlin llin : List (Int × Int))
    (quads : List (Int × Int × Int)) : List Int :=
  polyScale cNum (polyMul (rightLinPoly rlin) (polyMul (leftLinPoly llin) (quadsPoly quads)))

/-! ## Homogeneous Rational Evaluation `q^{deg} * P(p / q)` -/

def evalHomogAux : List Int → Int → Int → Int → Int
  | [], _, _, _ => 0
  | [a], _, _, pPow => a * pPow
  | a :: rest, p, q, pPow =>
    a * pPow * (q ^ rest.length) + evalHomogAux rest p q (pPow * p)

def evalHomog (P : List Int) (p q : Int) : Int :=
  evalHomogAux P p q 1

private theorem int_pow_pos (q : Int) (hq : 0 < q) : ∀ n : Nat, 0 < q ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (int_pow_pos q hq n) hq

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have heq : x * x = (-x) * (-x) := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'

/-! ## Explicit-Degree Homogeneous Evaluation `evalScaled` -/

def evalScaledAux : List Int → Nat → Int → Int → Int → Int
  | [], _, _, _, _ => 0
  | a :: rest, N, p, q, pPow =>
    a * pPow * (q ^ N) + evalScaledAux rest (N - 1) p q (pPow * p)

def evalScaled (P : List Int) (N : Nat) (p q : Int) : Int :=
  evalScaledAux P N p q 1

private theorem evalScaledAux_pPow (P : List Int) (N : Nat) (p q pPow : Int) :
    evalScaledAux P N p q pPow = pPow * evalScaledAux P N p q 1 := by
  induction P generalizing N pPow with
  | nil => simp [evalScaledAux]
  | cons a rest ih =>
    simp only [evalScaledAux]
    rw [ih (N - 1) (pPow * p), ih (N - 1) (1 * p), Int.one_mul, Int.mul_add]
    congr 1
    · rw [Int.mul_one, Int.mul_comm a pPow, Int.mul_assoc]
    · rw [Int.mul_assoc]

private theorem evalScaledAux_succ (P : List Int) (N : Nat) (p q : Int)
    (hlen : P.length ≤ N + 1) :
    evalScaledAux P (N + 1) p q 1 = q * evalScaledAux P N p q 1 := by
  induction P generalizing N with
  | nil => simp [evalScaledAux]
  | cons a rest ih =>
    simp only [evalScaledAux, Int.mul_one, Int.one_mul]
    have hsubN : N + 1 - 1 = N := Nat.add_sub_cancel N 1
    rw [hsubN, evalScaledAux_pPow rest N p q p, evalScaledAux_pPow rest (N - 1) p q p]
    cases N with
    | zero =>
      cases rest with
      | nil =>
        simp [evalScaledAux, Int.pow_succ, Int.mul_comm]
      | cons _ _ =>
        simp at hlen
    | succ M =>
      have hlen' : rest.length ≤ M + 1 := by
        simp only [List.length_cons] at hlen
        exact Nat.le_of_succ_le_succ hlen
      have hsub1 : M + 1 - 1 = M := Nat.add_sub_cancel M 1
      rw [hsub1, ih M hlen']
      rw [Int.mul_add, Int.pow_succ]
      congr 1
      · rw [Int.mul_comm q (a * q ^ (M + 1)), Int.mul_assoc]
      · rw [Int.mul_left_comm]

private theorem evalScaled_add (A B : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyAdd A B) N p q = evalScaled A N p q + evalScaled B N p q := by
  unfold evalScaled
  suffices ∀ pPow, evalScaledAux (polyAdd A B) N p q pPow =
      evalScaledAux A N p q pPow + evalScaledAux B N p q pPow from this 1
  induction A generalizing B N with
  | nil => intro _; simp [polyAdd, evalScaledAux]
  | cons a as ih =>
    intro pPow
    cases B with
    | nil => simp [polyAdd, evalScaledAux]
    | cons b bs =>
      simp only [polyAdd, evalScaledAux]
      rw [ih bs (N - 1) (pPow * p)]
      have h1 : (a + b) * pPow * q ^ N = a * pPow * q ^ N + b * pPow * q ^ N := by
        rw [Int.add_mul, Int.add_mul]
      rw [h1]
      ac_rfl

private theorem evalScaled_scale (c : Int) (P : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyScale c P) N p q = c * evalScaled P N p q := by
  unfold evalScaled
  suffices ∀ pPow, evalScaledAux (polyScale c P) N p q pPow =
      c * evalScaledAux P N p q pPow from this 1
  induction P generalizing N with
  | nil => intro _; simp [polyScale, evalScaledAux]
  | cons a rest ih =>
    intro pPow
    simp only [polyScale, evalScaledAux]
    rw [ih (N - 1) (pPow * p), Int.mul_add]
    congr 1
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private theorem evalScaled_shift (P : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyShift P) (N + 1) p q = p * evalScaled P N p q := by
  unfold evalScaled polyShift
  simp only [evalScaledAux, Int.zero_mul, Int.zero_add, Int.one_mul]
  have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
  rw [hsub]
  exact evalScaledAux_pPow P N p q p

private theorem evalScaled_mul (A B : List Int) (Na Nb : Nat) (p q : Int)
    (hA : A.length ≤ Na + 1) (hB : B.length ≤ Nb + 1) :
    evalScaled (polyMul A B) (Na + Nb) p q =
      evalScaled A Na p q * evalScaled B Nb p q := by
  induction A generalizing Na with
  | nil => simp [polyMul, evalScaled, evalScaledAux]
  | cons a as ih =>
    simp only [polyMul]
    rw [evalScaled_add, evalScaled_scale]
    cases Na with
    | zero =>
      cases as with
      | nil =>
        simp [polyMul, polyShift, evalScaled, evalScaledAux, Int.mul_comm]
      | cons _ _ =>
        simp at hA
    | succ Ma =>
      have hAs : as.length ≤ Ma + 1 := by
        simp only [List.length_cons] at hA
        exact Nat.le_of_succ_le_succ hA
      have hShift : evalScaled (polyShift (polyMul as B)) (Ma + 1 + Nb) p q =
          p * evalScaled (polyMul as B) (Ma + Nb) p q := by
        have heq : Ma + 1 + Nb = (Ma + Nb) + 1 := Nat.succ_add Ma Nb
        rw [heq]
        exact evalScaled_shift (polyMul as B) (Ma + Nb) p q
      rw [hShift, ih Ma hAs]
      have hBpow : ∀ k : Nat, evalScaled B (k + Nb) p q = q ^ k * evalScaled B Nb p q := by
        intro k
        induction k with
        | zero => simp [Int.one_mul]
        | succ m ihm =>
          have hlenB : B.length ≤ (m + Nb) + 1 :=
            Nat.le_trans hB (Nat.add_le_add_right (Nat.le_add_left Nb m) 1)
          have heq : m + 1 + Nb = (m + Nb) + 1 := Nat.succ_add m Nb
          rw [heq]
          unfold evalScaled
          rw [evalScaledAux_succ B (m + Nb) p q hlenB]
          change q * evalScaled B (m + Nb) p q = q ^ (m + 1) * evalScaled B Nb p q
          rw [ihm, Int.pow_succ, Int.mul_comm (q ^ m) q, Int.mul_assoc]
      rw [hBpow (Ma + 1)]
      have hAunfold : evalScaled (a :: as) (Ma + 1) p q =
          a * q ^ (Ma + 1) + p * evalScaled as Ma p q := by
        unfold evalScaled
        simp only [evalScaledAux, Int.mul_one, Int.one_mul]
        have hsub : Ma + 1 - 1 = Ma := Nat.add_sub_cancel Ma 1
        rw [hsub, evalScaledAux_pPow as Ma p q p]
      rw [hAunfold, Int.add_mul]
      congr 1
      · rw [Int.mul_assoc]
      · rw [Int.mul_assoc]

private theorem evalHomog_eq_evalScaled (P : List Int) (p q : Int) :
    evalHomog P p q = evalScaled P (P.length - 1) p q := by
  unfold evalHomog evalScaled
  suffices ∀ pPow, evalHomogAux P p q pPow = evalScaledAux P (P.length - 1) p q pPow from this 1
  induction P with
  | nil => intro _; simp [evalHomogAux, evalScaledAux]
  | cons a rest ih =>
    intro pPow
    cases rest with
    | nil =>
      simp [evalHomogAux, evalScaledAux, Int.mul_one]
    | cons b bs =>
      change a * pPow * q ^ (b :: bs).length + evalHomogAux (b :: bs) p q (pPow * p) =
        a * pPow * q ^ ((a :: b :: bs).length - 1) +
          evalScaledAux (b :: bs) ((a :: b :: bs).length - 1 - 1) p q (pPow * p)
      have h1 : (a :: b :: bs).length - 1 = (b :: bs).length := by simp
      rw [h1, ih (pPow * p)]

private theorem evalScaled_polyNorm (P : List Int) (N : Nat) (p q : Int) :
    evalScaled (polyNorm P) N p q = evalScaled P N p q := by
  have hAppZero : ∀ (L : List Int) (M : Nat) (pPow : Int),
      evalScaledAux (L ++ [0]) M p q pPow = evalScaledAux L M p q pPow := by
    intro L
    induction L with
    | nil => intro M pPow; simp [evalScaledAux]
    | cons x xs ih =>
      intro M pPow
      simp only [List.cons_append, evalScaledAux]
      rw [ih (M - 1) (pPow * p)]
  have hRev : ∀ (R : List Int),
      evalScaled (polyTrimRev R).reverse N p q = evalScaled R.reverse N p q := by
    intro R
    induction R with
    | nil => rfl
    | cons x xs ih =>
      simp only [polyTrimRev]
      cases hx : decide (x = 0)
      · simp
      · have hx0 : x = 0 := of_decide_eq_true hx
        subst hx0
        simp only [↓reduceIte]
        rw [ih]
        simp only [List.reverse_cons]
        unfold evalScaled
        rw [hAppZero]
  simpa [polyNorm] using hRev P.reverse

private theorem polyAdd_len_le (U V : List Int) (n : Nat) (hU : U.length ≤ n) (hV : V.length ≤ n) :
    (polyAdd U V).length ≤ n := by
  induction U generalizing V n with
  | nil => simp [polyAdd]; exact hV
  | cons u us ihU =>
    cases V with
    | nil => simp [polyAdd]; exact hU
    | cons v vs =>
      cases n with
      | zero => cases hU
      | succ m =>
        simp only [polyAdd, List.length_cons]
        exact Nat.succ_le_succ (ihU vs m (Nat.le_of_succ_le_succ hU) (Nat.le_of_succ_le_succ hV))

private theorem polyScale_len (k : Int) (V : List Int) :
    (polyScale k V).length = V.length := by
  induction V with
  | nil => rfl
  | cons _ _ ih => simp [polyScale, ih]

private theorem polyAdd_len_ge_left (U V : List Int) :
    U.length ≤ (polyAdd U V).length := by
  induction U generalizing V with
  | nil => exact Nat.zero_le _
  | cons u us ihU =>
    cases V with
    | nil => exact Nat.le_refl _
    | cons v vs =>
      simp only [polyAdd, List.length_cons]
      exact Nat.succ_le_succ (ihU vs)

private theorem polyMul_len_tight (X Y : List Int) (hY : 0 < Y.length) :
    (polyMul X Y).length ≤ X.length + Y.length - 1 := by
  induction X with
  | nil => simp [polyMul]
  | cons x xs ihX =>
    cases xs with
    | nil =>
      change (polyAdd (polyScale x Y) [0]).length ≤ 1 + Y.length - 1
      rw [Nat.add_sub_cancel_left]
      apply polyAdd_len_le (polyScale x Y) [0] Y.length
      · rw [polyScale_len]; exact Nat.le_refl _
      · exact hY
    | cons x2 xs2 =>
      change (polyAdd (polyScale x Y) (0 :: polyMul (x2 :: xs2) Y)).length ≤
        (x :: x2 :: xs2).length + Y.length - 1
      simp only [List.length_cons] at ihX ⊢
      have hpos : 1 ≤ (xs2.length + 1) + Y.length :=
        Nat.le_trans hY (Nat.le_add_left Y.length (xs2.length + 1))
      have hEq : (xs2.length + 1 + 1) + Y.length - 1 = (xs2.length + 1) + Y.length := by
        rw [Nat.succ_add]
        rfl
      rw [hEq]
      apply polyAdd_len_le (polyScale x Y) (0 :: polyMul (x2 :: xs2) Y) ((xs2.length + 1) + Y.length)
      · rw [polyScale_len]; exact Nat.le_add_left Y.length (xs2.length + 1)
      · simp only [List.length_cons]
        have hstep := Nat.add_le_add_right ihX 1
        rw [Nat.sub_add_cancel hpos] at hstep
        exact hstep

private theorem polyMul_len_pos (x : Int) (xs Y : List Int) (hY : 0 < Y.length) :
    0 < (polyMul (x :: xs) Y).length := by
  change 0 < (polyAdd (polyScale x Y) (polyShift (polyMul xs Y))).length
  have h1 := polyAdd_len_ge_left (polyScale x Y) (polyShift (polyMul xs Y))
  rw [polyScale_len] at h1
  exact Nat.lt_of_lt_of_le hY h1

private theorem rightLinPoly_len_pos (rs : List (Int × Int)) :
    0 < (rightLinPoly rs).length := by
  induction rs with
  | nil => exact Nat.zero_lt_one
  | cons r rest ih =>
    rcases r with ⟨an, ad⟩
    exact polyMul_len_pos an [-ad] (rightLinPoly rest) ih

private theorem leftLinPoly_len_pos (ls : List (Int × Int)) :
    0 < (leftLinPoly ls).length := by
  induction ls with
  | nil => exact Nat.zero_lt_one
  | cons l rest ih =>
    rcases l with ⟨bn, bd⟩
    exact polyMul_len_pos (-bn) [bd] (leftLinPoly rest) ih

private theorem quadsPoly_len_pos (qs : List (Int × Int × Int)) :
    0 < (quadsPoly qs).length := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q rest ih =>
    rcases q with ⟨rn, sn, qd⟩
    exact polyMul_len_pos (rn * rn + sn * sn) [-2 * rn * qd, qd * qd] (quadsPoly rest) ih

private theorem rightLinPoly_len (rs : List (Int × Int)) :
    (rightLinPoly rs).length ≤ rs.length + 1 := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    rcases r with ⟨an, ad⟩
    simp only [rightLinPoly, List.length_cons]
    have hmul := polyMul_len_tight [an, -ad] (rightLinPoly rest) (rightLinPoly_len_pos rest)
    simp only [List.length_cons, List.length_nil] at hmul
    have h2 : 2 + (rightLinPoly rest).length - 1 = (rightLinPoly rest).length + 1 := by
      rw [Nat.add_comm 2]; rfl
    rw [h2] at hmul
    exact Nat.le_trans hmul (Nat.add_le_add_right ih 1)

private theorem leftLinPoly_len (ls : List (Int × Int)) :
    (leftLinPoly ls).length ≤ ls.length + 1 := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons l rest ih =>
    rcases l with ⟨bn, bd⟩
    simp only [leftLinPoly, List.length_cons]
    have hmul := polyMul_len_tight [-bn, bd] (leftLinPoly rest) (leftLinPoly_len_pos rest)
    simp only [List.length_cons, List.length_nil] at hmul
    have h2 : 2 + (leftLinPoly rest).length - 1 = (leftLinPoly rest).length + 1 := by
      rw [Nat.add_comm 2]; rfl
    rw [h2] at hmul
    exact Nat.le_trans hmul (Nat.add_le_add_right ih 1)

private theorem quadsPoly_len (qs : List (Int × Int × Int)) :
    (quadsPoly qs).length ≤ 2 * qs.length + 1 := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q rest ih =>
    rcases q with ⟨rn, sn, qd⟩
    simp only [quadsPoly, List.length_cons]
    have hmul := polyMul_len_tight (quadFactorPoly rn sn qd) (quadsPoly rest) (quadsPoly_len_pos rest)
    have hqlen : (quadFactorPoly rn sn qd).length = 3 := rfl
    rw [hqlen] at hmul
    have h3 : 3 + (quadsPoly rest).length - 1 = (quadsPoly rest).length + 2 := by
      rw [Nat.add_comm 3]; rfl
    rw [h3] at hmul
    have hstep := Nat.add_le_add_right ih 2
    rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]
    exact Nat.le_trans hmul hstep

/-! ## Nonnegativity of Every Factored Term on `[-1, 1/2]` -/

def rlinValid : List (Int × Int) → Bool
  | [] => true
  | (an, ad) :: rest => decide (0 < ad ∧ ad ≤ 2 * an) && rlinValid rest

def llinValid : List (Int × Int) → Bool
  | [] => true
  | (bn, bd) :: rest => decide (0 < bd ∧ bn ≤ -bd) && llinValid rest

private theorem rightLinPoly_nonneg (rs : List (Int × Int)) (hr : rlinValid rs = true)
    (p q : Int) (hq : 0 < q) (hhi : 2 * p ≤ q) :
    0 ≤ evalScaled (rightLinPoly rs) rs.length p q := by
  induction rs with
  | nil =>
    simp only [rightLinPoly, List.length_nil, evalScaled, evalScaledAux, Int.pow_zero, Int.mul_one, Int.add_zero]
    exact (by decide : (0 : Int) ≤ 1)
  | cons r rest ih =>
    rcases r with ⟨an, ad⟩
    simp only [rlinValid, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨⟨had, ha2⟩, hrest⟩
    simp only [rightLinPoly, List.length_cons]
    have heq : rest.length + 1 = 1 + rest.length := Nat.add_comm rest.length 1
    rw [heq, evalScaled_mul [an, -ad] (rightLinPoly rest) 1 rest.length p q (Nat.le_refl 2) (rightLinPoly_len rest)]
    have hfac : 0 ≤ evalScaled [an, -ad] 1 p q := by
      unfold evalScaled
      simp only [evalScaledAux, Int.mul_one, Int.one_mul, Int.pow_one, Int.add_zero]
      have h11 : (1 : Nat) - 1 = 0 := rfl
      rw [h11, Int.pow_zero, Int.mul_one]
      have h2 : 0 ≤ 2 * (an * q + -ad * p) := by
        have hstep1 : ad * (2 * p) ≤ ad * q := Int.mul_le_mul_of_nonneg_left hhi (Int.le_of_lt had)
        have hstep2 : ad * q ≤ (2 * an) * q := Int.mul_le_mul_of_nonneg_right ha2 (Int.le_of_lt hq)
        have htrans : ad * (2 * p) ≤ (2 * an) * q := Int.le_trans hstep1 hstep2
        have hrew : 2 * (an * q + -ad * p) = (2 * an) * q - ad * (2 * p) := by
          rw [Int.mul_add, Int.neg_mul, Int.mul_neg, Int.sub_eq_add_neg, Int.mul_assoc,
              Int.mul_left_comm 2 ad p]
        rw [hrew]
        exact Int.sub_nonneg.mpr htrans
      rcases Int.le_total 0 (an * q + -ad * p) with hle | hge
      · exact hle
      · cases Int.le_iff_lt_or_eq.mp hge with
        | inr heq0 => exact Int.le_of_eq heq0.symm
        | inl hneg =>
          have hmul : 2 * (an * q + -ad * p) < 2 * 0 :=
            Int.mul_lt_mul_of_pos_left hneg (by decide : (0 : Int) < 2)
          rw [Int.mul_zero] at hmul
          exact absurd hmul (Int.not_lt.mpr h2)
    exact Int.mul_nonneg hfac (ih hrest)

private theorem leftLinPoly_nonneg (ls : List (Int × Int)) (hl : llinValid ls = true)
    (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) :
    0 ≤ evalScaled (leftLinPoly ls) ls.length p q := by
  induction ls with
  | nil =>
    simp only [leftLinPoly, List.length_nil, evalScaled, evalScaledAux, Int.pow_zero, Int.mul_one, Int.add_zero]
    exact (by decide : (0 : Int) ≤ 1)
  | cons l rest ih =>
    rcases l with ⟨bn, bd⟩
    simp only [llinValid, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with ⟨⟨hbd, hb1⟩, hrest⟩
    simp only [leftLinPoly, List.length_cons]
    have heq : rest.length + 1 = 1 + rest.length := Nat.add_comm rest.length 1
    rw [heq, evalScaled_mul [-bn, bd] (leftLinPoly rest) 1 rest.length p q (Nat.le_refl 2) (leftLinPoly_len rest)]
    have hfac : 0 ≤ evalScaled [-bn, bd] 1 p q := by
      unfold evalScaled
      simp only [evalScaledAux, Int.mul_one, Int.one_mul, Int.pow_one, Int.add_zero]
      have h11 : (1 : Nat) - 1 = 0 := rfl
      rw [h11, Int.pow_zero, Int.mul_one]
      have hstep1 : bd * (-q) ≤ bd * p := Int.mul_le_mul_of_nonneg_left hlo (Int.le_of_lt hbd)
      have hstep2 : bn * q ≤ (-bd) * q := Int.mul_le_mul_of_nonneg_right hb1 (Int.le_of_lt hq)
      have hsame : (-bd) * q = bd * (-q) := by rw [Int.neg_mul, Int.mul_neg]
      rw [hsame] at hstep2
      have htrans : bn * q ≤ bd * p := Int.le_trans hstep2 hstep1
      have hrew : -bn * q + bd * p = bd * p - bn * q := by
        rw [Int.neg_mul, Int.sub_eq_add_neg, Int.add_comm]
      rw [hrew]
      exact Int.sub_nonneg.mpr htrans
    exact Int.mul_nonneg hfac (ih hrest)

private theorem quadsPoly_nonneg (qs : List (Int × Int × Int)) (p q : Int) :
    0 ≤ evalScaled (quadsPoly qs) (2 * qs.length) p q := by
  induction qs with
  | nil =>
    simp only [quadsPoly, List.length_nil, Nat.mul_zero, evalScaled, evalScaledAux, Int.pow_zero, Int.mul_one, Int.add_zero]
    exact (by decide : (0 : Int) ≤ 1)
  | cons qr rest ih =>
    rcases qr with ⟨rn, sn, qd⟩
    simp only [quadsPoly, List.length_cons]
    have heq : 2 * (rest.length + 1) = 2 + 2 * rest.length := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [heq, evalScaled_mul (quadFactorPoly rn sn qd) (quadsPoly rest) 2 (2 * rest.length) p q
        (Nat.le_refl 3) (quadsPoly_len rest)]
    have hfac : 0 ≤ evalScaled (quadFactorPoly rn sn qd) 2 p q := by
      unfold evalScaled quadFactorPoly
      simp only [evalScaledAux, Int.mul_one, Int.one_mul, Int.add_zero]
      have h21 : (2 : Nat) - 1 = 1 := rfl
      have h11 : (1 : Nat) - 1 = 0 := rfl
      rw [h21, h11, Int.pow_one, Int.pow_zero, Int.mul_one]
      have hsq1 : 0 ≤ (qd * p - rn * q) * (qd * p - rn * q) := int_sq_nonneg _
      have hsq2 : 0 ≤ (sn * q) * (sn * q) := int_sq_nonneg _
      have hq2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
      have hident :
          (rn * rn + sn * sn) * q ^ 2 + (-2 * rn * qd * p * q + qd * qd * (p * p)) =
          (qd * p - rn * q) * (qd * p - rn * q) + (sn * q) * (sn * q) := by
        rw [hq2]
        have h1 : (qd * p - rn * q) * (qd * p - rn * q) =
            qd * qd * (p * p) - 2 * (rn * qd * p * q) + rn * rn * (q * q) := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have t1 : qd * p * (qd * p) = qd * qd * (p * p) := by
            rw [Int.mul_assoc, Int.mul_left_comm p qd p, Int.mul_assoc]
          have t2 : rn * q * (rn * q) = rn * rn * (q * q) := by
            rw [Int.mul_assoc, Int.mul_left_comm q rn q, Int.mul_assoc]
          have t3 : qd * p * (rn * q) = rn * qd * p * q := by
            rw [Int.mul_comm (qd * p) (rn * q), Int.mul_assoc, Int.mul_left_comm q qd p,
                Int.mul_comm q p, ← Int.mul_assoc, ← Int.mul_assoc]
          have t4 : rn * q * (qd * p) = rn * qd * p * q := by
            rw [Int.mul_assoc, Int.mul_left_comm q qd p, Int.mul_comm q p,
                ← Int.mul_assoc, ← Int.mul_assoc]
          rw [t1, t2, t3, t4]
          have htwo : 2 * (rn * qd * p * q) = rn * qd * p * q + rn * qd * p * q := by
            rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
          rw [htwo]
          simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
          ac_rfl
        have h2 : (sn * q) * (sn * q) = sn * sn * (q * q) := by
          rw [Int.mul_assoc, Int.mul_left_comm q sn q, Int.mul_assoc]
        have h3 : (rn * rn + sn * sn) * (q * q) = rn * rn * (q * q) + sn * sn * (q * q) :=
          Int.add_mul _ _ _
        have h4 : -2 * rn * qd * p * q = -(2 * (rn * qd * p * q)) := by
          have : -2 * rn * qd * p * q = (-2) * (rn * qd * p * q) := by
            rw [Int.mul_assoc (-2) rn qd, Int.mul_assoc (-2) (rn * qd) p,
                Int.mul_assoc (-2) (rn * qd * p) q]
          rw [this, Int.neg_mul]
        rw [h1, h2, h3, h4]
        simp only [Int.sub_eq_add_neg]
        ac_rfl
      rw [hident]
      exact Int.add_nonneg hsq1 hsq2
    exact Int.mul_nonneg hfac ih

/-! ## Certificate Structure & Universal Soundness Theorems -/

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

def allNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonneg xs

def allDivisible : List Int → List Int → Bool
  | [], [] => true
  | c :: cs, s :: ss => decide (0 < s ∧ c % s = 0) && allDivisible cs ss
  | _, _ => false

def polyEvalAtOne : List Int → Int
  | [] => 0
  | x :: xs => x + polyEvalAtOne xs

def gegenbauerNormalizedAtOne (d deg : Nat) : Bool :=
  let ps := gegenbauerPolys d deg
  let ds := gegenbauerDenoms d deg
  (ps.zip ds).all (fun (p, s) => decide (polyEvalAtOne p = s))

structure DelsarteCert where
  d : Nat
  deg : Nat
  ub : Nat
  dLhs : Int
  dLhsRed : Int
  dRhsRed : Int
  cScaled : List Int
  cNum : Int
  rlin : List (Int × Int)
  llin : List (Int × Int)
  quads : List (Int × Int × Int)

def DelsarteCert.Valid (c : DelsarteCert) : Prop :=
  (0 < c.dLhs) ∧
  (0 < c.dLhsRed) ∧
  (0 < c.dRhsRed) ∧
  (0 < c.cNum) ∧
  (c.cScaled.length = c.deg + 1) ∧
  (c.cScaled.head? = some c.dLhs) ∧
  (allNonneg c.cScaled = true) ∧
  (allDivisible c.cScaled (gegenbauerDenoms c.d c.deg) = true) ∧
  (gegenbauerNormalizedAtOne c.d c.deg = true) ∧
  (polyEvalAtOne (delsarteIntPoly c.d c.deg c.dLhs c.cScaled) = listSum c.cScaled) ∧
  ((c.ub : Int) * c.dLhs ≤ listSum c.cScaled) ∧
  (listSum c.cScaled < ((c.ub + 1 : Nat) : Int) * c.dLhs) ∧
  (rlinValid c.rlin = true) ∧
  (llinValid c.llin = true) ∧
  (c.rlin.length + c.llin.length + 2 * c.quads.length = c.deg) ∧
  ((delsarteIntPoly c.d c.deg c.dLhs c.cScaled).length ≤ c.deg + 1) ∧
  (polyNorm (polyScale c.dRhsRed (polyNeg (delsarteIntPoly c.d c.deg c.dLhs c.cScaled))) =
   polyNorm (polyScale c.dLhsRed (factoredIntPoly c.cNum c.rlin c.llin c.quads)))

instance (c : DelsarteCert) : Decidable c.Valid := by
  unfold DelsarteCert.Valid
  infer_instance

/-- Universal Delsarte nonpositivity theorem: every valid certificate guarantees
    `f_d(p / q) ≤ 0` for EVERY rational `p / q ∈ [-1, 1/2]` (`0 < q`, `-q ≤ p`, `2*p ≤ q`). -/
theorem cert_valid_implies_nonpos (c : DelsarteCert) (hv : c.Valid)
    (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly c.d c.deg c.dLhs c.cScaled) p q ≤ 0 := by
  rcases hv with ⟨_, hdLhsRed, hdRhsRed, hcNum, _, _, _, _, _, _, _, _, hrlin, hllin, hdeg, hlenL, hid⟩
  let L := delsarteIntPoly c.d c.deg c.dLhs c.cScaled
  let F := factoredIntPoly c.cNum c.rlin c.llin c.quads
  have hF_nonneg : 0 ≤ evalScaled F c.deg p q := by
    show 0 ≤ evalScaled (polyScale c.cNum (polyMul (rightLinPoly c.rlin)
        (polyMul (leftLinPoly c.llin) (quadsPoly c.quads)))) c.deg p q
    rw [evalScaled_scale]
    apply Int.mul_nonneg (Int.le_of_lt hcNum)
    have hdeg1 : c.deg = c.rlin.length + (c.llin.length + 2 * c.quads.length) := by
      rw [← hdeg, Nat.add_assoc]
    rw [hdeg1]
    have hlenRight : (polyMul (leftLinPoly c.llin) (quadsPoly c.quads)).length ≤
        (c.llin.length + 2 * c.quads.length) + 1 := by
      have h1 := leftLinPoly_len c.llin
      have h2 := quadsPoly_len c.quads
      have ht := polyMul_len_tight (leftLinPoly c.llin) (quadsPoly c.quads) (quadsPoly_len_pos c.quads)
      have hsum := Nat.add_le_add h1 h2
      have hsub := Nat.sub_le_sub_right hsum 1
      have hsimp : (c.llin.length + 1) + (2 * c.quads.length + 1) - 1 =
          (c.llin.length + 2 * c.quads.length) + 1 := by
        rw [← Nat.add_assoc (c.llin.length + 1), Nat.add_sub_cancel, Nat.add_right_comm]
      rw [hsimp] at hsub
      exact Nat.le_trans ht hsub
    rw [evalScaled_mul (rightLinPoly c.rlin) _ c.rlin.length (c.llin.length + 2 * c.quads.length) p q
        (rightLinPoly_len c.rlin) hlenRight]
    rw [evalScaled_mul (leftLinPoly c.llin) (quadsPoly c.quads) c.llin.length (2 * c.quads.length) p q
        (leftLinPoly_len c.llin) (quadsPoly_len c.quads)]
    exact Int.mul_nonneg
      (rightLinPoly_nonneg c.rlin hrlin p q hq hhi)
      (Int.mul_nonneg (leftLinPoly_nonneg c.llin hllin p q hq hlo) (quadsPoly_nonneg c.quads p q))
  have hScaledEq :
      evalScaled (polyScale c.dRhsRed (polyNeg L)) c.deg p q =
      evalScaled (polyScale c.dLhsRed F) c.deg p q :=
    calc
      evalScaled (polyScale c.dRhsRed (polyNeg L)) c.deg p q
          = evalScaled (polyNorm (polyScale c.dRhsRed (polyNeg L))) c.deg p q :=
            (evalScaled_polyNorm _ c.deg p q).symm
      _ = evalScaled (polyNorm (polyScale c.dLhsRed F)) c.deg p q := by rw [hid]
      _ = evalScaled (polyScale c.dLhsRed F) c.deg p q :=
            evalScaled_polyNorm _ c.deg p q
  rw [evalScaled_scale, polyNeg, evalScaled_scale, evalScaled_scale] at hScaledEq
  have hRhsNonneg : 0 ≤ c.dLhsRed * evalScaled F c.deg p q :=
    Int.mul_nonneg (Int.le_of_lt hdLhsRed) hF_nonneg
  rw [← hScaledEq] at hRhsNonneg
  have hL_scaled_nonpos : evalScaled L c.deg p q ≤ 0 := by
    rcases Int.le_total (evalScaled L c.deg p q) 0 with hle | hge
    · exact hle
    · cases Int.le_iff_lt_or_eq.mp hge with
      | inr heq => exact Int.le_of_eq heq.symm
      | inl hpos =>
        have hmul : 0 < c.dRhsRed * evalScaled L c.deg p q := Int.mul_pos hdRhsRed hpos
        have hrew : c.dRhsRed * ((-1) * evalScaled L c.deg p q) =
            -(c.dRhsRed * evalScaled L c.deg p q) := by
          rw [Int.neg_mul, Int.one_mul, Int.mul_neg]
        rw [hrew] at hRhsNonneg
        exact absurd (Int.neg_lt_neg hmul) (Int.not_lt.mpr hRhsNonneg)
  change evalHomog L p q ≤ 0
  rw [evalHomog_eq_evalScaled]
  have hlenL' : L.length ≤ c.deg + 1 := hlenL
  have hLift : ∀ k : Nat, evalScaled L (k + (L.length - 1)) p q =
      q ^ k * evalScaled L (L.length - 1) p q := by
    intro k
    induction k with
    | zero => simp only [Nat.zero_add, Int.pow_zero, Int.one_mul]
    | succ m ihm =>
      have heq : m + 1 + (L.length - 1) = (m + (L.length - 1)) + 1 := Nat.succ_add m (L.length - 1)
      have hlenSelf : L.length ≤ (L.length - 1) + 1 := by
        cases hL : L.length with
        | zero => exact Nat.zero_le 1
        | succ k => exact Nat.le_refl _
      have hlenM : L.length ≤ (m + (L.length - 1)) + 1 :=
        Nat.le_trans hlenSelf (Nat.add_le_add_right (Nat.le_add_left (L.length - 1) m) 1)
      rw [heq]
      unfold evalScaled
      rw [evalScaledAux_succ L (m + (L.length - 1)) p q hlenM]
      change q * evalScaled L (m + (L.length - 1)) p q = q ^ (m + 1) * evalScaled L (L.length - 1) p q
      rw [ihm, Int.pow_succ, Int.mul_comm (q ^ m) q, Int.mul_assoc]
  have hDiff : c.deg = (c.deg - (L.length - 1)) + (L.length - 1) :=
    (Nat.sub_add_cancel (Nat.sub_le_of_le_add hlenL')).symm
  rw [hDiff, hLift] at hL_scaled_nonpos
  have hqpow : 0 < q ^ (c.deg - (L.length - 1)) := int_pow_pos q hq _
  rcases Int.le_total (evalScaled L (L.length - 1) p q) 0 with hle | hge
  · exact hle
  · cases Int.le_iff_lt_or_eq.mp hge with
    | inr heq => exact Int.le_of_eq heq.symm
    | inl hpos =>
      have hprod : 0 < q ^ (c.deg - (L.length - 1)) * evalScaled L (L.length - 1) p q :=
        Int.mul_pos hqpow hpos
      exact absurd hprod (Int.not_lt.mpr hL_scaled_nonpos)

/-- Universal Delsarte finite-sum kissing-number upper bound in exact integer arithmetic:
    any spherical code of size `M ≥ 1` with `D * M^2 ≤ M * f1Num + sOff`, `sOff ≤ 0`,
    and `f1Num < (B + 1) * D` satisfies `M ≤ B`. -/
theorem delsarte_kissing_bound_sound (M B : Nat) (D f1Num sOff : Int)
    (hM : 0 < M) (hD : 0 < D)
    (hf1 : f1Num < ((B + 1 : Nat) : Int) * D)
    (hoff : sOff ≤ 0)
    (hpsd : D * ((M : Int) * (M : Int)) ≤ (M : Int) * f1Num + sOff) :
    M ≤ B := by
  have hM_int : (0 : Int) < (M : Int) := Int.ofNat_lt.mpr hM
  have h1 : D * ((M : Int) * (M : Int)) ≤ (M : Int) * f1Num := by
    have hadd := Int.add_le_add_left hoff ((M : Int) * f1Num)
    rw [Int.add_zero] at hadd
    exact Int.le_trans hpsd hadd
  have h2 : (M : Int) * f1Num < (M : Int) * (((B + 1 : Nat) : Int) * D) :=
    Int.mul_lt_mul_of_pos_left hf1 hM_int
  have eL : (M : Int) * (D * (M : Int)) = D * ((M : Int) * (M : Int)) := by
    rw [Int.mul_left_comm]
  have eR : (M : Int) * (D * ((B + 1 : Nat) : Int)) = (M : Int) * (((B + 1 : Nat) : Int) * D) := by
    rw [Int.mul_comm D ((B + 1 : Nat) : Int)]
  have h3 : (M : Int) * (D * (M : Int)) < (M : Int) * (D * ((B + 1 : Nat) : Int)) := by
    rw [eL, eR]
    exact Int.lt_of_le_of_lt h1 h2
  have h4 : D * (M : Int) < D * ((B + 1 : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_left h3 (Int.le_of_lt hM_int)
  have h5 : (M : Int) < ((B + 1 : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_left h4 (Int.le_of_lt hD)
  exact Nat.le_of_lt_succ (Int.ofNat_lt.mp h5)

/-- Combined soundness: every valid `DelsarteCert` yields `M ≤ c.ub`. -/
theorem cert_valid_implies_kissing_bound (c : DelsarteCert) (hv : c.Valid)
    (M : Nat) (sOff : Int) (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : c.dLhs * ((M : Int) * (M : Int)) ≤ (M : Int) * listSum c.cScaled + sOff) :
    M ≤ c.ub := by
  rcases hv with ⟨hdLhs, _, _, _, _, _, _, _, _, _, _, hf1, _, _, _, _, _⟩
  exact delsarte_kissing_bound_sound M c.ub c.dLhs (listSum c.cScaled) sOff hM hdLhs hf1 hoff hpsd


/-! ### Dimension d = 17 (exact Delsarte bound τ_17 ≤ 12218, degree 13, R = 0) -/

def cert_d17 : DelsarteCert where
  d := 17
  deg := 13
  ub := 12218
  dLhs := 5514198543686128155164787953184814442348337440765883033934402275
  dLhsRed := 606824393175
  dRhsRed := 187072209578355573530071658587684226515959365500928
  cScaled := [5514198543686128155164787953184814442348337440765883033934402275, 74592431686425437475246082299481197279099693306608546353938094650, 463185820806482159898355827404279439191670327543673039642794393600, 1799000780615366845987720838145211374496149931810236275038460313600, 4880281980195867504013883886414075043110929628857194685605399756800, 9763577775871944870539150631909212279488991760120944507410710528000, 14542392710454020695324034684684443906773983620069090454530110259200, 15895981096783401303106665289047855918358102587336205530388915814400, 11796704023207859232229753445998747566902421890117052532062053990400, 4693847778707158225891169941661288272432545549939591735250885017600, 166664632531134855851317278135438365597677783214398507686297600, 106147752230884098460858974218469167356268072949313500610560000, 1903840593368084881420724485532080853622664314947098223755395072000, 1557730974734541442771152596222476622064175193652385795515875328000]
  cNum := 48641580573516124451421582307676714157547174420723793920
  rlin := [(1, 2)]
  llin := []
  quads := [(18133, 9206, 16384), (-3641, 0, 4096), (-18865, 4, 32768), (-12785, 4, 32768), (-475, 0, 4096), (6257, 0, 32768)]

theorem delsarte_cert_valid_d17 : cert_d17.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d17 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d17.d cert_d17.deg cert_d17.dLhs cert_d17.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d17 delsarte_cert_valid_d17 p q hq hlo hhi

theorem delsarte_kissing_bound_d17 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d17.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d17.cScaled + sOff) :
    M ≤ 12218 :=
  cert_valid_implies_kissing_bound cert_d17 delsarte_cert_valid_d17 M sOff hM hoff hpsd


/-! ### Dimension d = 18 (exact Delsarte bound τ_18 ≤ 17877, degree 13, R = 0) -/

def cert_d18 : DelsarteCert where
  d := 18
  deg := 13
  ub := 17877
  dLhs := 1425821436960575770046857988332346093294309494419825
  dLhsRed := 4578525
  dRhsRed := 713623846352979940529142984724747568191373312
  cScaled := [1425821436960575770046857988332346093294309494419825, 19782902666341122706512435068751424359995500943397150, 127708353910308341758937601682297737542990320424064000, 521542260442917330084632734971647838604766944778649600, 1489312540191609080013489821427927844476156438695116800, 3175779909480468933148213850244170611443675183867494400, 5057885878442128240875693620232209225643528101560320000, 6102633965573626609598510208633854442164648109146112000, 5036898345896516320242290973503951119097418076913664000, 2717380580432480786034002101343907655899296711678361600, 315290811309739939752377167743318416087486300160000, 47708262574578212562499427736151778909893951488000, 0, 1239654559770064008648440468909636405720587658330112000]
  cNum := 4592169451281425917305035106703750601311487262720
  rlin := [(1, 2)]
  llin := []
  quads := [(18283, 8808, 16384), (-2919, 0, 4096), (-239, 0, 512), (-5032, 3, 16384), (-171, 0, 2048), (3345, 0, 16384)]

theorem delsarte_cert_valid_d18 : cert_d18.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d18 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d18.d cert_d18.deg cert_d18.dLhs cert_d18.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d18 delsarte_cert_valid_d18 p q hq hlo hhi

theorem delsarte_kissing_bound_d18 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d18.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d18.cScaled + sOff) :
    M ≤ 17877 :=
  cert_valid_implies_kissing_bound cert_d18 delsarte_cert_valid_d18 M sOff hM hoff hpsd


/-! ### Dimension d = 19 (exact Delsarte bound τ_19 ≤ 25900, degree 13, R = 0) -/

def cert_d19 : DelsarteCert where
  d := 19
  deg := 13
  ub := 25900
  dLhs := 103959265935393763941768463310658597559737952598380234548673696035557364849272653746975
  dLhsRed := 8293266706725
  dRhsRed := 14134776518227074636666380005943348126619871175004951664972849610340958208
  cScaled := [103959265935393763941768463310658597559737952598380234548673696035557364849272653746975, 1550293849867212390803223040292496010839778643504815906004200842410868812288266295040450, 10571777540841126270452682879570617296307040560378385602344368876199757507972862207590400, 45382323678499911748094130277555907691949312865959003313218243843121382283472446213324800, 135819496792261132740714680856013696062081327091840267234450626537369441536707154411520000, 303547922913129481504647734243324263799174254301491716632832965224713152083947129353011200, 505871371246539219079083926611294647352791170408240366731664345490898230538192876575129600, 641316037675005387879461872370936057172892223253264546837570344464035706020009526217932800, 554542023537697765768295804561931088856507891215658322165054847326207997700049415333478400, 318238438133361758118214996624017866109317162556222385523174587018180149487419260928000000, 22529598510224463408655627166697886057514968203907594197053669400414640662380544000, 50153714508669406814375785003065011363036505762668091669671600156301169721868288000, 0, 175682804531305283600873071766618457119200515856723492954392707702479726376276233027584000]
  cNum := 324287110269424659851718423286355264394976394432551103573639602185247433687040
  rlin := [(1, 2)]
  llin := []
  quads := [(1134079, 536575, 1048576), (-735271, 0, 1048576), (-255969, 0, 524288), (-313439, 0, 1048576), (-124111, 0, 2097152), (452961, 0, 2097152)]

theorem delsarte_cert_valid_d19 : cert_d19.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d19 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d19.d cert_d19.deg cert_d19.dLhs cert_d19.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d19 delsarte_cert_valid_d19 p q hq hlo hhi

theorem delsarte_kissing_bound_d19 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d19.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d19.cScaled + sOff) :
    M ≤ 25900 :=
  cert_valid_implies_kissing_bound cert_d19 delsarte_cert_valid_d19 M sOff hM hoff hpsd


/-! ### Dimension d = 20 (exact Delsarte bound τ_20 ≤ 37974, degree 13, R = 0) -/

def cert_d20 : DelsarteCert where
  d := 20
  deg := 13
  ub := 37974
  dLhs := 74508048803899363945354489408053094654185556808899428592425
  dLhsRed := 96149025
  dRhsRed := 47890485652059026823698344598447161988085597568237568
  cScaled := [74508048803899363945354489408053094654185556808899428592425, 1209316888433359160174619584456271494243758187240347367352750, 8723158437453373769083948771080310864315800184407536500531200, 39348921482920981255337239940245722446596449257385810198528000, 123243378964935716818965178540194358075197452584369268981760000, 288107157707397873435758102095764716434805112719786288716185600, 501097517013242161672678519262096009539943457904852375437312000, 665429046978561866631315110827765898946621625568926852605542400, 600438159354420963664193457096811780633825988738075685027840000, 365182976965884852838023644536229717299926100934033733058560000, 3328850088592010455437731686864835257360967073250934784000, 1510434006747289754851256681138133455911319942914375680000, 20210939031256685929864205266916387367054901781364473856000, 236525732205792530196353670780827207587019650561339671183360000]
  cNum := 34241697241222204178944316387889720821481202261289861120
  rlin := [(1, 2)]
  llin := []
  quads := [(34498, 16097, 32768), (-5641, 0, 8192), (-16467, 0, 32768), (-9599, 0, 32768), (-1435, 0, 32768), (3687, 0, 16384)]

theorem delsarte_cert_valid_d20 : cert_d20.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d20 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d20.d cert_d20.deg cert_d20.dLhs cert_d20.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d20 delsarte_cert_valid_d20 p q hq hlo hhi

theorem delsarte_kissing_bound_d20 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d20.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d20.cScaled + sOff) :
    M ≤ 37974 :=
  cert_valid_implies_kissing_bound cert_d20 delsarte_cert_valid_d20 M sOff hM hoff hpsd


/-! ### Dimension d = 21 (exact Delsarte bound τ_21 ≤ 56851, degree 13, R = 0) -/

def cert_d21 : DelsarteCert where
  d := 21
  deg := 13
  ub := 56851
  dLhs := 149967024109236425314438599628719484032089891855459022428005099525700573344875
  dLhsRed := 198116926882875
  dRhsRed := 13164036458569648337239753460458804039861886925068638906788872192
  cScaled := [149967024109236425314438599628719484032089891855459022428005099525700573344875, 2698374038111744568578469972263019377679988337777508195558426253059982734628650, 20628647027206944265587288868332768789520342357735158639265109209891054131609600, 97807333778182196111879403664899137609054533544617669125119325632070596689920000, 320268828948104224017027667077602583682422895749129393760560265750633282692710400, 781895158633488543396589642148313214249031465106641615398558281280824624650649600, 1416550944072402261391110677609776864899691261648520882793760003136324697587712000, 1965333398461535093172755045503266696934549130823081551693808296215172773576704000, 1845679358232501952340800955381381240903078083401104636744372180601636504207360000, 1185035035965883689662045757819088436396413617668362579467352968555706340868096000, 9987295033146531992101498867055371925727208753926017411450607016567898112000, 13724959143152547310474099740110751825012353022022967067251636830602264576000, 0, 889848809962220325220811724003530543803256330449334800241118646435451271905280000]
  cNum := 57224066485402261321981208292614421161279622463273373327811227418624
  rlin := [(1, 2)]
  llin := []
  quads := [(269201, 124002, 262144), (-177521, 0, 262144), (-67145, 0, 131072), (-75177, 0, 262144), (-8563, 0, 262144), (30407, 0, 131072)]

theorem delsarte_cert_valid_d21 : cert_d21.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d21 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d21.d cert_d21.deg cert_d21.dLhs cert_d21.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d21 delsarte_cert_valid_d21 p q hq hlo hhi

theorem delsarte_kissing_bound_d21 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d21.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d21.cScaled + sOff) :
    M ≤ 56851 :=
  cert_valid_implies_kissing_bound cert_d21 delsarte_cert_valid_d21 M sOff hM hoff hpsd


/-! ### Dimension d = 22 (exact Delsarte bound τ_22 ≤ 86537, degree 14, R = 0) -/

def cert_d22 : DelsarteCert where
  d := 22
  deg := 14
  ub := 86537
  dLhs := 3464006675086929205093115287083761920107891828976129629674650358405258244246750
  dLhsRed := 1430923725
  dRhsRed := 110427941548649020598956093796432407239217743554726184882600387580788736
  cScaled := [3464006675086929205093115287083761920107891828976129629674650358405258244246750, 60473592646264363566003837591103717015210711127082676008062025132070200568461375, 467904666803837561577393567889034611097217115963046192654839261043734275783158625, 2324832668404842959093599373671545181487775586925512053033116609287044411850752000, 7869610343217420459648148115005994774578671960830118947849370833254457819529216000, 20554745875479226492792706087762795024756710141722775614310258941458449302552576000, 39242420020480104042590403768340308444431327288862638872495084156259609748701184000, 60506618986606336467149193165957941899655611628162254139623902790445018048888832000, 63692064885218037215640087997039222597511745829556247999588915549967045732859904000, 52251846161696453164250977441880526872897154841793999688301059432682055081656320000, 15115829407807162722680395540341003076116835486410254845059346620628634066485248000, 60155501803216402837657842891242480944834085076827980788054491183311749120000, 59731877487962279270579696257862198922864525478279455575334873117291970560000, 14184784204746826816194904632585307545967387818022498993841150818785097414606848000, 23492008583002616585829429513693206356405967123862438726365532265895913578299392000]
  cNum := 134225162952382884538031132009563590999269167290769677724800771104448708608
  rlin := [(1, 2)]
  llin := [(-1, 1)]
  quads := [(1064479, 440501, 1048576), (-300107, 0, 524288), (-402231, 0, 1048576), (-258715, 0, 1048576), (-18635, 0, 1048576), (125177, 0, 524288)]

theorem delsarte_cert_valid_d22 : cert_d22.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d22 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d22.d cert_d22.deg cert_d22.dLhs cert_d22.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d22 delsarte_cert_valid_d22 p q hq hlo hhi

theorem delsarte_kissing_bound_d22 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d22.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d22.cScaled + sOff) :
    M ≤ 86537 :=
  cert_valid_implies_kissing_bound cert_d22 delsarte_cert_valid_d22 M sOff hM hoff hpsd


/-! ### Dimension d = 23 (exact Delsarte bound τ_23 ≤ 128095, degree 14, R = 0) -/

def cert_d23 : DelsarteCert where
  d := 23
  deg := 14
  ub := 128095
  dLhs := 22308971386149601410386480270733574475590977266755332388261092859740518124267678375
  dLhsRed := 279655595344125
  dRhsRed := 53919893334301279589334030174039261347274288845081144962207220498432
  cScaled := [22308971386149601410386480270733574475590977266755332388261092859740518124267678375, 430768481639557868407988401472036503167292636473442632723905966917005810758451982275, 3451720409851616081066674694927819599997557715427195242007542956915909194554733577500, 18279789540625799300534703120230553468447453589797673920722474059408017948503153049600, 63211608190511826574036440260475230459058690349001242964849265056323146436759781376000, 175344094022458586548085886927744338893732327833030432307074389399819342390111502336000, 338868027953706083458638108705494133780447748808861951032660465610783697717235286016000, 558694967712860528252053176986373902370546255360288125295091028319787495745252229120000, 583921600502452353031740748954995868656728557123702984280296022483150311658266558464000, 526092041514964343640700713547412274614653887742690617608180850200028926517071314944000, 127788954845512670169454860775587013653937541268111121760347035189284287629464961024000, 1209310743145217685876597766104903400834617100470126901901343043653939599769600000, 90300787680153951804392872035629443096740174642931625112458510034714419527680000, 150001543762657027405587790283144642697142693635315480871438154175749210143079792640000, 311580103171740609162757111599521018097001962432150349217958998616926524625551097856000]
  cNum := 16723524517100213371029896128629147103163857056746142515753380473691176960
  rlin := [(1, 2)]
  llin := [(-1, 1)]
  quads := [(519171, 205470, 524288), (-280097, 0, 524288), (-195397, 0, 524288), (-128779, 0, 524288), (-3685, 0, 524288), (32141, 0, 131072)]

theorem delsarte_cert_valid_d23 : cert_d23.Valid := by
  decide

theorem delsarte_nonpos_on_interval_d23 (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomog (delsarteIntPoly cert_d23.d cert_d23.deg cert_d23.dLhs cert_d23.cScaled) p q ≤ 0 :=
  cert_valid_implies_nonpos cert_d23 delsarte_cert_valid_d23 p q hq hlo hhi

theorem delsarte_kissing_bound_d23 (M : Nat) (sOff : Int)
    (hM : 0 < M) (hoff : sOff ≤ 0)
    (hpsd : cert_d23.dLhs * ((M : Int) * (M : Int)) ≤
      (M : Int) * listSum cert_d23.cScaled + sOff) :
    M ≤ 128095 :=
  cert_valid_implies_kissing_bound cert_d23 delsarte_cert_valid_d23 M sOff hM hoff hpsd


/-! ## Combined Atlas Theorem (`d = 17..23` All Simultaneously Certified) -/

theorem delsarte_all_d17_to_23_valid :
    cert_d17.Valid ∧ cert_d18.Valid ∧ cert_d19.Valid ∧ cert_d20.Valid ∧
    cert_d21.Valid ∧ cert_d22.Valid ∧ cert_d23.Valid :=
  ⟨delsarte_cert_valid_d17, delsarte_cert_valid_d18, delsarte_cert_valid_d19,
   delsarte_cert_valid_d20, delsarte_cert_valid_d21, delsarte_cert_valid_d22,
   delsarte_cert_valid_d23⟩

end PopperLeanKissing.KissingD17To23
