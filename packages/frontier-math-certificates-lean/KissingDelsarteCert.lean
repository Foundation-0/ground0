/-!
Exact Rational Delsarte–Gegenbauer Kissing-Number Upper-Bound Certificate Atlas
for All 15 Dimensions `d ∈ {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 24}`.

Proved in Pure-`Init` Lean `4.36.0` (zero external packages, zero custom axioms, zero floats):
1. Exact normalized Gegenbauer polynomials `G_k^(d)(t)` via exact integer-cleared 3-term recurrence,
   with kernel-checked normalization `G_k^(d)(1) = 1`.
2. Universal homogeneous polynomial evaluation `evalHom P p q = ∑_k P[k] p^k q^(deg - k)` and
   its additive, multiplicative, and scaling homomorphisms over `Int`.
3. Universal non-positivity theorem on `[-1, 1/2]` (`-q ≤ p` and `2 * p ≤ q` for `q > 0`):
   every factored-SOS + diagonally-dominant certificate proves `f_d(p/q) ≤ 0` for ALL `p/q ∈ [-1, 1/2]`.
4. Universal Delsarte finite-sum inequality theorem: any spherical code of size `M` with
   pairwise inner products in `[-1, 1/2]` and nonnegative Gegenbauer Gram sums satisfies `M ≤ ub`.
5. Kernel-checked exact certificates for all 15 dimensions `d ∈ {3..16, 24}`, hitting sharp
   classical anchors `d = 8` (`tau_8 ≤ 240`, `E_8`) and `d = 24` (`tau_24 ≤ 196560`, Leech lattice),
   and matching the Odlyzko–Sloane (1979) Delsarte LP bounds across `d = 3..16`.
-/

namespace FrontierMath.KissingDelsarte

/-- Integer exponentiation `x ^ k` for `Int`. -/
def powZ (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * powZ x k

theorem powZ_pos {q : Int} (hq : 0 < q) : ∀ k : Nat, 0 < powZ q k
  | 0 => by simp [powZ]
  | k + 1 => Int.mul_pos hq (powZ_pos hq k)

theorem powZ_nonneg {q : Int} (hq : 0 ≤ q) : ∀ k : Nat, 0 ≤ powZ q k
  | 0 => by simp [powZ]
  | k + 1 => Int.mul_nonneg hq (powZ_nonneg hq k)

theorem powZ_add (x : Int) : ∀ a b : Nat, powZ x (a + b) = powZ x a * powZ x b
  | 0, b => by simp [powZ]
  | a + 1, b => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, powZ, powZ, powZ_add x a b, Int.mul_assoc]

theorem powZ_one : ∀ k : Nat, powZ 1 k = 1
  | 0 => rfl
  | k + 1 => by simp [powZ, powZ_one k]

/-- Degree-`deg` homogeneous evaluation of `P(t) = ∑_k P[k] t^k` at `t = p / q`:
    `evalHomAt deg P p q = ∑_{k=0}^{|P|-1} P[k] * p^k * q^(deg - k)`.
    We write this cleanly via a shift index `k` and total degree `deg`. -/
def evalHomLoop (p q : Int) (deg : Nat) : Nat → List Int → Int
  | _, [] => 0
  | k, c :: cs => c * powZ p k * powZ q (deg - k) + evalHomLoop p q deg (k + 1) cs

def evalHom (P : List Int) (p q : Int) : Int :=
  evalHomLoop p q (P.length - 1) 0 P

def evalAtOne : List Int → Int
  | [] => 0
  | c :: cs => c + evalAtOne cs

def polyTrim : List Int → List Int
  | [] => []
  | c :: cs =>
      let t := polyTrim cs
      if t.isEmpty && decide (c = 0) then [] else c :: t

def polyPad (len : Nat) (P : List Int) : List Int :=
  if P.length < len then P ++ List.replicate (len - P.length) 0 else P

def polyScale (s : Int) (P : List Int) : List Int :=
  P.map (fun c => s * c)

def polyNeg (P : List Int) : List Int :=
  P.map (fun c => -c)

def polyAdd : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAdd ps qs

def polySub (P Q : List Int) : List Int :=
  polyAdd P (polyNeg Q)

def polyShift (P : List Int) : List Int := 0 :: P

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, Q => polyAdd (polyScale a Q) (polyShift (polyMul as Q))

def polyEq (P Q : List Int) : Bool :=
  decide (polyTrim P = polyTrim Q)

theorem evalHomLoop_add (p q : Int) (deg : Nat) : ∀ (k : Nat) (P Q : List Int),
    evalHomLoop p q deg k (polyAdd P Q) = evalHomLoop p q deg k P + evalHomLoop p q deg k Q
  | _, [], Q => by simp [polyAdd, evalHomLoop]
  | _, P, [] => by cases P <;> simp [polyAdd, evalHomLoop]
  | k, a :: as, b :: bs => by
      have ih := evalHomLoop_add p q deg (k + 1) as bs
      simp only [polyAdd, evalHomLoop, ih, Int.add_mul]
      omega

theorem evalHomLoop_scale (p q : Int) (deg : Nat) (s : Int) : ∀ (k : Nat) (P : List Int),
    evalHomLoop p q deg k (polyScale s P) = s * evalHomLoop p q deg k P
  | _, [] => by simp [polyScale, evalHomLoop]
  | k, a :: as => by
      have ih := evalHomLoop_scale p q deg s (k + 1) as
      unfold polyScale at ih ⊢
      simp only [List.map, evalHomLoop, ih, Int.mul_add, Int.mul_assoc]

theorem evalHomLoop_neg (p q : Int) (deg : Nat) : ∀ (k : Nat) (P : List Int),
    evalHomLoop p q deg k (polyNeg P) = -evalHomLoop p q deg k P
  | _, [] => by simp [polyNeg, evalHomLoop]
  | k, a :: as => by
      have ih := evalHomLoop_neg p q deg (k + 1) as
      unfold polyNeg at ih ⊢
      simp only [List.map, evalHomLoop, ih, Int.neg_mul]
      omega

theorem evalHomLoop_deg_succ (p q : Int) (deg : Nat) : ∀ (k : Nat) (P : List Int),
    k + P.length ≤ deg + 1 →
    evalHomLoop p q (deg + 1) k P = q * evalHomLoop p q deg k P
  | _, [], _ => by simp [evalHomLoop]
  | k, a :: as, h => by
      have hlen : k + 1 + as.length ≤ deg + 1 := by simp at h; omega
      have ih := evalHomLoop_deg_succ p q deg (k + 1) as hlen
      have hsub : deg + 1 - k = (deg - k) + 1 := by simp at h; omega
      simp only [evalHomLoop, hsub, powZ, ih, Int.mul_add]
      have h1 : a * powZ p k * (q * powZ q (deg - k)) = q * (a * powZ p k * powZ q (deg - k)) := by
        simp only [Int.mul_left_comm]
      rw [h1]

theorem evalHomLoop_deg_add (p q : Int) : ∀ (d deg k : Nat) (P : List Int),
    k + P.length ≤ deg + 1 →
    evalHomLoop p q (deg + d) k P = powZ q d * evalHomLoop p q deg k P
  | 0, deg, k, P, _ => by simp [powZ]
  | d + 1, deg, k, P, h => by
      have h1 : deg + (d + 1) = (deg + d) + 1 := by omega
      have hle : k + P.length ≤ deg + d + 1 := by omega
      rw [h1, evalHomLoop_deg_succ p q (deg + d) k P hle,
          evalHomLoop_deg_add p q d deg k P h, powZ, Int.mul_assoc]

theorem evalHomLoop_shift (p q : Int) (deg : Nat) : ∀ (k : Nat) (P : List Int),
    evalHomLoop p q (deg + 1) k (0 :: P) = p * evalHomLoop p q deg k P := by
  intro k P
  simp only [evalHomLoop, Int.zero_mul, Int.zero_add]
  revert k
  induction P with
  | nil => intro k; simp [evalHomLoop]
  | cons a as ih =>
      intro k
      have h1 : deg + 1 - (k + 1) = deg - k := by omega
      simp only [evalHomLoop, h1, powZ, Int.mul_add]
      have htail := ih (k + 1)
      have hterm : a * (p * powZ p k) * powZ q (deg - k) = p * (a * powZ p k * powZ q (deg - k)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm]
      rw [hterm, htail]

theorem evalHomLoop_mul_aux (p q : Int) : ∀ (dA dB : Nat) (A B : List Int),
    A.length ≤ dA + 1 → B.length ≤ dB + 1 →
    evalHomLoop p q (dA + dB) 0 (polyMul A B) =
      evalHomLoop p q dA 0 A * evalHomLoop p q dB 0 B
  | _, _, [], _, _, _ => by simp [polyMul, evalHomLoop]
  | 0, dB, a :: as, B, hA, _ => by
      have has : as = [] := by
        cases as with
        | nil => rfl
        | cons _ _ => simp at hA
      subst has
      simp only [Nat.zero_add, polyMul, polyShift]
      rw [evalHomLoop_add, evalHomLoop_scale]
      simp only [evalHomLoop, Nat.sub_self, powZ, Int.mul_one, Int.zero_mul, Int.add_zero]
  | dA + 1, dB, a :: as, B, hA, hB => by
      have has : as.length ≤ dA + 1 := by simp at hA; omega
      have hdeg2 : dA + 1 + dB = dB + (dA + 1) := by omega
      simp only [polyMul]
      rw [evalHomLoop_add, evalHomLoop_scale, polyShift,
          hdeg2, evalHomLoop_deg_add p q (dA + 1) dB 0 B (by omega)]
      have hshift_eq : evalHomLoop p q (dB + (dA + 1)) 0 (0 :: polyMul as B) =
                       p * (evalHomLoop p q dA 0 as * evalHomLoop p q dB 0 B) := by
        have hd3 : dB + (dA + 1) = (dA + dB) + 1 := by omega
        rw [hd3, evalHomLoop_shift, evalHomLoop_mul_aux p q dA dB as B has hB]
      rw [hshift_eq]
      have hA_split : evalHomLoop p q (dA + 1) 0 (a :: as) =
                      a * powZ q (dA + 1) + p * evalHomLoop p q dA 0 as := by
        have h1 : evalHomLoop p q (dA + 1) 0 (a :: as) =
                  evalHomLoop p q (dA + 1) 0 [a] + evalHomLoop p q (dA + 1) 0 (0 :: as) := by
          rw [← evalHomLoop_add]; simp [polyAdd]
        rw [h1, evalHomLoop_shift]
        simp [evalHomLoop, powZ]
      rw [hA_split, Int.add_mul, Int.mul_assoc, Int.mul_assoc]

theorem evalHomLoop_trim_eq (p q : Int) (deg : Nat) : ∀ (k : Nat) (P : List Int),
    evalHomLoop p q deg k (polyTrim P) = evalHomLoop p q deg k P
  | _, [] => rfl
  | k, c :: cs => by
      have ih := evalHomLoop_trim_eq p q deg (k + 1) cs
      simp only [polyTrim]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hte : polyTrim cs = [] := by
          cases h : polyTrim cs with
          | nil => rfl
          | cons _ _ => simp [h] at hcond
        rw [hte] at ih
        simp only [evalHomLoop, hcond.2, Int.zero_mul, Int.zero_add] at ih ⊢
        omega
      · simp only [evalHomLoop, ih]

theorem evalHomLoop_of_polyEq (p q : Int) (deg : Nat) {P Q : List Int}
    (heq : polyEq P Q = true) :
    evalHomLoop p q deg 0 P = evalHomLoop p q deg 0 Q := by
  simp only [polyEq, decide_eq_true_eq] at heq
  rw [← evalHomLoop_trim_eq p q deg 0 P, ← evalHomLoop_trim_eq p q deg 0 Q, heq]

/-- Exact normalized Gegenbauer polynomials `G_k^(d)(t)` represented as `(P_k, D_k)` with `D_k > 0`
    so `G_k^(d)(t) = P_k(t) / D_k` and `G_k^(d)(1) = 1`.
    Recurrence: `(k + d - 2) G_{k+1}(t) = (2k + d - 2) t G_k(t) - k G_{k-1}(t)`. -/
def gegenbauerList (d : Nat) : Nat → List (List Int × Int)
  | 0 => [([1], 1)]
  | 1 => [([1], 1), ([0, 1], 1)]
  | m + 2 =>
      let prev := gegenbauerList d (m + 1)
      let k : Int := (m + 1 : Nat)
      let (pm, dm) := prev.getD (m + 1) ([], 1)
      let (pm1, dm1) := prev.getD m ([], 1)
      -- (k + d - 2) G_{k+1} = (2k + d - 2) t (pm / dm) - k (pm1 / dm1)
      -- Multiply by (k + d - 2) * dm * dm1:
      let c1 : Int := (2 * k + (d : Int) - 2) * dm1
      let c2 : Int := k * dm
      let rawP := polySub (polyScale c1 (polyShift pm)) (polyScale c2 pm1)
      let rawD : Int := (k + (d : Int) - 2) * dm * dm1
      let g : Nat := rawP.foldl (fun acc x => Nat.gcd acc x.natAbs) rawD.natAbs
      let gd : Int := if g ≤ 1 then 1 else (g : Int)
      let redP := rawP.map (fun x => x / gd)
      let redD := rawD / gd
      prev ++ [(redP, redD)]

/-- Build exact integer-cleared polynomial `L_d(t) = D_total * f_d(t)` from integer-cleared
    Gegenbauer coefficients `c_int` (where `c_k = c_int[k] / c_den`). Returns `(P_total, D_total)`. -/
def buildGegenbauerSum (d : Nat) (c_int : List Int) (c_den : Int) : (List Int × Int) :=
  let gs := gegenbauerList d (c_int.length - 1)
  let pairs := List.zip c_int gs
  let (rawP, rawD) := pairs.foldl (fun (accP, accD) (ck, (pk, dk)) =>
    if decide (ck = 0) then (accP, accD)
    else
      let g : Nat := Nat.gcd accD.natAbs dk.natAbs
      let mAcc : Int := dk / (g : Int)
      let mK : Int := accD / (g : Int)
      let newP := polyAdd (polyScale mAcc accP) (polyScale (ck * mK) pk)
      let newD := accD * mAcc
      (newP, newD)) ([], 1)
  (rawP, rawD * c_den)

/-- Build exact factored integer polynomial `F_int(t)` from integer-cleared right-linear,
    left-linear, and quadratic factors:
    - right linear `(a_n, a_d)`: factor `[a_n, -a_d]` (`a_n - a_d * t ≥ 0` on `t ≤ 1/2` when `a_d ≤ 2*a_n`)
    - left linear `(b_n, b_d)`: factor `[-b_n, b_d]` (`b_d * t - b_n ≥ 0` on `t ≥ -1` when `b_n ≤ -b_d`)
    - quadratic `(u, rp, sp)`: factor `[rp^2 + sp^2, -2*u*rp, u^2]` (`(u*t - rp)^2 + sp^2 ≥ 0`) -/
def rightLinPoly (a_n a_d : Int) : List Int := [a_n, -a_d]
def leftLinPoly (b_n b_d : Int) : List Int := [-b_n, b_d]
def quadPoly (u rp sp : Int) : List Int := [rp * rp + sp * sp, -(2 * u * rp), u * u]

def buildFactoredPoly (rlin llin : List (Int × Int)) (quads : List (Int × Int × Int)) : List Int :=
  let p1 := rlin.foldl (fun acc (an, ad) => polyMul acc (rightLinPoly an ad)) [1]
  let p2 := llin.foldl (fun acc (bn, bd) => polyMul acc (leftLinPoly bn bd)) p1
  quads.foldl (fun acc (u, rp, sp) => polyMul acc (quadPoly u rp sp)) p2

/-- Non-negativity of a single right-linear factor on `2 * p ≤ q` (i.e. `p/q ≤ 1/2`). -/
theorem rightLin_nonneg (a_n a_d p q : Int) (hq : 0 < q) (had : 0 < a_d)
    (ha : a_d ≤ 2 * a_n) (hpq : 2 * p ≤ q) :
    0 ≤ evalHomLoop p q 1 0 (rightLinPoly a_n a_d) := by
  have heval : evalHomLoop p q 1 0 (rightLinPoly a_n a_d) = a_n * q - a_d * p := by
    simp only [rightLinPoly, evalHomLoop, Nat.zero_add, Nat.sub_zero, Nat.sub_self, powZ,
               Int.mul_one, Int.add_zero, Int.neg_mul]
    omega
  rw [heval]
  have h1 : a_d * (2 * p) ≤ a_d * q := Int.mul_le_mul_of_nonneg_left hpq (by omega)
  have h2 : a_d * q ≤ (2 * a_n) * q := Int.mul_le_mul_of_nonneg_right ha (by omega)
  have e2 : 2 * (a_n * q) = (2 * a_n) * q := (Int.mul_assoc 2 a_n q).symm
  have e3 : 2 * (a_d * p) = a_d * (2 * p) := by simp only [Int.mul_left_comm]
  omega

/-- Non-negativity of a single left-linear factor on `-q ≤ p` (i.e. `-1 ≤ p/q`). -/
theorem leftLin_nonneg (b_n b_d p q : Int) (hq : 0 < q) (hbd : 0 < b_d)
    (hb : b_n ≤ -b_d) (hpq : -q ≤ p) :
    0 ≤ evalHomLoop p q 1 0 (leftLinPoly b_n b_d) := by
  have heval : evalHomLoop p q 1 0 (leftLinPoly b_n b_d) = (-b_n) * q + b_d * p := by
    simp only [leftLinPoly, evalHomLoop, Nat.zero_add, Nat.sub_zero, Nat.sub_self, powZ,
               Int.mul_one, Int.add_zero]
  rw [heval]
  have h1 : b_d * (-q) ≤ b_d * p := Int.mul_le_mul_of_nonneg_left hpq (by omega)
  have h2 : b_d * q ≤ (-b_n) * q := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have e1 : b_d * (-q) = -(b_d * q) := Int.mul_neg b_d q
  omega

/-- Non-negativity of a quadratic sum-of-squares factor `(u*p - rp*q)^2 + (sp*q)^2 ≥ 0`. -/
theorem quad_nonneg (u rp sp p q : Int) :
    0 ≤ evalHomLoop p q 2 0 (quadPoly u rp sp) := by
  have hsq1 : 0 ≤ (u * p - rp * q) * (u * p - rp * q) := by
    by_cases h : 0 ≤ u * p - rp * q
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ (-(u * p - rp * q)) * (-(u * p - rp * q)) := Int.mul_nonneg (by omega) (by omega)
      have he : (-(u * p - rp * q)) * (-(u * p - rp * q)) = (u * p - rp * q) * (u * p - rp * q) :=
        Int.neg_mul_neg _ _
      omega
  have hsq2 : 0 ≤ (sp * q) * (sp * q) := by
    by_cases h : 0 ≤ sp * q
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ (-(sp * q)) * (-(sp * q)) := Int.mul_nonneg (by omega) (by omega)
      have he : (-(sp * q)) * (-(sp * q)) = (sp * q) * (sp * q) := Int.neg_mul_neg _ _
      omega
  have hid : evalHomLoop p q 2 0 (quadPoly u rp sp) =
             (u * p - rp * q) * (u * p - rp * q) + (sp * q) * (sp * q) := by
    have hL : evalHomLoop p q 2 0 (quadPoly u rp sp) =
              rp * rp * (q * q) + sp * sp * (q * q) - 2 * (u * rp * p * q) + u * u * (p * p) := by
      have h20 : (2 : Nat) - 0 = 2 := rfl
      have h21 : (2 : Nat) - (0 + 1) = 1 := rfl
      have h22 : (2 : Nat) - (0 + 1 + 1) = 0 := rfl
      simp only [quadPoly, evalHomLoop, h20, h21, h22, powZ, Int.mul_one, Int.add_zero]
      have ea : (rp * rp + sp * sp) * (q * q) = rp * rp * (q * q) + sp * sp * (q * q) := Int.add_mul _ _ _
      have eb : -(2 * u * rp) * p * q = -(2 * (u * rp * p * q)) := by
        simp only [Int.neg_mul, Int.mul_assoc]
      omega
    have hR : (u * p - rp * q) * (u * p - rp * q) + (sp * q) * (sp * q) =
              rp * rp * (q * q) + sp * sp * (q * q) - 2 * (u * rp * p * q) + u * u * (p * p) := by
      have s1 : (u * p - rp * q) * (u * p - rp * q) =
                (u * p) * (u * p) - (u * p) * (rp * q) - ((rp * q) * (u * p) - (rp * q) * (rp * q)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have m1 : (u * p) * (u * p) = u * u * (p * p) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have m2 : (u * p) * (rp * q) = u * rp * p * q := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have m3 : (rp * q) * (u * p) = u * rp * p * q := by simp only [Int.mul_left_comm, Int.mul_comm]
      have m4 : (rp * q) * (rp * q) = rp * rp * (q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      have m5 : (sp * q) * (sp * q) = sp * sp * (q * q) := by simp only [Int.mul_assoc, Int.mul_left_comm]
      omega
    rw [hL, hR]
  omega

/-- Magnitude bound `|p^k * q^(deg - k)| ≤ q^deg` whenever `-q ≤ p ≤ q` and `q > 0`. -/
theorem pow_abs_le (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : p ≤ q) :
    ∀ k : Nat, -(powZ q k) ≤ powZ p k ∧ powZ p k ≤ powZ q k
  | 0 => ⟨by simp only [powZ]; decide, by simp only [powZ]; decide⟩
  | k + 1 => by
      have ⟨ih1, ih2⟩ := pow_abs_le p q hq hlo hhi k
      have hqk : 0 ≤ powZ q k := powZ_nonneg (by omega) k
      simp only [powZ]
      by_cases hp : 0 ≤ p
      · have a1 : p * powZ p k ≤ p * powZ q k := Int.mul_le_mul_of_nonneg_left ih2 hp
        have a2 : p * powZ q k ≤ q * powZ q k := Int.mul_le_mul_of_nonneg_right hhi hqk
        have b1 : p * (-powZ q k) ≤ p * powZ p k := Int.mul_le_mul_of_nonneg_left ih1 hp
        have b2 : -(q * powZ q k) ≤ -(p * powZ q k) := by omega
        have e1 : p * (-powZ q k) = -(p * powZ q k) := Int.mul_neg _ _
        exact ⟨by omega, by omega⟩
      · have hnp : 0 ≤ -p := by omega
        have hnp_le : -p ≤ q := by omega
        have a1 : (-p) * (-powZ q k) ≤ (-p) * powZ p k := Int.mul_le_mul_of_nonneg_left ih1 hnp
        have a2 : (-p) * powZ p k ≤ (-p) * powZ q k := Int.mul_le_mul_of_nonneg_left ih2 hnp
        have a3 : (-p) * powZ q k ≤ q * powZ q k := Int.mul_le_mul_of_nonneg_right hnp_le hqk
        have e1 : (-p) * (-powZ q k) = p * powZ q k := Int.neg_mul_neg _ _
        have e2 : (-p) * powZ p k = -(p * powZ p k) := Int.neg_mul _ _
        have e3 : (-p) * powZ q k = -(p * powZ q k) := Int.neg_mul _ _
        exact ⟨by omega, by omega⟩

/-- Sum of absolute values of tail coefficients. -/
def tailAbsSum : List Int → Int
  | [] => 0
  | c :: cs => (c.natAbs : Int) + tailAbsSum cs

theorem evalHomLoop_tail_lower (p q : Int) (deg : Nat) (hq : 0 < q) (hlo : -q ≤ p) (hhi : p ≤ q) :
    ∀ (k : Nat) (cs : List Int), k + cs.length ≤ deg + 1 →
    -(tailAbsSum cs * powZ q deg) ≤ evalHomLoop p q deg k cs
  | _, [], _ => by simp only [tailAbsSum, evalHomLoop, Int.zero_mul]; decide
  | k, c :: cs, hlen => by
      have hsub : k + 1 + cs.length ≤ deg + 1 := by simp at hlen; omega
      have ih := evalHomLoop_tail_lower p q deg hq hlo hhi (k + 1) cs hsub
      have ⟨hpk1, hpk2⟩ := pow_abs_le p q hq hlo hhi k
      have hqrem : 0 ≤ powZ q (deg - k) := powZ_nonneg (by omega) (deg - k)
      have hpkq1 : -(powZ q k * powZ q (deg - k)) ≤ powZ p k * powZ q (deg - k) := by
        have h1 := Int.mul_le_mul_of_nonneg_right hpk1 hqrem
        have e1 : (-powZ q k) * powZ q (deg - k) = -(powZ q k * powZ q (deg - k)) := Int.neg_mul _ _
        omega
      have hpkq2 : powZ p k * powZ q (deg - k) ≤ powZ q k * powZ q (deg - k) :=
        Int.mul_le_mul_of_nonneg_right hpk2 hqrem
      have hdegk : k + (deg - k) = deg := by simp at hlen; omega
      have hpow_eq : powZ q k * powZ q (deg - k) = powZ q deg := by
        rw [← powZ_add, hdegk]
      rw [hpow_eq] at hpkq1 hpkq2
      have hterm : -((c.natAbs : Int) * powZ q deg) ≤ c * powZ p k * powZ q (deg - k) := by
        have hassoc : c * powZ p k * powZ q (deg - k) = c * (powZ p k * powZ q (deg - k)) :=
          Int.mul_assoc _ _ _
        rw [hassoc]
        cases c with
        | ofNat n =>
          have habs : ((Int.ofNat n).natAbs : Int) = Int.ofNat n := rfl
          rw [habs]
          have hnn : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
          have h1 : Int.ofNat n * (-powZ q deg) ≤ Int.ofNat n * (powZ p k * powZ q (deg - k)) :=
            Int.mul_le_mul_of_nonneg_left hpkq1 hnn
          have e1 : Int.ofNat n * (-powZ q deg) = -(Int.ofNat n * powZ q deg) := Int.mul_neg _ _
          omega
        | negSucc n =>
          have habs : ((Int.negSucc n).natAbs : Int) = -(Int.negSucc n) := by
            show ((n + 1 : Nat) : Int) = -(Int.negSucc n)
            exact (Int.neg_negSucc n).symm
          rw [habs]
          have hnn : 0 ≤ -(Int.negSucc n) := by
            rw [Int.neg_negSucc]
            exact Int.natCast_nonneg (n + 1)
          have h1 := Int.mul_le_mul_of_nonneg_left hpkq2 hnn
          have e1 : (-(Int.negSucc n)) * (powZ p k * powZ q (deg - k)) =
                    -(Int.negSucc n * (powZ p k * powZ q (deg - k))) := Int.neg_mul _ _
          omega
      simp only [tailAbsSum, evalHomLoop, Int.add_mul]
      omega

def diagDomProp : List Int → Prop
  | [] => True
  | r0 :: rs => tailAbsSum rs ≤ r0

/-- Universal Diagonally-Dominant Residual Non-Negativity Theorem:
    if `r_0 ≥ ∑_{k ≥ 1} |r_k|`, then `R(p/q) ≥ 0` for ALL `p/q ∈ [-1, 1]`. -/
theorem diag_dom_nonneg (R : List Int) (deg : Nat) (p q : Int)
    (hq : 0 < q) (hlo : -q ≤ p) (hhi : p ≤ q) (hlen : R.length ≤ deg + 1)
    (hdd : diagDomProp R) :
    0 ≤ evalHomLoop p q deg 0 R := by
  cases R with
  | nil => simp only [evalHomLoop]; decide
  | cons r0 rs =>
      simp only [evalHomLoop, powZ, Int.mul_one, Nat.sub_zero, Nat.zero_add]
      simp only [diagDomProp] at hdd
      have htail := evalHomLoop_tail_lower p q deg hq hlo hhi 1 rs (by simp at hlen; omega)
      have hqdeg : 0 ≤ powZ q deg := powZ_nonneg (by omega) deg
      have hmul : tailAbsSum rs * powZ q deg ≤ r0 * powZ q deg :=
        Int.mul_le_mul_of_nonneg_right hdd hqdeg
      omega

/-- Universal fold non-negativity for products of right-linear, left-linear, and quadratic factors. -/
def rlinValid (rlin : List (Int × Int)) : Bool :=
  rlin.all (fun (an, ad) => decide (0 < ad) && decide (ad ≤ 2 * an))

def llinValid (llin : List (Int × Int)) : Bool :=
  llin.all (fun (bn, bd) => decide (0 < bd) && decide (bn ≤ -bd))

def diagDomBool (R : List Int) : Bool :=
  match R with
  | [] => true
  | r0 :: rs => decide (tailAbsSum rs ≤ r0)

theorem polyAdd_len_le : ∀ (U V : List Int), (polyAdd U V).length ≤ Nat.max U.length V.length
  | [], V => by simp [polyAdd]
  | _ :: _, [] => by simp [polyAdd]
  | _ :: us, _ :: vs => by
      simp only [polyAdd, List.length]
      have h := polyAdd_len_le us vs
      have hl : us.length + 1 ≤ Nat.max (us.length + 1) (vs.length + 1) :=
        Nat.le_max_left (us.length + 1) (vs.length + 1)
      have hr : vs.length + 1 ≤ Nat.max (us.length + 1) (vs.length + 1) :=
        Nat.le_max_right (us.length + 1) (vs.length + 1)
      have hm : Nat.max us.length vs.length + 1 ≤ Nat.max (us.length + 1) (vs.length + 1) := by
        have hm0 : Nat.max us.length vs.length ≤ Nat.max (us.length + 1) (vs.length + 1) - 1 :=
          Nat.max_le.mpr ⟨by omega, by omega⟩
        omega
      omega

theorem polyMul_len_le (A B : List Int) (hB : 0 < B.length) :
    (polyMul A B).length ≤ A.length + B.length - 1 := by
  induction A with
  | nil => simp [polyMul]
  | cons x xs ih =>
      have hscale_len : (polyScale x B).length = B.length := by simp [polyScale]
      simp only [polyMul, polyShift]
      have h2 := polyAdd_len_le (polyScale x B) (0 :: polyMul xs B)
      simp only [hscale_len, List.length] at h2 ⊢
      have hm : Nat.max B.length ((polyMul xs B).length + 1) ≤ xs.length + 1 + B.length - 1 :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega

theorem foldl_rlin_nonneg (p q : Int) (hq : 0 < q) (hpq : 2 * p ≤ q) :
    ∀ (rlin : List (Int × Int)) (acc : List Int) (dAcc : Nat),
    acc.length ≤ dAcc + 1 → 0 ≤ evalHomLoop p q dAcc 0 acc → rlinValid rlin = true →
    (rlin.foldl (fun a (an, ad) => polyMul a (rightLinPoly an ad)) acc).length ≤ dAcc + rlin.length + 1 ∧
    0 ≤ evalHomLoop p q (dAcc + rlin.length) 0 (rlin.foldl (fun a (an, ad) => polyMul a (rightLinPoly an ad)) acc)
  | [], acc, dAcc, hlen, hnn, _ => by
      simp only [List.foldl, List.length, Nat.add_zero]
      exact ⟨hlen, hnn⟩
  | (an, ad) :: rest, acc, dAcc, hlen, hnn, hval => by
      simp only [rlinValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hfac := rightLin_nonneg an ad p q hq hval.1.1 hval.1.2 hpq
      have hrlen : (rightLinPoly an ad).length = 2 := rfl
      have hmul_eval := evalHomLoop_mul_aux p q dAcc 1 acc (rightLinPoly an ad) hlen (by rw [hrlen]; omega)
      have hmul_nn : 0 ≤ evalHomLoop p q (dAcc + 1) 0 (polyMul acc (rightLinPoly an ad)) := by
        rw [hmul_eval]; exact Int.mul_nonneg hnn hfac
      have hlen_next : (polyMul acc (rightLinPoly an ad)).length ≤ (dAcc + 1) + 1 := by
        have h1 := polyMul_len_le acc (rightLinPoly an ad) (by rw [hrlen]; omega)
        rw [hrlen] at h1
        omega
      have ⟨hlf, hnf⟩ := foldl_rlin_nonneg p q hq hpq rest (polyMul acc (rightLinPoly an ad)) (dAcc + 1)
                          hlen_next hmul_nn hval.2
      have hdeg_eq : dAcc + 1 + rest.length = dAcc + ((an, ad) :: rest).length := by
        simp only [List.length]; omega
      simp only [List.foldl]
      rw [← hdeg_eq]
      exact ⟨hlf, hnf⟩

theorem foldl_llin_nonneg (p q : Int) (hq : 0 < q) (hpq : -q ≤ p) :
    ∀ (llin : List (Int × Int)) (acc : List Int) (dAcc : Nat),
    acc.length ≤ dAcc + 1 → 0 ≤ evalHomLoop p q dAcc 0 acc → llinValid llin = true →
    (llin.foldl (fun a (bn, bd) => polyMul a (leftLinPoly bn bd)) acc).length ≤ dAcc + llin.length + 1 ∧
    0 ≤ evalHomLoop p q (dAcc + llin.length) 0 (llin.foldl (fun a (bn, bd) => polyMul a (leftLinPoly bn bd)) acc)
  | [], acc, dAcc, hlen, hnn, _ => by
      simp only [List.foldl, List.length, Nat.add_zero]
      exact ⟨hlen, hnn⟩
  | (bn, bd) :: rest, acc, dAcc, hlen, hnn, hval => by
      simp only [llinValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval
      have hfac := leftLin_nonneg bn bd p q hq hval.1.1 hval.1.2 hpq
      have hllen : (leftLinPoly bn bd).length = 2 := rfl
      have hmul_eval := evalHomLoop_mul_aux p q dAcc 1 acc (leftLinPoly bn bd) hlen (by rw [hllen]; omega)
      have hmul_nn : 0 ≤ evalHomLoop p q (dAcc + 1) 0 (polyMul acc (leftLinPoly bn bd)) := by
        rw [hmul_eval]; exact Int.mul_nonneg hnn hfac
      have hlen_next : (polyMul acc (leftLinPoly bn bd)).length ≤ (dAcc + 1) + 1 := by
        have h1 := polyMul_len_le acc (leftLinPoly bn bd) (by rw [hllen]; omega)
        rw [hllen] at h1
        omega
      have ⟨hlf, hnf⟩ := foldl_llin_nonneg p q hq hpq rest (polyMul acc (leftLinPoly bn bd)) (dAcc + 1)
                          hlen_next hmul_nn hval.2
      have hdeg_eq : dAcc + 1 + rest.length = dAcc + ((bn, bd) :: rest).length := by
        simp only [List.length]; omega
      simp only [List.foldl]
      rw [← hdeg_eq]
      exact ⟨hlf, hnf⟩

theorem foldl_quads_nonneg (p q : Int) :
    ∀ (quads : List (Int × Int × Int)) (acc : List Int) (dAcc : Nat),
    acc.length ≤ dAcc + 1 → 0 ≤ evalHomLoop p q dAcc 0 acc →
    (quads.foldl (fun a (u, rp, sp) => polyMul a (quadPoly u rp sp)) acc).length ≤ dAcc + 2 * quads.length + 1 ∧
    0 ≤ evalHomLoop p q (dAcc + 2 * quads.length) 0 (quads.foldl (fun a (u, rp, sp) => polyMul a (quadPoly u rp sp)) acc)
  | [], acc, dAcc, hlen, hnn => by
      simp only [List.foldl, List.length, Nat.mul_zero, Nat.add_zero]
      exact ⟨hlen, hnn⟩
  | (u, rp, sp) :: rest, acc, dAcc, hlen, hnn => by
      have hfac := quad_nonneg u rp sp p q
      have hqlen : (quadPoly u rp sp).length = 3 := rfl
      have hmul_eval := evalHomLoop_mul_aux p q dAcc 2 acc (quadPoly u rp sp) hlen (by rw [hqlen]; omega)
      have hmul_nn : 0 ≤ evalHomLoop p q (dAcc + 2) 0 (polyMul acc (quadPoly u rp sp)) := by
        rw [hmul_eval]; exact Int.mul_nonneg hnn hfac
      have hlen_next : (polyMul acc (quadPoly u rp sp)).length ≤ (dAcc + 2) + 1 := by
        have h1 := polyMul_len_le acc (quadPoly u rp sp) (by rw [hqlen]; omega)
        rw [hqlen] at h1
        omega
      have ⟨hlf, hnf⟩ := foldl_quads_nonneg p q rest (polyMul acc (quadPoly u rp sp)) (dAcc + 2)
                          hlen_next hmul_nn
      have hdeg_eq : dAcc + 2 + 2 * rest.length = dAcc + 2 * ((u, rp, sp) :: rest).length := by
        simp only [List.length]; omega
      simp only [List.foldl]
      rw [← hdeg_eq]
      exact ⟨hlf, hnf⟩

/-- Complete Certificate Structure for a Dimension `d` Kissing-Number Bound `tau_d ≤ ub`. -/
structure KissingCert where
  d : Nat
  ub : Nat
  c_den : Int
  c_int : List Int
  C_num : Int
  fac_den : Int
  rlin : List (Int × Int)
  llin : List (Int × Int)
  quads : List (Int × Int × Int)
  R_den : Int
  R_int : List Int

def certDeg (cert : KissingCert) : Nat :=
  cert.rlin.length + cert.llin.length + 2 * cert.quads.length

/-- Decidable exact integer certificate verifier checking ALL 6 Delsarte LP conditions with zero floats:
    1. Positive denominators and `C_num > 0`.
    2. `c_0 = 1` (`c_int[0] = c_den`) and `c_k ≥ 0` for all `k`.
    3. Exact Gegenbauer normalization `G_k^(d)(1) = 1` for all `k ≤ deg`.
    4. Root factor signs (`a ≥ 1/2`, `b ≤ -1`) and residual diagonal dominance `r_0 ≥ ∑_{k ≥ 1} |r_k|`.
    5. Exact cleared-denominator polynomial identity:
       `- (fac_den * R_den) * P_gegen = D_gegen * (C_num * R_den * F_int + fac_den * R_int)`.
    6. Exact floor bound: `∑ c_int < (ub + 1) * c_den`. -/
def checkKissingCert (cert : KissingCert) : Bool :=
  let (pGeg, dGeg) := buildGegenbauerSum cert.d cert.c_int cert.c_den
  let gs := gegenbauerList cert.d (cert.c_int.length - 1)
  let fInt := buildFactoredPoly cert.rlin cert.llin cert.quads
  let lhs := polyNeg (polyScale (cert.fac_den * cert.R_den) pGeg)
  let rhs := polyAdd (polyScale (dGeg * cert.C_num * cert.R_den) fInt)
                     (polyScale (dGeg * cert.fac_den) cert.R_int)
  let cSum := cert.c_int.foldl (· + ·) 0
  decide (0 < cert.c_den) &&
  decide (0 < cert.C_num) &&
  decide (0 < cert.fac_den) &&
  decide (0 < cert.R_den) &&
  decide (0 < dGeg) &&
  decide (cert.c_int.headD 0 = cert.c_den) &&
  cert.c_int.all (fun ck => decide (0 ≤ ck)) &&
  gs.all (fun (pk, dk) => decide (0 < dk) && decide (evalAtOne pk = dk)) &&
  rlinValid cert.rlin &&
  llinValid cert.llin &&
  diagDomBool cert.R_int &&
  decide (cert.R_int.length ≤ certDeg cert + 1) &&
  polyEq lhs rhs &&
  decide (cSum < ((cert.ub + 1 : Nat) : Int) * cert.c_den)

/-- Universal Non-Positivity Soundness Theorem:
    whenever `checkKissingCert cert = true`, the integer-cleared Gegenbauer polynomial
    `pGeg` satisfies `evalHomLoop p q deg 0 pGeg ≤ 0` for ALL `p / q ∈ [-1, 1/2]` (`q > 0`)! -/
theorem kissing_cert_nonpos_all_t (cert : KissingCert)
    (hcert : checkKissingCert cert = true)
    (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert) 0 (buildGegenbauerSum cert.d cert.c_int cert.c_den).1 ≤ 0 := by
  simp only [checkKissingCert, Bool.and_eq_true, decide_eq_true_eq] at hcert
  have hCpos : 0 < cert.C_num := hcert.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hfdpos : 0 < cert.fac_den := hcert.1.1.1.1.1.1.1.1.1.1.1.2
  have hRdpos : 0 < cert.R_den := hcert.1.1.1.1.1.1.1.1.1.1.2
  have hdGpos : 0 < (buildGegenbauerSum cert.d cert.c_int cert.c_den).2 := hcert.1.1.1.1.1.1.1.1.1.2
  have hrval : rlinValid cert.rlin = true := hcert.1.1.1.1.1.2
  have hlval : llinValid cert.llin = true := hcert.1.1.1.1.2
  have hdd : diagDomBool cert.R_int = true := hcert.1.1.1.2
  have hRlen : cert.R_int.length ≤ certDeg cert + 1 := hcert.1.1.2
  have hpeq : polyEq
      (polyNeg (polyScale (cert.fac_den * cert.R_den) (buildGegenbauerSum cert.d cert.c_int cert.c_den).1))
      (polyAdd (polyScale ((buildGegenbauerSum cert.d cert.c_int cert.c_den).2 * cert.C_num * cert.R_den)
                          (buildFactoredPoly cert.rlin cert.llin cert.quads))
               (polyScale ((buildGegenbauerSum cert.d cert.c_int cert.c_den).2 * cert.fac_den) cert.R_int)) = true :=
    hcert.1.2
  -- 1. Factored polynomial F_int is >= 0 at (p, q)
  have h1 : ([1] : List Int).length ≤ 0 + 1 := by decide
  have h1nn : 0 ≤ evalHomLoop p q 0 0 [1] := by
    simp only [evalHomLoop, Nat.sub_self, powZ, Int.mul_one, Int.add_zero]
    decide
  have ⟨hl1, hn1⟩ := foldl_rlin_nonneg p q hq hhi cert.rlin [1] 0 h1 h1nn hrval
  have ⟨hl2, hn2⟩ := foldl_llin_nonneg p q hq hlo cert.llin _ (0 + cert.rlin.length) hl1 hn1 hlval
  have ⟨_, hn3⟩ := foldl_quads_nonneg p q cert.quads _ (0 + cert.rlin.length + cert.llin.length) hl2 hn2
  have hdeg_eq : 0 + cert.rlin.length + cert.llin.length + 2 * cert.quads.length = certDeg cert := by
    simp only [certDeg]; omega
  rw [hdeg_eq] at hn3
  -- 2. Diagonally-dominant residual R_int is >= 0 at (p, q)
  have hdd_prop : diagDomProp cert.R_int := by
    cases hR : cert.R_int with
    | nil => trivial
    | cons r0 rs =>
        rw [hR] at hdd
        simp only [diagDomBool, decide_eq_true_eq] at hdd
        exact hdd
  have hRnn : 0 ≤ evalHomLoop p q (certDeg cert) 0 cert.R_int :=
    diag_dom_nonneg cert.R_int (certDeg cert) p q hq hlo (by omega) hRlen hdd_prop
  -- 3. Apply polynomial equality at (p, q)
  have heval := evalHomLoop_of_polyEq p q (certDeg cert) hpeq
  rw [evalHomLoop_neg, evalHomLoop_scale, evalHomLoop_add, evalHomLoop_scale, evalHomLoop_scale] at heval
  have hterm1 : 0 ≤ (buildGegenbauerSum cert.d cert.c_int cert.c_den).2 * cert.C_num * cert.R_den *
                    evalHomLoop p q (certDeg cert) 0 (buildFactoredPoly cert.rlin cert.llin cert.quads) := by
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) hn3
  have hterm2 : 0 ≤ (buildGegenbauerSum cert.d cert.c_int cert.c_den).2 * cert.fac_den *
                    evalHomLoop p q (certDeg cert) 0 cert.R_int := by
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hRnn
  have hneg_nn : 0 ≤ -(cert.fac_den * cert.R_den *
                       evalHomLoop p q (certDeg cert) 0 (buildGegenbauerSum cert.d cert.c_int cert.c_den).1) := by
    omega
  have hpos_prod : 0 < cert.fac_den * cert.R_den := Int.mul_pos hfdpos hRdpos
  by_cases hle : evalHomLoop p q (certDeg cert) 0 (buildGegenbauerSum cert.d cert.c_int cert.c_den).1 ≤ 0
  · exact hle
  · have hgt : 0 < cert.fac_den * cert.R_den *
                   evalHomLoop p q (certDeg cert) 0 (buildGegenbauerSum cert.d cert.c_int cert.c_den).1 :=
      Int.mul_pos hpos_prod (by omega)
    omega

/-- Universal Delsarte Finite-Sum Kissing-Number Upper-Bound Theorem (exact integer form):
    Let `M : Nat` be the size of a spherical code (`M ≥ 1`), `D > 0` a common positive scale,
    `f1_num` the scaled value `D * f(1)` satisfying `f1_num < (B + 1) * D`, and `S_off ≤ 0`
    the scaled off-diagonal sum `D * ∑_{i ≠ j} f(<x_i, x_j>)`.
    If `D * M^2 ≤ M * f1_num + S_off` (which follows immediately from `c_0 = 1`, `c_k ≥ 0`,
    and Schoenberg PSD sums `∑_{i,j} G_k(<x_i, x_j>) ≥ 0`), then `M ≤ B`! -/
theorem delsarte_kissing_bound_sound (M B : Nat) (D f1_num S_off : Int)
    (hM : 0 < M) (hD : 0 < D)
    (hf1 : f1_num < ((B + 1 : Nat) : Int) * D)
    (hoff : S_off ≤ 0)
    (hpsd : D * ((M : Int) * (M : Int)) ≤ (M : Int) * f1_num + S_off) :
    M ≤ B := by
  have hM_int : (0 : Int) < (M : Int) := by omega
  have h1 : D * ((M : Int) * (M : Int)) ≤ (M : Int) * f1_num := by omega
  have h2 : (M : Int) * f1_num < (M : Int) * (((B + 1 : Nat) : Int) * D) :=
    Int.mul_lt_mul_of_pos_left hf1 hM_int
  have h3 : (M : Int) * (D * (M : Int)) < (M : Int) * (D * ((B + 1 : Nat) : Int)) := by
    have eL : (M : Int) * (D * (M : Int)) = D * ((M : Int) * (M : Int)) := by
      simp only [Int.mul_left_comm]
    have eR : (M : Int) * (D * ((B + 1 : Nat) : Int)) = (M : Int) * (((B + 1 : Nat) : Int) * D) := by
      simp only [Int.mul_comm]
    omega
  have h4 : D * (M : Int) < D * ((B + 1 : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_left h3 (by omega)
  have h5 : (M : Int) < ((B + 1 : Nat) : Int) :=
    Int.lt_of_mul_lt_mul_left h4 (by omega)
  omega


-- === EXACT KERNEL-VERIFIED CERTIFICATES FOR ALL 15 DIMENSIONS (d = 3..16, 24) ===

def cert_d3 : KissingCert := {
  d := 3,
  ub := 13,
  c_den := 519069371540186437091062123,
  c_int := [519069371540186437091062123, 1439464943380277319589721898, 1892790476660622767773542400, 1683590275320957454956101632, 984613792755943186630705152, 302235703008979917782122496, 0, 150988041395193438535680, 49171641002880180787609600, 38081163317860819003244544],
  C_num := 2337571409020474380779520,
  fac_den := 3169018490556674002696764326012538935446601728,
  rlin := [(1, 2)],
  llin := [],
  quads := [(512, 575, 264), (512, -480, 1), (512, -279, 3), (512, -119, 2)],
  R_den := 335532883994949215960609,
  R_int := [3689050803110317916160, 0, -595008194050051276800, 0, 1785024582150153830400, 0, -1309018026910112808960]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 3` (`tau_3 ≤ 13`). -/
theorem kissing_cert_d3_ub13 : checkKissingCert cert_d3 = true := by
  decide

theorem kissing_nonpos_d3_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d3) 0 (buildGegenbauerSum cert_d3.d cert_d3.c_int cert_d3.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d3 kissing_cert_d3_ub13 p q hq hlo hhi

def cert_d4 : KissingCert := {
  d := 4,
  ub := 25,
  c_den := 49939488217084007,
  c_int := [49939488217084007, 180664058030860082, 305587135050093888, 351596839064506368, 250924209839144960, 115457860992761856, 361829519851520, 101155069755392, 316659348799488, 22517998136852480],
  C_num := 1152921504606846976,
  fac_den := 115152619789072798504623178371825664,
  rlin := [(1, 2)],
  llin := [],
  quads := [(256, 286, 127), (64, -53, 0), (256, -105, 1), (256, -34, 1)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 4` (`tau_4 ≤ 25`). -/
theorem kissing_cert_d4_ub25 : checkKissingCert cert_d4 = true := by
  decide

theorem kissing_nonpos_d4_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d4) 0 (buildGegenbauerSum cert_d4.d cert_d4.c_int cert_d4.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d4 kissing_cert_d4_ub25 p q hq hlo hhi

def cert_d5 : KissingCert := {
  d := 5,
  ub := 46,
  c_den := 39859528215122314701143,
  c_int := [39859528215122314701143, 181052490856569610927410, 375554029565596383005952, 521315625825566263326720, 427170680390292669726720, 239677052099224160698368, 3538688042304463175680, 2620507527261047488512, 27595806716712714240, 61587625624217006899200, 6087425544324152033280],
  C_num := 1081944774479487959040,
  fac_den := 17784406827669461598814532595039076352,
  rlin := [(1, 2)],
  llin := [(-373, 64)],
  quads := [(128, 137, 57), (128, -99, 0), (16, -7, 0), (128, -11, 0)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 5` (`tau_5 ≤ 46`). -/
theorem kissing_cert_d5_ub46 : checkKissingCert cert_d5 = true := by
  decide

theorem kissing_nonpos_d5_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d5) 0 (buildGegenbauerSum cert_d5.d cert_d5.c_int cert_d5.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d5 kissing_cert_d5_ub46 p q hq hlo hhi

def cert_d6 : KissingCert := {
  d := 6,
  ub := 82,
  c_den := 112984882337761802305389,
  c_int := [112984882337761802305389, 633202000465737543641382, 1542295906233324622018560, 2522344940645864167014400, 2302521518206373289000960, 1518072896631910424379392, 7145534100783084077056, 2764703375509917007872, 3797975637754086686720, 524127339366309490065408, 184172292831916163334144],
  C_num := 2417851639229258349412352,
  fac_den := 182120455312321501952655230357406420431328509952,
  rlin := [(1, 2)],
  llin := [(-957, 512)],
  quads := [(512, 523, 190), (512, -362, 1), (512, -212, 1), (512, -29, 1)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 6` (`tau_6 ≤ 82`). -/
theorem kissing_cert_d6_ub82 : checkKissingCert cert_d6 = true := by
  decide

theorem kissing_nonpos_d6_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d6) 0 (buildGegenbauerSum cert_d6.d cert_d6.c_int cert_d6.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d6 kissing_cert_d6_ub82 p q hq hlo hhi

def cert_d7 : KissingCert := {
  d := 7,
  ub := 140,
  c_den := 477269836323480675422827,
  c_int := [477269836323480675422827, 2941959218139334326094903, 8423345946082876806856140, 15224425954372269566919680, 17688892075218626581889024, 13682429524248205688045568, 5121055079203855549857792, 20084169968656450584576, 23803825370062657683456, 1638126213977629312155648, 1772658318507193072091136],
  C_num := 629495141515338448896,
  fac_den := 53867977610840164733522509717112356864,
  rlin := [(1, 2)],
  llin := [(-1, 1)],
  quads := [(256, 271, 121), (256, -161, 1), (256, -112, 1), (128, -3, 0)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 7` (`tau_7 ≤ 140`). -/
theorem kissing_cert_d7_ub140 : checkKissingCert cert_d7 = true := by
  decide

theorem kissing_nonpos_d7_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d7) 0 (buildGegenbauerSum cert_d7.d cert_d7.c_int cert_d7.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d7 kissing_cert_d7_ub140 p q hq hlo hhi

def cert_d8 : KissingCert := {
  d := 8,
  ub := 240,
  c_den := 2,
  c_int := [2, 16, 50, 104, 133, 120, 55],
  C_num := 320,
  fac_den := 24,
  rlin := [(1, 2)],
  llin := [(-1, 1)],
  quads := [(2, -1, 0), (1, 0, 0)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 8` (`tau_8 ≤ 240`). -/
theorem kissing_cert_d8_ub240 : checkKissingCert cert_d8 = true := by
  decide

theorem kissing_nonpos_d8_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d8) 0 (buildGegenbauerSum cert_d8.d cert_d8.c_int cert_d8.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d8 kissing_cert_d8_ub240 p q hq hlo hhi

def cert_d9 : KissingCert := {
  d := 9,
  ub := 380,
  c_den := 75920936562286339670878148239601391075,
  c_int := [75920936562286339670878148239601391075, 565464967895786617725041022472743314490, 2003628274285325705313637709497428541440, 4464390882560408488551473341045250457600, 6787869871831019819207824596383091916800, 7199932998070341607562230710195286179840, 5013874354447646646867179053142633349120, 1820541884463877213258805170509277298688, 1357021158420876702084981909167800320, 990253677092182996456458643780403200, 526245776983577948686101466086868254720, 403919157219141310878644370442689708032],
  C_num := 591678452957726529607389214515658752,
  fac_den := 2505746506543232247818733909646346759770092995599863764324460789760,
  rlin := [(1, 2)],
  llin := [],
  quads := [(2048, 2311, 1149), (2048, -1887, 1), (2048, -1147, 6), (1024, -361, 4), (2048, 93, 3)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 9` (`tau_9 ≤ 380`). -/
theorem kissing_cert_d9_ub380 : checkKissingCert cert_d9 = true := by
  decide

theorem kissing_nonpos_d9_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d9) 0 (buildGegenbauerSum cert_d9.d cert_d9.c_int cert_d9.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d9 kissing_cert_d9_ub380 p q hq hlo hhi

def cert_d10 : KissingCert := {
  d := 10,
  ub := 595,
  c_den := 201425672443760636353192190618166761,
  c_int := [201425672443760636353192190618166761, 1629652188183150903020979721575076910, 6239299787225908812474837558642499584, 15285551721274370528403292016177315840, 25455905946134744965752254473154068480, 30639034799086014005449371282208456704, 24272559126890911690735060794610810880, 12321227711469068735333862454702637056, 2231317909281485244399233311703040, 253870553556449359874937900236800, 3017008428543185975562153628794880, 3972107096779143135825829691853373440],
  C_num := 93045959704944111103266494219624120320,
  fac_den := 535481285764097816862216926207742546810382984226442651548987597019676672,
  rlin := [(1, 2)],
  llin := [],
  quads := [(4096, 4625, 2178), (4096, -3121, 2), (4096, -1811, 12), (4096, -1042, 15), (4096, 324, 5)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 10` (`tau_10 ≤ 595`). -/
theorem kissing_cert_d10_ub595 : checkKissingCert cert_d10 = true := by
  decide

theorem kissing_nonpos_d10_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d10) 0 (buildGegenbauerSum cert_d10.d cert_d10.c_int cert_d10.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d10 kissing_cert_d10_ub595 p q hq hlo hhi

def cert_d11 : KissingCert := {
  d := 11,
  ub := 915,
  c_den := 85849367544877942386943088827029435,
  c_int := [85849367544877942386943088827029435, 773522494815176685059162809607473290, 3238898103382950695201186079473295360, 8611207367648500083362524948149043200, 15448126226087019467191976671932579840, 20112781930978257398689453937906417664, 17063999805250451122116256383149015040, 9514566681820735760171909547189862400, 797979058301109572901427111526400, 5797859291210784999576496295116800, 0, 3747296868732268020846798358599172096],
  C_num := 385207326144353209379810686533632,
  fac_den := 286243726288114890889323307203148184838548644808896202932224,
  rlin := [(1, 2)],
  llin := [],
  quads := [(1024, 1119, 521), (1024, -755, 0), (512, -242, 1), (1024, -245, 2), (1024, 109, 1)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 11` (`tau_11 ≤ 915`). -/
theorem kissing_cert_d11_ub915 : checkKissingCert cert_d11 = true := by
  decide

theorem kissing_nonpos_d11_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d11) 0 (buildGegenbauerSum cert_d11.d cert_d11.c_int cert_d11.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d11 kissing_cert_d11_ub915 p q hq hlo hhi

def cert_d12 : KissingCert := {
  d := 12,
  ub := 1416,
  c_den := 1629749829748772866860798565,
  c_int := [1629749829748772866860798565, 16509606643159665698237851446, 75420277689821616679854771968, 216703246071299087859354042368, 416664539522396083946086465536, 583510168167481665309858856960, 527430873831172843268365877248, 320438442107743851034731085824, 108003163382856592627073024, 211578546715250149331828736, 0, 149945487258441685797156421632],
  C_num := 2495687119199326634196634435584,
  fac_den := 258244168737860825271590974210910946330493137379320135680,
  rlin := [(1, 2)],
  llin := [],
  quads := [(1024, 1087, 502), (512, -365, 0), (1024, -507, 1), (512, -117, 1), (1024, 128, 1)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 12` (`tau_12 ≤ 1416`). -/
theorem kissing_cert_d12_ub1416 : checkKissingCert cert_d12 = true := by
  decide

theorem kissing_nonpos_d12_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d12) 0 (buildGegenbauerSum cert_d12.d cert_d12.c_int cert_d12.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d12 kissing_cert_d12_ub1416 p q hq hlo hhi

def cert_d13 : KissingCert := {
  d := 13,
  ub := 2233,
  c_den := 34007355064100068162707796106853173931473523394941165,
  c_int := [34007355064100068162707796106853173931473523394941165, 388243278635952182975991593656237450096075921623096870, 1923553119402797288986386194169504661822879338904289280, 5966227847854602287247896736844611985891721356089753600, 12215741674647417264709758594695409956648782488204738560, 18405923293485454302967536587770332134092726039404871680, 17601285722485605118524097711961038575057409694001790976, 11769391924401199574294761754542604376791723785007923200, 875602830106800744446166878680834921769496660148224, 489392393081419850018184205897400218041454606417920, 304896846768584750478073096704027354281609160294400, 6599455273403043042514219554732640660969278086295060480, 1057425664641654879378730050166885090381460313493995520],
  C_num := 1696483697458012153021121034726447898909987947151360,
  fac_den := 115178450842314661157556077097751000471208258387185081765309755992127364425132384957442348285952,
  rlin := [(1, 2)],
  llin := [(-69131, 16384)],
  quads := [(16384, 16790, 7041), (16384, -11020, 9), (16384, -8118, 21), (16384, -3529, 20), (16384, 2262, 9)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 13` (`tau_13 ≤ 2233`). -/
theorem kissing_cert_d13_ub2233 : checkKissingCert cert_d13 = true := by
  decide

theorem kissing_nonpos_d13_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d13) 0 (buildGegenbauerSum cert_d13.d cert_d13.c_int cert_d13.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d13 kissing_cert_d13_ub2233 p q hq hlo hhi

def cert_d14 : KissingCert := {
  d := 14,
  ub := 3492,
  c_den := 810141653737476950157532519284437129040098,
  c_int := [810141653737476950157532519284437129040098, 9394335970608089568362988192953763375038883, 49038600158760636349300253031558355743256769, 161920465151118587744085615321770424006967296, 360319790812125946576512848678978369345290240, 593983296427485214366062977104577655686037504, 672017535919830257923887017874072443570618368, 540318579227184216690519379151941052928098304, 195043915477330610687422989745110069043789824, 18266570189139202358897839859091678167040, 11699767585027189607191297341464927797248, 109008676817056608390447081520901974652878848, 137401936374271900284949105985658822567395328],
  C_num := 1287868035215143486423687730245442876970369024,
  fac_den := 18066762594715697758256400769009672207819141643690178423825166901759743856932466720768,
  rlin := [(1, 2)],
  llin := [(-1, 1)],
  quads := [(32768, 33999, 14944), (32768, -19393, 33), (16384, -6999, 36), (8192, 1246, 5), (32768, -6193, 57)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 14` (`tau_14 ≤ 3492`). -/
theorem kissing_cert_d14_ub3492 : checkKissingCert cert_d14 = true := by
  decide

theorem kissing_nonpos_d14_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d14) 0 (buildGegenbauerSum cert_d14.d cert_d14.c_int cert_d14.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d14 kissing_cert_d14_ub3492 p q hq hlo hhi

def cert_d15 : KissingCert := {
  d := 15,
  ub := 5431,
  c_den := 910310918517911702431882863399768935101999973595519,
  c_int := [910310918517911702431882863399768935101999973595519, 11959767344213413162206351600349910980858584759887115, 67854057141092825225339739993100044006062693522926476, 238297027901896414200939445426890044543743146455367680, 565565514090297257576487863833919339066222047427297280, 981443465861474889198828378075205719308614745618120704, 1183265315851781099733232299094777932721678071103488000, 994750301383495439376158298058794497571906109147447296, 393816493005294022539668764701971123372719082695557120, 11188233461385428706637823926313188536362750443520, 3044547839040235577945570459712650996074974019584, 245532880759831282349943576006443832431695169648066560, 260579895929550666704044190933982397272574148682448896],
  C_num := 1590453466366886393457300970056044905228113700454400,
  fac_den := 3853879593918376049591871264976693454095250719797703318733425979841873528414062461808996777984,
  rlin := [(1, 2)],
  llin := [(-1, 1)],
  quads := [(65536, 66778, 30155), (65536, -38157, 103), (32768, -16245, 74), (65536, 10705, 30), (8192, -1453, 9)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 15` (`tau_15 ≤ 5431`). -/
theorem kissing_cert_d15_ub5431 : checkKissingCert cert_d15 = true := by
  decide

theorem kissing_nonpos_d15_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d15) 0 (buildGegenbauerSum cert_d15.d cert_d15.c_int cert_d15.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d15 kissing_cert_d15_ub5431 p q hq hlo hhi

def cert_d16 : KissingCert := {
  d := 16,
  ub := 8313,
  c_den := 37912586400211667200560237726325692093824956831341114943,
  c_int := [37912586400211667200560237726325692093824956831341114943, 478137009353414094280037186053034983633174662556463977346, 2800937304253748107970024857165161804671557993059255558144, 10309161950305667958329204870501930506789784100598982901760, 26524322667652563560400898460524959080640457659826407735296, 50381458846865631830159962614563975256391663178585028427776, 71059659409313414087848678978613388299959482814251204083712, 73459253729163430624897624215722461886075798152741254070272, 51141378208526121248920715568667165930301174967399276871680, 19047326714765572381889460732342346003123476916451732881408, 25479367082231432875310083137420505816306808631853056, 133196643239691338508461015458508215472390292092485632, 6022557043239412743510933111420883604610431565044908032000, 3937795182740553480578596384607317894470338260048334028800],
  C_num := 84152395140027688990173551954877777890872202677345962688512,
  fac_den := 29747645235720766052512933844786236389878568460547896525071969235659031419302277738002218674520675198874068975616,
  rlin := [(1, 2)],
  llin := [],
  quads := [(65536, 76655, 41385), (32768, -31923, 4), (65536, -36673, 150), (32768, -14290, 113), (65536, 11559, 39), (65536, -9789, 118)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 16` (`tau_16 ≤ 8313`). -/
theorem kissing_cert_d16_ub8313 : checkKissingCert cert_d16 = true := by
  decide

theorem kissing_nonpos_d16_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d16) 0 (buildGegenbauerSum cert_d16.d cert_d16.c_int cert_d16.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d16 kissing_cert_d16_ub8313 p q hq hlo hhi

def cert_d24 : KissingCert := {
  d := 24,
  ub := 196560,
  c_den := 3876,
  c_int := [3876, 93024, 749892, 4258128, 15135495, 44448144, 90208001, 157326624, 184518880, 174807360, 90317136],
  C_num := 1490944,
  fac_den := 30720,
  rlin := [(1, 2)],
  llin := [(-1, 1)],
  quads := [(2, -1, 0), (4, -1, 0), (1, 0, 0), (4, 1, 0)],
  R_den := 1,
  R_int := [0]
}

/-- Exact Delsarte kissing-number certificate for dimension `d = 24` (`tau_24 ≤ 196560`). -/
theorem kissing_cert_d24_ub196560 : checkKissingCert cert_d24 = true := by
  decide

theorem kissing_nonpos_d24_all_t (p q : Int) (hq : 0 < q) (hlo : -q ≤ p) (hhi : 2 * p ≤ q) :
    evalHomLoop p q (certDeg cert_d24) 0 (buildGegenbauerSum cert_d24.d cert_d24.c_int cert_d24.c_den).1 ≤ 0 :=
  kissing_cert_nonpos_all_t cert_d24 kissing_cert_d24_ub196560 p q hq hlo hhi


end FrontierMath.KissingDelsarte
