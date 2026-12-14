/-!
# Exact Formal Certification of the 10D Lattice Kissing Harmonic LP Core (`arXiv:2612.18655`)
# and Cross-Dimension Obstruction Atlas (`d = 3..24`, `d ≥ 10`, `d ≥ 18`)

Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
zero `Classical.choice`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom
axioms; every public theorem depends at most on `[propext, Quot.sound]`).

## Contents
1. **Part 1 — Exact Gegenbauer Degree-4 Polynomial & Universal Global Minima:**
   Normalized $P_4^{(d)}(t) = ((d+2)(d+4) t^4 - 6(d+2) t^2 + 3)/(d^2 - 1)$, exact specialization
   at $d = 10$ to Li & Zong's Lemma 6.10 polynomial $P(t) = (56 t^4 - 24 t^2 + 1)/33$, key
   rational evaluations, and universal completed-square global minima
   $P(t) \ge -1/21$ ($d = 10$) and $P_4^{(d)}(t) \ge -6/((d-1)(d+4))$ ($\forall d \ge 2$).
2. **Part 2 — Unconditional Traceless Symmetric 4-Tensor & Lemma 6.10 PSD Inequality:**
   Exact integer traceless 4-tensor $\tilde{T}_{ijkl}^{(d)}(x)$ in arbitrary dimension $d$,
   universal trace-vanishing $\sum_i \tilde{T}_{iikl}^{(d)}(x) = 0$, universal Gram identity
   $\sum_{i,j,k,l} \tilde{T}_{ijkl}^{(d)}(x)\tilde{T}_{ijkl}^{(d)}(y) = (d+2)(d+4)\,P_{4,\mathrm{num}}^{(d)}(\langle x, y \rangle, N)$,
   and unconditional Schoenberg–Gegenbauer positivity for any finite spherical configuration
   with zero external PSD hypothesis (`lemma610_unconditional_psd`).
3. **Part 3 — Exact Universal Certification of `arXiv:2612.18655` Theorem 1.4 (`d = 10`):**
   Exact denominator-cleared $F_h(\mu)$ and $G_h(\mu)$ (`× 1320000`), strict positivity of
   $G_6(4) = 239/13750 > 0$, universal positivity $G_h(2) > 0$ for all $h \in \mathbb{N}$,
   universal degree-4 Bernstein positivity of $F_h(\mu) > 0$ on $\mu \in [2, 3]$ ($0 \le h \le 18$)
   and $\mu \in [3, 4]$ ($0 \le h \le 10$), exact $n_L$-cancellation, and the exact aggregate
   implication $s(L) \le 166 \implies 2 s(L) \le 332 < 336$ (with tightness at $s = 166$ vs $167$).
4. **Part 4 — Unconditional Lower-Bound Lattice Witness (`2 Λ_{10}`, `κ*(B^{10}) ≥ 336`):**
   Explicit integral lattice $L_{336} = \{(x, y) \in \frac{1}{2} E_8 \times A_2 : \phi_{E_8}(x) = \phi_{2A_2}(y)\}$
   with Gram form $\sum_{i=0}^8 u_i v_i + 3 u_9 v_9$, proved to be an additive subgroup of
   $\mathbb{Z}^{10}$ of minimum squared norm $\ge 8$ universally over all nonzero vectors,
   together with an explicit strictly sorted list of 336 minimal vectors of squared norm 8
   whose distinct pairs automatically satisfy $\langle u, v \rangle / 8 \le 1/2$.
5. **Part 5 — Cross-Dimension Transfer & Universal Obstruction Certificates:**
   - Parametric degree-4 even antipodal Delsarte LP for all $3 \le d \le 9$
     ($s \le 3d(d+2)/(10-d)$, matching $\kappa^* \le 12, 24, 42, 72, 126, 240, 594$).
   - Universal 2-point Farkas obstruction proving pure degree-4 even antipodal LP is
     infeasible for ALL $d \ge 10$.
   - Exact $P_4^{(d)}(1/2) = (d^2 - 18d + 8)/(16(d^2-1))$ reflection symmetry around $d = 9$,
     sign-flip wall at $d \ge 18$, and universal 2-point Farkas obstruction proving pure
     degree-6 even antipodal LP is infeasible for ALL $d \ge 18$ via the **exact same**
     quadratic factor $(d^2 - 18d + 8)$.
-/

namespace LatticeKissing10D

/-! ## Section 0: Pure-`Init` Constructive Polynomial Reflection & Finite Sums -/

private inductive ZExpr where
  | const : Int → ZExpr
  | var : Nat → ZExpr
  | add : ZExpr → ZExpr → ZExpr
  | sub : ZExpr → ZExpr → ZExpr
  | mul : ZExpr → ZExpr → ZExpr
  | neg : ZExpr → ZExpr

private instance : Add ZExpr := ⟨ZExpr.add⟩
private instance : Sub ZExpr := ⟨ZExpr.sub⟩
private instance : Mul ZExpr := ⟨ZExpr.mul⟩
private instance : Neg ZExpr := ⟨ZExpr.neg⟩
private instance (n : Nat) : OfNat ZExpr n := ⟨ZExpr.const (Int.ofNat n)⟩

private def getVar (env : List Int) : Nat → Int
  | 0 => match env with | [] => 0 | x :: _ => x
  | n + 1 => match env with | [] => 0 | _ :: xs => getVar xs n

private def evalZExpr (env : List Int) : ZExpr → Int
  | .const c => c
  | .var i => getVar env i
  | .add a b => evalZExpr env a + evalZExpr env b
  | .sub a b => evalZExpr env a - evalZExpr env b
  | .mul a b => evalZExpr env a * evalZExpr env b
  | .neg a => -(evalZExpr env a)

private abbrev Mon := List Nat
private abbrev Poly := List (Int × Mon)

private def evalMon (env : List Int) : Mon → Int
  | [] => 1
  | i :: is => getVar env i * evalMon env is

private def evalPoly (env : List Int) : Poly → Int
  | [] => 0
  | (c, m) :: rest => c * evalMon env m + evalPoly env rest

private def zEqZero : Int → Bool
  | .ofNat 0 => true
  | _ => false

private theorem zEqZero_eq_true (c : Int) (h : zEqZero c = true) : c = 0 := by
  cases c with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ => cases h

private def zEq (a b : Int) : Bool := zEqZero (Int.sub a b)

private theorem zEq_eq_true (a b : Int) : zEq a b = true ↔ a = b := by
  constructor
  · intro h
    have h0 : a - b = 0 := zEqZero_eq_true (Int.sub a b) h
    omega
  · intro h
    subst h
    unfold zEq
    have hs : Int.sub a a = 0 := Int.sub_self a
    rw [hs]
    rfl

private def zLt (a b : Int) : Bool :=
  match Int.sub a b with
  | .negSucc _ => true
  | .ofNat _ => false

private theorem zLt_eq_true (a b : Int) : zLt a b = true ↔ a < b := by
  unfold zLt
  cases h : Int.sub a b with
  | ofNat n =>
    have hs : a - b = (n : Int) := h
    constructor
    · intro hf; cases hf
    · intro hlt; omega
  | negSucc n =>
    have hs : a - b = -(n : Int) - 1 := by
      have : Int.negSucc n = -(n : Int) - 1 := by omega
      rw [← this]; exact h
    constructor
    · intro _; omega
    · intro _; rfl

private abbrev zv0 : ZExpr := .var 0
private abbrev zv1 : ZExpr := .var 1
private abbrev zv2 : ZExpr := .var 2
private abbrev zv3 : ZExpr := .var 3
private abbrev zv4 : ZExpr := .var 4
private abbrev zv5 : ZExpr := .var 5
private abbrev zv6 : ZExpr := .var 6
private abbrev zv7 : ZExpr := .var 7
private abbrev zv8 : ZExpr := .var 8
private abbrev zv9 : ZExpr := .var 9
private abbrev zv10 : ZExpr := .var 10
private abbrev zv11 : ZExpr := .var 11
private abbrev zv12 : ZExpr := .var 12
private abbrev zv13 : ZExpr := .var 13
private abbrev zv14 : ZExpr := .var 14
private abbrev zv15 : ZExpr := .var 15
private abbrev zv16 : ZExpr := .var 16
private abbrev zv17 : ZExpr := .var 17
private abbrev zv18 : ZExpr := .var 18
private abbrev zv19 : ZExpr := .var 19

private def insertVar (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: js => match Nat.ble i j with | true => i :: j :: js | false => j :: insertVar i js

private def mulMon : Mon → Mon → Mon
  | [], m2 => m2
  | i :: is, m2 => insertVar i (mulMon is m2)

private def monCmp : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | i :: is, j :: js =>
    match Nat.blt i j with
    | true => .lt
    | false =>
      match Nat.blt j i with
      | true => .gt
      | false => monCmp is js

private def addTerm (c : Int) (m : Mon) : Poly → Poly
  | [] => match zEqZero c with | true => [] | false => [(c, m)]
  | (c', m') :: rest =>
    match monCmp m m' with
    | .lt => match zEqZero c with | true => (c', m') :: rest | false => (c, m) :: (c', m') :: rest
    | .eq =>
      let s := Int.add c c'
      match zEqZero s with | true => rest | false => (s, m') :: rest
    | .gt => (c', m') :: addTerm c m rest

private def addPoly : Poly → Poly → Poly
  | [], q => q
  | (c, m) :: rest, q => addTerm c m (addPoly rest q)

private def scalePoly (c : Int) (m : Mon) : Poly → Poly
  | [] => []
  | (c', m') :: rest => addTerm (Int.mul c c') (mulMon m m') (scalePoly c m rest)

private def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | (c, m) :: rest, q => addPoly (scalePoly c m q) (mulPoly rest q)

private def negPoly : Poly → Poly
  | [] => []
  | (c, m) :: rest => (Int.neg c, m) :: negPoly rest

private def normZExpr : ZExpr → Poly
  | .const c => match zEqZero c with | true => [] | false => [(c, [])]
  | .var i => [(1, [i])]
  | .add a b => addPoly (normZExpr a) (normZExpr b)
  | .sub a b => addPoly (normZExpr a) (negPoly (normZExpr b))
  | .mul a b => mulPoly (normZExpr a) (normZExpr b)
  | .neg a => negPoly (normZExpr a)

private theorem monCmp_eq (m1 m2 : Mon) (h : monCmp m1 m2 = .eq) : m1 = m2 := by
  induction m1 generalizing m2 with
  | nil => cases m2 with | nil => rfl | cons _ _ => cases h
  | cons i is ih =>
    cases m2 with
    | nil => cases h
    | cons j js =>
      unfold monCmp at h
      cases h1 : Nat.blt i j with
      | false =>
        rw [h1] at h
        cases h2 : Nat.blt j i with
        | false =>
          rw [h2] at h
          have hi : ¬ (i < j) := by
            intro hlt
            have : Nat.blt i j = true := Nat.blt_eq.mpr hlt
            rw [this] at h1; cases h1
          have hj : ¬ (j < i) := by
            intro hlt
            have : Nat.blt j i = true := Nat.blt_eq.mpr hlt
            rw [this] at h2; cases h2
          have hij : i = j := Nat.le_antisymm (Nat.le_of_not_lt hj) (Nat.le_of_not_lt hi)
          rw [hij, ih js h]
        | true => rw [h2] at h; cases h
      | true => rw [h1] at h; cases h

private theorem evalMon_insertVar (env : List Int) (i : Nat) (m : Mon) :
    evalMon env (insertVar i m) = getVar env i * evalMon env m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    unfold insertVar
    cases Nat.ble i j with
    | false => simp only [evalMon, ih, Int.mul_left_comm]
    | true => rfl

private theorem evalMon_mulMon (env : List Int) (m1 m2 : Mon) :
    evalMon env (mulMon m1 m2) = evalMon env m1 * evalMon env m2 := by
  induction m1 with
  | nil => simp only [mulMon, evalMon, Int.one_mul]
  | cons i is ih =>
    simp only [mulMon, evalMon_insertVar, ih, evalMon, Int.mul_assoc]

private theorem evalPoly_addTerm (env : List Int) (c : Int) (m : Mon) (p : Poly) :
    evalPoly env (addTerm c m p) = c * evalMon env m + evalPoly env p := by
  induction p with
  | nil =>
    unfold addTerm
    cases hc : zEqZero c with
    | false => rfl
    | true =>
      have h0 : c = 0 := zEqZero_eq_true c hc
      rw [h0, Int.zero_mul, Int.zero_add]
  | cons cm rest ih =>
    rcases cm with ⟨c', m'⟩
    unfold addTerm
    cases hcmp : monCmp m m' with
    | lt =>
      cases hc : zEqZero c with
      | false => rfl
      | true =>
        have h0 : c = 0 := zEqZero_eq_true c hc
        rw [h0, Int.zero_mul, Int.zero_add]
    | eq =>
      have hm : m = m' := monCmp_eq m m' hcmp
      rw [hm]
      cases hs : zEqZero (Int.add c c') with
      | false =>
        dsimp only
        rw [hs]
        simp only [evalPoly]
        change (c + c') * evalMon env m' + evalPoly env rest =
          c * evalMon env m' + (c' * evalMon env m' + evalPoly env rest)
        rw [Int.add_mul, Int.add_assoc]
      | true =>
        dsimp only
        rw [hs]
        have h0 : c + c' = 0 := zEqZero_eq_true (Int.add c c') hs
        simp only [evalPoly]
        rw [← Int.add_assoc, ← Int.add_mul, h0, Int.zero_mul, Int.zero_add]
    | gt =>
      simp only [evalPoly, ih]
      rw [Int.add_left_comm]

private theorem evalPoly_addPoly (env : List Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by
  induction p with
  | nil => simp only [addPoly, evalPoly, Int.zero_add]
  | cons cm rest ih =>
    rcases cm with ⟨c, m⟩
    simp only [addPoly, evalPoly_addTerm, ih, evalPoly, Int.add_assoc]

private theorem evalPoly_scalePoly (env : List Int) (c : Int) (m : Mon) (p : Poly) :
    evalPoly env (scalePoly c m p) = c * evalMon env m * evalPoly env p := by
  induction p with
  | nil => simp only [scalePoly, evalPoly, Int.mul_zero]
  | cons cm rest ih =>
    rcases cm with ⟨c', m'⟩
    simp only [scalePoly, evalPoly_addTerm, ih, evalPoly, evalMon_mulMon, Int.mul_add]
    have hmul : Int.mul c c' * (evalMon env m * evalMon env m') =
        c * evalMon env m * (c' * evalMon env m') := by
      change c * c' * (evalMon env m * evalMon env m') = c * evalMon env m * (c' * evalMon env m')
      rw [Int.mul_assoc c c' (evalMon env m * evalMon env m'),
          Int.mul_left_comm c' (evalMon env m) (evalMon env m'),
          ← Int.mul_assoc c (evalMon env m) (c' * evalMon env m')]
    rw [hmul]

private theorem evalPoly_mulPoly (env : List Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by
  induction p with
  | nil => simp only [mulPoly, evalPoly, Int.zero_mul]
  | cons cm rest ih =>
    rcases cm with ⟨c, m⟩
    simp only [mulPoly, evalPoly_addPoly, evalPoly_scalePoly, ih, evalPoly, Int.add_mul]

private theorem evalPoly_negPoly (env : List Int) (p : Poly) :
    evalPoly env (negPoly p) = -(evalPoly env p) := by
  induction p with
  | nil => rfl
  | cons cm rest ih =>
    rcases cm with ⟨c, m⟩
    simp only [negPoly, evalPoly, ih]
    change (-c) * evalMon env m + -(evalPoly env rest) = -(c * evalMon env m + evalPoly env rest)
    rw [Int.neg_mul, Int.neg_add]

private theorem evalPoly_normZExpr (env : List Int) (e : ZExpr) :
    evalPoly env (normZExpr e) = evalZExpr env e := by
  induction e with
  | const c =>
    unfold normZExpr
    cases hc : zEqZero c with
    | false => simp only [evalPoly, evalMon, evalZExpr, Int.mul_one, Int.add_zero]
    | true =>
      have h0 : c = 0 := zEqZero_eq_true c hc
      rw [h0]; rfl
  | var i =>
    simp only [normZExpr, evalPoly, evalMon, evalZExpr, Int.one_mul, Int.mul_one, Int.add_zero]
  | add a b iha ihb =>
    simp only [normZExpr, evalPoly_addPoly, iha, ihb, evalZExpr]
  | sub a b iha ihb =>
    simp only [normZExpr, evalPoly_addPoly, evalPoly_negPoly, iha, ihb, evalZExpr, Int.sub_eq_add_neg]
  | mul a b iha ihb =>
    simp only [normZExpr, evalPoly_mulPoly, iha, ihb, evalZExpr]
  | neg a iha =>
    simp only [normZExpr, evalPoly_negPoly, iha, evalZExpr]

private theorem zexpr_eq (env : List Int) (e1 e2 : ZExpr) (h : normZExpr e1 = normZExpr e2) :
    evalZExpr env e1 = evalZExpr env e2 := by
  rw [← evalPoly_normZExpr env e1, ← evalPoly_normZExpr env e2, h]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using hmul

private theorem mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem mul_nonneg_of_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

private theorem pos_of_mul_pos_left {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  by_cases hb : 0 < b
  · exact hb
  · have hle : b ≤ 0 := by omega
    have hneg : 0 ≤ -b := by omega
    have hmul : 0 ≤ a * (-b) := Int.mul_nonneg (by omega) hneg
    rw [Int.mul_neg] at hmul
    omega

/-! ### Elementary finite sums `sumNat` over `{0, …, d - 1}` -/

def sumNat : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def kdelta (i j : Nat) : Int :=
  if i = j then 1 else 0

private theorem kdelta_self (i : Nat) : kdelta i i = 1 := by
  simp [kdelta]

private theorem kdelta_ne {i j : Nat} (h : i ≠ j) : kdelta i j = 0 := by
  simp [kdelta, h]

private theorem kdelta_symm (i j : Nat) : kdelta i j = kdelta j i := by
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := fun hc => h hc.symm
    rw [kdelta_ne h, kdelta_ne h']

private theorem sumNat_congr (d : Nat) (f g : Nat → Int)
    (h : ∀ i, i < d → f i = g i) : sumNat d f = sumNat d g := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem sumNat_add (d : Nat) (f g : Nat → Int) :
    sumNat d (fun i => f i + g i) = sumNat d f + sumNat d g := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

private theorem sumNat_sub (d : Nat) (f g : Nat → Int) :
    sumNat d (fun i => f i - g i) = sumNat d f - sumNat d g := by
  induction d with
  | zero => rfl
  | succ n ih => simp only [sumNat, ih]; omega

private theorem sumNat_mul_left (d : Nat) (c : Int) (f : Nat → Int) :
    sumNat d (fun i => c * f i) = c * sumNat d f := by
  induction d with
  | zero => simp only [sumNat, Int.mul_zero]
  | succ n ih => simp only [sumNat, ih, Int.mul_add]

private theorem sumNat_mul_right (d : Nat) (f : Nat → Int) (c : Int) :
    sumNat d (fun i => f i * c) = sumNat d f * c := by
  induction d with
  | zero => simp only [sumNat, Int.zero_mul]
  | succ n ih => simp only [sumNat, ih, Int.add_mul]

private theorem sumNat_const (d : Nat) (c : Int) :
    sumNat d (fun _ => c) = (d : Int) * c := by
  induction d with
  | zero => simp only [sumNat, Int.ofNat_zero, Int.zero_mul]
  | succ n ih =>
    simp only [sumNat, ih]
    have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumNat_delta_zero (d k : Nat) (hk : d ≤ k) (f : Nat → Int) :
    sumNat d (fun i => kdelta i k * f i) = 0 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat, ih (Nat.le_of_succ_le hk)]
    have hne : n ≠ k := by omega
    rw [kdelta_ne hne, Int.zero_mul, Int.add_zero]

private theorem sumNat_delta_left (d k : Nat) (hk : k < d) (f : Nat → Int) :
    sumNat d (fun i => kdelta i k * f i) = f k := by
  induction d with
  | zero => omega
  | succ n ih =>
    simp only [sumNat]
    by_cases hnk : n = k
    · subst hnk
      rw [sumNat_delta_zero n n (Nat.le_refl n), kdelta_self, Int.one_mul, Int.zero_add]
    · have hklt : k < n := by omega
      rw [ih hklt, kdelta_ne hnk, Int.zero_mul, Int.add_zero]

private theorem sumNat_delta_right (d k : Nat) (hk : k < d) (f : Nat → Int) :
    sumNat d (fun i => kdelta k i * f i) = f k := by
  rw [sumNat_congr d _ (fun i => kdelta i k * f i) (fun i _ => by rw [kdelta_symm k i])]
  exact sumNat_delta_left d k hk f

private theorem sumNat_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat]
    symm
    induction n with
    | zero => rfl
    | succ k ihk => simp only [sumNat, ihk, Int.add_zero]
  | succ k ihk =>
    simp only [sumNat, ihk, sumNat_add]

private theorem sumNat_nonneg (d : Nat) (f : Nat → Int) (hf : ∀ i, i < d → 0 ≤ f i) :
    0 ≤ sumNat d f := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf n (Nat.lt_succ_self n)
    omega

/-! ## Part 1: Exact Gegenbauer Degree-4 Polynomial & Universal Global Minima -/

/-- Homogeneous numerator of normalized degree-4 Gegenbauer $P_4^{(d)}(p/q)$:
    $(d^2 - 1) q^4 P_4^{(d)}(p/q) = (d+2)(d+4) p^4 - 6(d+2) p^2 q^2 + 3 q^4$. -/
def P4_num (d p q : Int) : Int :=
  (d + 2) * (d + 4) * (p * p * p * p) - 6 * (d + 2) * (p * p) * (q * q) + 3 * (q * q * q * q)

/-- Denominator $d^2 - 1$ of normalized $P_4^{(d)}(t)$. -/
def P4_den (d : Int) : Int := d * d - 1

/-- Homogeneous numerator of Li & Zong's 10D polynomial $P(p/q) = (56 t^4 - 24 t^2 + 1)/33$. -/
def P10_num (p q : Int) : Int :=
  56 * (p * p * p * p) - 24 * (p * p) * (q * q) + q * q * q * q

/-- Denominator $33$ of Li & Zong's 10D polynomial $P(t)$. -/
def P10_den : Int := 33

/-- Exact specialization $P_4^{(10)}(t) = P(t)$ (cancelling common factor 3). -/
theorem P4_d10_eq_P10 (p q : Int) :
    P4_num 10 p q = 3 * P10_num p q ∧ P4_den 10 = 3 * P10_den := by
  constructor
  · unfold P4_num P10_num
    exact zexpr_eq [p, q]
      ((10 + 2) * (10 + 4) * (zv0 * zv0 * zv0 * zv0) - 6 * (10 + 2) * (zv0 * zv0) * (zv1 * zv1) + 3 * (zv1 * zv1 * zv1 * zv1))
      (3 * (56 * (zv0 * zv0 * zv0 * zv0) - 24 * (zv0 * zv0) * (zv1 * zv1) + zv1 * zv1 * zv1 * zv1)) rfl
  · decide

/-- Evenness $P(-t) = P(t)$. -/
theorem P10_even (p q : Int) : P10_num (-p) q = P10_num p q := by
  unfold P10_num
  exact zexpr_eq [p, q]
    (56 * ((-zv0) * (-zv0) * (-zv0) * (-zv0)) - 24 * ((-zv0) * (-zv0)) * (zv1 * zv1) + zv1 * zv1 * zv1 * zv1)
    (56 * (zv0 * zv0 * zv0 * zv0) - 24 * (zv0 * zv0) * (zv1 * zv1) + zv1 * zv1 * zv1 * zv1) rfl

/-- Normalization $P(1) = 1$, i.e. $P_{10,\mathrm{num}}(q, q) = 33 q^4$. -/
theorem P10_normalization (q : Int) : P10_num q q = P10_den * (q * q * q * q) := by
  unfold P10_num P10_den
  exact zexpr_eq [q]
    (56 * (zv0 * zv0 * zv0 * zv0) - 24 * (zv0 * zv0) * (zv0 * zv0) + zv0 * zv0 * zv0 * zv0)
    (33 * (zv0 * zv0 * zv0 * zv0)) rfl

/-- Exact rational evaluations: $P(0) = 1/33$, $P(1/4) = -3/352$, $P(1/2) = -1/22$, $P(1) = 1$. -/
theorem P10_key_values :
    P10_num 0 1 = 1 ∧
    352 * P10_num 1 4 = -3 * (P10_den * (4 * 4 * 4 * 4)) ∧
    22 * P10_num 1 2 = -(P10_den * (2 * 2 * 2 * 2)) ∧
    P10_num 1 1 = P10_den := by
  decide

/-- Exact completed-square identity for $P(t)$ in $d = 10$:
    $7 P_{10,\mathrm{num}}(p, q) + 11 q^4 = 2 (14 p^2 - 3 q^2)^2$. -/
theorem P10_global_min_identity (p q : Int) :
    7 * P10_num p q + 11 * (q * q * q * q) =
    2 * ((14 * (p * p) - 3 * (q * q)) * (14 * (p * p) - 3 * (q * q))) := by
  unfold P10_num
  exact zexpr_eq [p, q]
    (7 * (56 * (zv0 * zv0 * zv0 * zv0) - 24 * (zv0 * zv0) * (zv1 * zv1) + zv1 * zv1 * zv1 * zv1) + 11 * (zv1 * zv1 * zv1 * zv1))
    (2 * ((14 * (zv0 * zv0) - 3 * (zv1 * zv1)) * (14 * (zv0 * zv0) - 3 * (zv1 * zv1)))) rfl

/-- Universal global lower bound $P(p/q) \ge -1/21$ for all $p, q \in \mathbb{Z}$. -/
theorem P10_global_min_bound (p q : Int) :
    21 * P10_num p q ≥ -(P10_den * (q * q * q * q)) := by
  have hid := P10_global_min_identity p q
  have hsq : 0 ≤ (14 * (p * p) - 3 * (q * q)) * (14 * (p * p) - 3 * (q * q)) := sq_nonneg _
  unfold P10_den
  omega

/-- Universal completed-square identity for $P_4^{(d)}(p/q)$ in arbitrary dimension $d$:
    $(d + 4) P_{4,\mathrm{num}}^{(d)}(p, q) + 6(d + 1) q^4 = (d + 2)((d + 4) p^2 - 3 q^2)^2$. -/
theorem P4_global_min_identity (d p q : Int) :
    (d + 4) * P4_num d p q + 6 * (d + 1) * (q * q * q * q) =
    (d + 2) * (((d + 4) * (p * p) - 3 * (q * q)) * ((d + 4) * (p * p) - 3 * (q * q))) := by
  unfold P4_num
  exact zexpr_eq [d, p, q]
    ((zv0 + 4) * ((zv0 + 2) * (zv0 + 4) * (zv1 * zv1 * zv1 * zv1) - 6 * (zv0 + 2) * (zv1 * zv1) * (zv2 * zv2) + 3 * (zv2 * zv2 * zv2 * zv2)) + 6 * (zv0 + 1) * (zv2 * zv2 * zv2 * zv2))
    ((zv0 + 2) * (((zv0 + 4) * (zv1 * zv1) - 3 * (zv2 * zv2)) * ((zv0 + 4) * (zv1 * zv1) - 3 * (zv2 * zv2)))) rfl

/-- Universal global minimum bound $P_4^{(d)}(t) \ge -6/((d - 1)(d + 4))$ for all $d \ge 2$. -/
theorem P4_global_min_bound (d p q : Int) (hd : 2 ≤ d) :
    (d + 4) * P4_num d p q ≥ -6 * (d + 1) * (q * q * q * q) := by
  have hid := P4_global_min_identity d p q
  have hsq : 0 ≤ ((d + 4) * (p * p) - 3 * (q * q)) * ((d + 4) * (p * p) - 3 * (q * q)) := sq_nonneg _
  have hdp : 0 ≤ d + 2 := by omega
  have hrhs : 0 ≤ (d + 2) * (((d + 4) * (p * p) - 3 * (q * q)) * ((d + 4) * (p * p) - 3 * (q * q))) :=
    mul_nonneg_of_nonneg hdp hsq
  have hneg : -6 * (d + 1) * (q * q * q * q) = -(6 * (d + 1) * (q * q * q * q)) := by
    rw [Int.neg_mul, Int.neg_mul]
  rw [hneg]
  omega

/-! ## Part 2: Unconditional Traceless Symmetric 4-Tensor & Lemma 6.10 PSD Inequality -/

/-- Exact integer inner product of vectors in $\mathbb{Z}^d$. -/
def dot (d : Nat) (x y : Nat → Int) : Int :=
  sumNat d (fun i => x i * y i)

/-- Exact integer squared Euclidean norm of $x \in \mathbb{Z}^d$. -/
def sqNorm (d : Nat) (x : Nat → Int) : Int :=
  dot d x x

/-- Exact integer traceless symmetric 4-tensor
    $\tilde{T}_{ijkl}^{(d)}(x) = (d+2)(d+4) x_i x_j x_k x_l - (d+2)\|x\|^2 \sum_6 \delta x x + \|x\|^4 \sum_3 \delta\delta$. -/
def T4_entry (d : Nat) (x : Nat → Int) (i j k l : Nat) : Int :=
  let di : Int := d
  let nx : Int := sqNorm d x
  (di + 2) * (di + 4) * (x i * x j * x k * x l)
  - (di + 2) * nx *
      (kdelta i j * (x k * x l) + kdelta i k * (x j * x l) + kdelta i l * (x j * x k)
     + kdelta j k * (x i * x l) + kdelta j l * (x i * x k) + kdelta k l * (x i * x j))
  + nx * nx *
      (kdelta i j * kdelta k l + kdelta i k * kdelta j l + kdelta i l * kdelta j k)

/-- Universal trace-vanishing: $\sum_{i=0}^{d-1} \tilde{T}_{iikl}^{(d)}(x) = 0$ for all $d, x$ and $k, l < d$. -/
theorem T4_trace_zero (d : Nat) (x : Nat → Int) (k l : Nat) (hk : k < d) (hl : l < d) :
    sumNat d (fun i => T4_entry d x i i k l) = 0 := by
  unfold T4_entry
  dsimp only
  rw [sumNat_add, sumNat_sub]
  -- Term 1: (d+2)(d+4) * sum_i (x_i * x_i * x_k * x_l) = (d+2)(d+4) * nx * x_k * x_l
  have h1 : sumNat d (fun i => ((d : Int) + 2) * ((d : Int) + 4) * (x i * x i * x k * x l)) =
      ((d : Int) + 2) * ((d : Int) + 4) * sqNorm d x * (x k * x l) := by
    rw [sumNat_mul_left]
    have hinner : sumNat d (fun i => x i * x i * x k * x l) = sqNorm d x * (x k * x l) := by
      rw [sumNat_congr d _ (fun i => (x i * x i) * (x k * x l)) (fun i _ => by
        rw [Int.mul_assoc, Int.mul_assoc])]
      rw [sumNat_mul_right]; rfl
    rw [hinner, ← Int.mul_assoc]
  -- Term 2: (d+2)*nx * sum_i (1*(x_k x_l) + d_{ik} x_i x_l + d_{il} x_i x_k + d_{ik} x_i x_l + d_{il} x_i x_k + d_{kl} x_i x_i)
  have h2 : sumNat d (fun i => ((d : Int) + 2) * sqNorm d x *
      (kdelta i i * (x k * x l) + kdelta i k * (x i * x l) + kdelta i l * (x i * x k)
     + kdelta i k * (x i * x l) + kdelta i l * (x i * x k) + kdelta k l * (x i * x i))) =
      ((d : Int) + 2) * sqNorm d x * (((d : Int) + 4) * (x k * x l) + kdelta k l * sqNorm d x) := by
    rw [sumNat_mul_left]
    apply congrArg (((d : Int) + 2) * sqNorm d x * ·)
    rw [sumNat_add, sumNat_add, sumNat_add, sumNat_add, sumNat_add]
    have ha : sumNat d (fun i => kdelta i i * (x k * x l)) = (d : Int) * (x k * x l) := by
      rw [sumNat_congr d _ (fun _ => x k * x l) (fun i _ => by simp [kdelta])]
      exact sumNat_const d (x k * x l)
    have hb : sumNat d (fun i => kdelta i k * (x i * x l)) = x k * x l :=
      sumNat_delta_left d k hk (fun i => x i * x l)
    have hc : sumNat d (fun i => kdelta i l * (x i * x k)) = x k * x l := by
      rw [sumNat_delta_left d l hl (fun i => x i * x k), Int.mul_comm]
    have hd : sumNat d (fun i => kdelta k l * (x i * x i)) = kdelta k l * sqNorm d x := by
      rw [sumNat_mul_left]; rfl
    rw [ha, hb, hc, hd]
    exact zexpr_eq [(d : Int), x k * x l, kdelta k l * sqNorm d x]
      (zv0 * zv1 + zv1 + zv1 + zv1 + zv1 + zv2)
      ((zv0 + 4) * zv1 + zv2) rfl
  -- Term 3: nx*nx * sum_i (1*d_{kl} + d_{ik} d_{il} + d_{il} d_{ik}) = nx*nx * (d+2) * d_{kl}
  have h3 : sumNat d (fun i => sqNorm d x * sqNorm d x *
      (kdelta i i * kdelta k l + kdelta i k * kdelta i l + kdelta i l * kdelta i k)) =
      sqNorm d x * sqNorm d x * (((d : Int) + 2) * kdelta k l) := by
    rw [sumNat_mul_left]
    apply congrArg (sqNorm d x * sqNorm d x * ·)
    rw [sumNat_add, sumNat_add]
    have ha : sumNat d (fun i => kdelta i i * kdelta k l) = (d : Int) * kdelta k l := by
      rw [sumNat_congr d _ (fun _ => kdelta k l) (fun i _ => by simp [kdelta])]
      exact sumNat_const d (kdelta k l)
    have hb : sumNat d (fun i => kdelta i k * kdelta i l) = kdelta k l :=
      sumNat_delta_left d k hk (fun i => kdelta i l)
    have hc : sumNat d (fun i => kdelta i l * kdelta i k) = kdelta k l := by
      rw [sumNat_delta_left d l hl (fun i => kdelta i k), kdelta_symm]
    rw [ha, hb, hc]
    exact zexpr_eq [(d : Int), kdelta k l] (zv0 * zv1 + zv1 + zv1) ((zv0 + 2) * zv1) rfl
  rw [h1, h2, h3]
  exact zexpr_eq [(d : Int), sqNorm d x, x k * x l, kdelta k l]
    ((zv0 + 2) * (zv0 + 4) * zv1 * zv2 - (zv0 + 2) * zv1 * ((zv0 + 4) * zv2 + zv3 * zv1) + zv1 * zv1 * ((zv0 + 2) * zv3))
    0 rfl

/-- Symmetry of $\tilde{T}_{ijkl}^{(d)}(x)$ under swapping the first two indices and cyclic shifts
    suffices to contract any pair of indices to zero! Let's prove the 4 elementary contractions
    needed for `T4_gram_identity` directly via `T4_trace_zero` + permutation invariance. -/
private theorem T4_swap_ij (d : Nat) (x : Nat → Int) (i j k l : Nat) :
    T4_entry d x i j k l = T4_entry d x j i k l := by
  unfold T4_entry
  rw [kdelta_symm j i]
  exact zexpr_eq [(d : Int), sqNorm d x, x i, x j, x k, x l,
    kdelta i j, kdelta i k, kdelta i l, kdelta j k, kdelta j l, kdelta k l]
    ((zv0 + 2) * (zv0 + 4) * (zv2 * zv3 * zv4 * zv5)
      - (zv0 + 2) * zv1 * (zv6 * (zv4 * zv5) + zv7 * (zv3 * zv5) + zv8 * (zv3 * zv4) + zv9 * (zv2 * zv5) + zv10 * (zv2 * zv4) + zv11 * (zv2 * zv3))
      + zv1 * zv1 * (zv6 * zv11 + zv7 * zv10 + zv8 * zv9))
    ((zv0 + 2) * (zv0 + 4) * (zv3 * zv2 * zv4 * zv5)
      - (zv0 + 2) * zv1 * (zv6 * (zv4 * zv5) + zv9 * (zv2 * zv5) + zv10 * (zv2 * zv4) + zv7 * (zv3 * zv5) + zv8 * (zv3 * zv4) + zv11 * (zv3 * zv2))
      + zv1 * zv1 * (zv6 * zv11 + zv9 * zv8 + zv10 * zv7)) rfl

private theorem T4_swap_jk (d : Nat) (x : Nat → Int) (i j k l : Nat) :
    T4_entry d x i j k l = T4_entry d x i k j l := by
  unfold T4_entry
  rw [kdelta_symm k j]
  exact zexpr_eq [(d : Int), sqNorm d x, x i, x j, x k, x l,
    kdelta i j, kdelta i k, kdelta i l, kdelta j k, kdelta j l, kdelta k l]
    ((zv0 + 2) * (zv0 + 4) * (zv2 * zv3 * zv4 * zv5)
      - (zv0 + 2) * zv1 * (zv6 * (zv4 * zv5) + zv7 * (zv3 * zv5) + zv8 * (zv3 * zv4) + zv9 * (zv2 * zv5) + zv10 * (zv2 * zv4) + zv11 * (zv2 * zv3))
      + zv1 * zv1 * (zv6 * zv11 + zv7 * zv10 + zv8 * zv9))
    ((zv0 + 2) * (zv0 + 4) * (zv2 * zv4 * zv3 * zv5)
      - (zv0 + 2) * zv1 * (zv7 * (zv3 * zv5) + zv6 * (zv4 * zv5) + zv8 * (zv4 * zv3) + zv9 * (zv2 * zv5) + zv11 * (zv2 * zv3) + zv10 * (zv2 * zv4))
      + zv1 * zv1 * (zv7 * zv10 + zv6 * zv11 + zv8 * zv9)) rfl

private theorem T4_swap_kl (d : Nat) (x : Nat → Int) (i j k l : Nat) :
    T4_entry d x i j k l = T4_entry d x i j l k := by
  unfold T4_entry
  rw [kdelta_symm l k]
  exact zexpr_eq [(d : Int), sqNorm d x, x i, x j, x k, x l,
    kdelta i j, kdelta i k, kdelta i l, kdelta j k, kdelta j l, kdelta k l]
    ((zv0 + 2) * (zv0 + 4) * (zv2 * zv3 * zv4 * zv5)
      - (zv0 + 2) * zv1 * (zv6 * (zv4 * zv5) + zv7 * (zv3 * zv5) + zv8 * (zv3 * zv4) + zv9 * (zv2 * zv5) + zv10 * (zv2 * zv4) + zv11 * (zv2 * zv3))
      + zv1 * zv1 * (zv6 * zv11 + zv7 * zv10 + zv8 * zv9))
    ((zv0 + 2) * (zv0 + 4) * (zv2 * zv3 * zv5 * zv4)
      - (zv0 + 2) * zv1 * (zv6 * (zv5 * zv4) + zv8 * (zv3 * zv4) + zv7 * (zv3 * zv5) + zv10 * (zv2 * zv4) + zv9 * (zv2 * zv5) + zv11 * (zv2 * zv3))
      + zv1 * zv1 * (zv6 * zv11 + zv8 * zv9 + zv7 * zv10)) rfl

/-- Because $\tilde{T}^{(d)}(x)$ is totally symmetric and traceless, its inner product with any
    term containing a Kronecker $\delta_{ab}$ vanishes identically! -/
private theorem sum4_T4_delta_ij (d : Nat) (x : Nat → Int) (g : Nat → Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta i j * g k l))))) = 0 := by
  have hstep : ∀ i, i < d → sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta i j * g k l)))) =
      sumNat d (fun k => sumNat d (fun l => T4_entry d x i i k l * g k l)) := by
    intro i hi
    rw [sumNat_swap d d (fun j k => sumNat d (fun l => T4_entry d x i j k l * (kdelta i j * g k l)))]
    apply sumNat_congr d; intro k _
    rw [sumNat_swap d d (fun j l => T4_entry d x i j k l * (kdelta i j * g k l))]
    apply sumNat_congr d; intro l _
    rw [sumNat_congr d _ (fun j => kdelta i j * (T4_entry d x i j k l * g k l)) (fun j _ => by
      rw [← Int.mul_assoc, Int.mul_comm (T4_entry d x i j k l), Int.mul_assoc])]
    exact sumNat_delta_right d i hi (fun j => T4_entry d x i j k l * g k l)
  rw [sumNat_congr d _ _ hstep]
  rw [sumNat_swap d d (fun i k => sumNat d (fun l => T4_entry d x i i k l * g k l))]
  rw [sumNat_congr d _ (fun _ => 0) (fun k hk => by
    rw [sumNat_swap d d (fun i l => T4_entry d x i i k l * g k l)]
    rw [sumNat_congr d _ (fun _ => 0) (fun l hl => by
      rw [sumNat_mul_right, T4_trace_zero d x k l hk hl, Int.zero_mul])]
    exact sumNat_const d 0 |>.trans (Int.mul_zero _))]
  exact (sumNat_const d 0).trans (Int.mul_zero _)

private theorem sum4_T4_delta_ik (d : Nat) (x : Nat → Int) (g : Nat → Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta i k * g j l))))) = 0 := by
  have h1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta i k * g j l))))) =
      sumNat d (fun i => sumNat d (fun k => sumNat d (fun j => sumNat d (fun l =>
      T4_entry d x i k j l * (kdelta i k * g j l))))) := by
    apply sumNat_congr d; intro i _
    rw [sumNat_swap d d (fun j k => sumNat d (fun l => T4_entry d x i j k l * (kdelta i k * g j l)))]
    apply sumNat_congr d; intro k _
    apply sumNat_congr d; intro j _
    apply sumNat_congr d; intro l _
    rw [T4_swap_jk]
  rw [h1]
  exact sum4_T4_delta_ij d x g

private theorem sum4_T4_delta_il (d : Nat) (x : Nat → Int) (g : Nat → Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta i l * g j k))))) = 0 := by
  have h1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta i l * g j k))))) =
      sumNat d (fun i => sumNat d (fun j => sumNat d (fun l => sumNat d (fun k =>
      T4_entry d x i j l k * (kdelta i l * g j k))))) := by
    apply sumNat_congr d; intro i _
    apply sumNat_congr d; intro j _
    rw [sumNat_swap d d (fun k l => T4_entry d x i j k l * (kdelta i l * g j k))]
    apply sumNat_congr d; intro l _
    apply sumNat_congr d; intro k _
    rw [T4_swap_kl]
  rw [h1]
  exact sum4_T4_delta_ik d x g

private theorem sum4_T4_delta_jk (d : Nat) (x : Nat → Int) (g : Nat → Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta j k * g i l))))) = 0 := by
  have h1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta j k * g i l))))) =
      sumNat d (fun j => sumNat d (fun i => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x j i k l * (kdelta j k * g i l))))) := by
    rw [sumNat_swap d d (fun i j => sumNat d (fun k => sumNat d (fun l => T4_entry d x i j k l * (kdelta j k * g i l))))]
    apply sumNat_congr d; intro j _
    apply sumNat_congr d; intro i _
    apply sumNat_congr d; intro k _
    apply sumNat_congr d; intro l _
    rw [T4_swap_ij]
  rw [h1]
  exact sum4_T4_delta_ik d x g

private theorem sum4_T4_delta_jl (d : Nat) (x : Nat → Int) (g : Nat → Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta j l * g i k))))) = 0 := by
  have h1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta j l * g i k))))) =
      sumNat d (fun j => sumNat d (fun i => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x j i k l * (kdelta j l * g i k))))) := by
    rw [sumNat_swap d d (fun i j => sumNat d (fun k => sumNat d (fun l => T4_entry d x i j k l * (kdelta j l * g i k))))]
    apply sumNat_congr d; intro j _
    apply sumNat_congr d; intro i _
    apply sumNat_congr d; intro k _
    apply sumNat_congr d; intro l _
    rw [T4_swap_ij]
  rw [h1]
  exact sum4_T4_delta_il d x g

private theorem sum4_T4_delta_kl (d : Nat) (x : Nat → Int) (g : Nat → Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta k l * g i j))))) = 0 := by
  have h1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (kdelta k l * g i j))))) =
      sumNat d (fun i => sumNat d (fun k => sumNat d (fun j => sumNat d (fun l =>
      T4_entry d x i k j l * (kdelta k l * g i j))))) := by
    apply sumNat_congr d; intro i _
    rw [sumNat_swap d d (fun j k => sumNat d (fun l => T4_entry d x i j k l * (kdelta k l * g i j)))]
    apply sumNat_congr d; intro k _
    apply sumNat_congr d; intro j _
    apply sumNat_congr d; intro l _
    rw [T4_swap_jk]
  rw [h1]
  exact sum4_T4_delta_jl d x (fun i j => g i j)

/-- Contraction of $\tilde{T}^{(d)}(x)$ against the rank-1 tensor $y_i y_j y_k y_l$ equals
    $(d+2)(d+4)\langle x,y\rangle^4 - 6(d+2)\|x\|^2\|y\|^2\langle x,y\rangle^2 + 3\|x\|^4\|y\|^4$. -/
private theorem sum4_T4_rank1 (d : Nat) (x y : Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * (y i * y j * y k * y l))))) =
    ((d : Int) + 2) * ((d : Int) + 4) * (dot d x y * dot d x y * dot d x y * dot d x y)
    - 6 * ((d : Int) + 2) * sqNorm d x * sqNorm d y * (dot d x y * dot d x y)
    + 3 * (sqNorm d x * sqNorm d x) * (sqNorm d y * sqNorm d y) := by
  -- Helper: sum_{i,j,k,l} (a_i b_j c_k e_l) = (sum a)(sum b)(sum c)(sum e)
  have hprod4 : ∀ (a b c e : Nat → Int),
      sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        a i * b j * c k * e l)))) =
      sumNat d a * sumNat d b * sumNat d c * sumNat d e := by
    intro a b c e
    have h1 : ∀ i j k, sumNat d (fun l => a i * b j * c k * e l) = (a i * b j * c k) * sumNat d e :=
      fun i j k => sumNat_mul_left d (a i * b j * c k) e
    have h2 : ∀ i j, sumNat d (fun k => (a i * b j * c k) * sumNat d e) =
        (a i * b j) * sumNat d c * sumNat d e := fun i j => by
      rw [sumNat_mul_right, sumNat_mul_left]
    have h3 : ∀ i, sumNat d (fun j => (a i * b j) * sumNat d c * sumNat d e) =
        a i * sumNat d b * sumNat d c * sumNat d e := fun i => by
      rw [sumNat_mul_right, sumNat_mul_right, sumNat_mul_left]
    simp only [h1, h2, h3]
    rw [sumNat_mul_right, sumNat_mul_right, sumNat_mul_right]
  -- Helper: sum_{i,j} kdelta i j * (a i * b j) = sum_i (a i * b i)
  have hdel2 : ∀ (a b : Nat → Int),
      sumNat d (fun i => sumNat d (fun j => kdelta i j * (a i * b j))) =
      sumNat d (fun i => a i * b i) := by
    intro a b
    apply sumNat_congr d; intro i hi
    exact sumNat_delta_right d i hi (fun j => a i * b j)
  -- Helper: sum_{i,j,k,l} kdelta i j * (p_k q_l) * (y_i y_j y_k y_l) = ny * (sum p*y) * (sum q*y)
  have hmix : ∀ (p q : Nat → Int),
      sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta i j * (p k * q l) * (y i * y j * y k * y l))))) =
      sqNorm d y * dot d p y * dot d q y := by
    intro p q
    have step1 : ∀ i j, sumNat d (fun k => sumNat d (fun l =>
        kdelta i j * (p k * q l) * (y i * y j * y k * y l))) =
        (kdelta i j * (y i * y j)) * (dot d p y * dot d q y) := by
      intro i j
      have hre : ∀ k l, kdelta i j * (p k * q l) * (y i * y j * y k * y l) =
          (kdelta i j * (y i * y j)) * ((p k * y k) * (q l * y l)) := fun k l => by
        exact zexpr_eq [kdelta i j, p k, q l, y i, y j, y k, y l]
          (zv0 * (zv1 * zv2) * (zv3 * zv4 * zv5 * zv6)) ((zv0 * (zv3 * zv4)) * ((zv1 * zv5) * (zv2 * zv6))) rfl
      simp only [hre, sumNat_mul_left]
      apply congrArg ((kdelta i j * (y i * y j)) * ·)
      rw [sumNat_mul_right]; rfl
    simp only [step1, sumNat_mul_right, hdel2 y y]
    rw [Int.mul_assoc]; rfl
  -- Helper: sum_{i,j,k,l} kdelta i j * kdelta k l * (y_i y_j y_k y_l) = ny * ny
  have hdd :
      sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta i j * kdelta k l * (y i * y j * y k * y l))))) =
      sqNorm d y * sqNorm d y := by
    have step1 : ∀ i j, sumNat d (fun k => sumNat d (fun l =>
        kdelta i j * kdelta k l * (y i * y j * y k * y l))) =
        (kdelta i j * (y i * y j)) * sqNorm d y := by
      intro i j
      have hre : ∀ k l, kdelta i j * kdelta k l * (y i * y j * y k * y l) =
          (kdelta i j * (y i * y j)) * (kdelta k l * (y k * y l)) := fun k l => by
        exact zexpr_eq [kdelta i j, kdelta k l, y i, y j, y k, y l]
          (zv0 * zv1 * (zv2 * zv3 * zv4 * zv5)) ((zv0 * (zv2 * zv3)) * (zv1 * (zv4 * zv5))) rfl
      simp only [hre, sumNat_mul_left, hdel2 y y]; rfl
    simp only [step1, sumNat_mul_right, hdel2 y y]; rfl
  -- Now expand T4_entry * (y_i y_j y_k y_l) into 3 parts and evaluate each via symmetry
  unfold T4_entry
  dsimp only
  have hsplit : ∀ i j k l,
      (((d : Int) + 2) * ((d : Int) + 4) * (x i * x j * x k * x l)
        - ((d : Int) + 2) * sqNorm d x *
            (kdelta i j * (x k * x l) + kdelta i k * (x j * x l) + kdelta i l * (x j * x k)
           + kdelta j k * (x i * x l) + kdelta j l * (x i * x k) + kdelta k l * (x i * x j))
        + sqNorm d x * sqNorm d x *
            (kdelta i j * kdelta k l + kdelta i k * kdelta j l + kdelta i l * kdelta j k))
      * (y i * y j * y k * y l) =
      ((d : Int) + 2) * ((d : Int) + 4) * ((x i * y i) * (x j * y j) * (x k * y k) * (x l * y l))
      - ((d : Int) + 2) * sqNorm d x *
          (kdelta i j * (x k * x l) * (y i * y j * y k * y l)
         + kdelta i k * (x j * x l) * (y i * y j * y k * y l)
         + kdelta i l * (x j * x k) * (y i * y j * y k * y l)
         + kdelta j k * (x i * x l) * (y i * y j * y k * y l)
         + kdelta j l * (x i * x k) * (y i * y j * y k * y l)
         + kdelta k l * (x i * x j) * (y i * y j * y k * y l))
      + sqNorm d x * sqNorm d x *
          (kdelta i j * kdelta k l * (y i * y j * y k * y l)
         + kdelta i k * kdelta j l * (y i * y j * y k * y l)
         + kdelta i l * kdelta j k * (y i * y j * y k * y l)) := by
    intro i j k l
    exact zexpr_eq [((d : Int) + 2) * ((d : Int) + 4), ((d : Int) + 2) * sqNorm d x, sqNorm d x * sqNorm d x,
      x i, x j, x k, x l, y i, y j, y k, y l,
      kdelta i j * (x k * x l), kdelta i k * (x j * x l), kdelta i l * (x j * x k),
      kdelta j k * (x i * x l), kdelta j l * (x i * x k), kdelta k l * (x i * x j),
      kdelta i j * kdelta k l, kdelta i k * kdelta j l, kdelta i l * kdelta j k]
      ((zv0 * (zv3 * zv4 * zv5 * zv6) - zv1 * (zv11 + zv12 + zv13 + zv14 + zv15 + zv16) + zv2 * (zv17 + zv18 + zv19)) * (zv7 * zv8 * zv9 * zv10))
      (zv0 * ((zv3 * zv7) * (zv4 * zv8) * (zv5 * zv9) * (zv6 * zv10))
        - zv1 * (zv11 * (zv7 * zv8 * zv9 * zv10) + zv12 * (zv7 * zv8 * zv9 * zv10) + zv13 * (zv7 * zv8 * zv9 * zv10) + zv14 * (zv7 * zv8 * zv9 * zv10) + zv15 * (zv7 * zv8 * zv9 * zv10) + zv16 * (zv7 * zv8 * zv9 * zv10))
        + zv2 * (zv17 * (zv7 * zv8 * zv9 * zv10) + zv18 * (zv7 * zv8 * zv9 * zv10) + zv19 * (zv7 * zv8 * zv9 * zv10))) rfl
  simp only [hsplit, sumNat_add, sumNat_sub, sumNat_mul_left]
  -- Evaluate Term 1
  have ht1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k =>
      x i * y i * (x j * y j) * (x k * y k) * sumNat d (fun l => x l * y l)))) =
      dot d x y * dot d x y * dot d x y * dot d x y := by
    have h4 := hprod4 (fun i => x i * y i) (fun j => x j * y j) (fun k => x k * y k) (fun l => x l * y l)
    simp only [sumNat_mul_left] at h4
    exact h4
  -- Helper: permute indices in y_i y_j y_k y_l
  have hy_jk : ∀ i j k l, y i * y j * y k * y l = y i * y k * y j * y l := fun i j k l => by
    exact zexpr_eq [y i, y j, y k, y l] (zv0 * zv1 * zv2 * zv3) (zv0 * zv2 * zv1 * zv3) rfl
  have hy_jl : ∀ i j k l, y i * y j * y k * y l = y i * y l * y k * y j := fun i j k l => by
    exact zexpr_eq [y i, y j, y k, y l] (zv0 * zv1 * zv2 * zv3) (zv0 * zv3 * zv2 * zv1) rfl
  have hy_ij : ∀ i j k l, y i * y j * y k * y l = y j * y i * y k * y l := fun i j k l => by
    exact zexpr_eq [y i, y j, y k, y l] (zv0 * zv1 * zv2 * zv3) (zv1 * zv0 * zv2 * zv3) rfl
  have hy_kl : ∀ i j k l, y i * y j * y k * y l = y k * y l * y i * y j := fun i j k l => by
    exact zexpr_eq [y i, y j, y k, y l] (zv0 * zv1 * zv2 * zv3) (zv2 * zv3 * zv0 * zv1) rfl
  -- Evaluate the 6 middle terms, each = sqNorm d y * dot d x y * dot d x y
  have hm1 := hmix x x
  have hm2 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta i k * (x j * x l) * (y i * y j * y k * y l))))) =
      sqNorm d y * dot d x y * dot d x y := by
    have hsw : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta i k * (x j * x l) * (y i * y j * y k * y l))))) =
        sumNat d (fun i => sumNat d (fun k => sumNat d (fun j => sumNat d (fun l =>
        kdelta i k * (x j * x l) * (y i * y k * y j * y l))))) := by
      apply sumNat_congr d; intro i _
      rw [sumNat_swap d d (fun j k => sumNat d (fun l => kdelta i k * (x j * x l) * (y i * y j * y k * y l)))]
      apply sumNat_congr d; intro k _; apply sumNat_congr d; intro j _; apply sumNat_congr d; intro l _
      rw [hy_jk]
    rw [hsw]; exact hm1
  have hm3 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta i l * (x j * x k) * (y i * y j * y k * y l))))) =
      sqNorm d y * dot d x y * dot d x y := by
    have hsw : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta i l * (x j * x k) * (y i * y j * y k * y l))))) =
        sumNat d (fun i => sumNat d (fun l => sumNat d (fun k => sumNat d (fun j =>
        kdelta i l * (x k * x j) * (y i * y l * y k * y j))))) := by
      apply sumNat_congr d; intro i _
      have h1 : sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
          kdelta i l * (x j * x k) * (y i * y j * y k * y l)))) =
          sumNat d (fun j => sumNat d (fun l => sumNat d (fun k =>
          kdelta i l * (x j * x k) * (y i * y j * y k * y l)))) := by
        apply sumNat_congr d; intro j _
        exact sumNat_swap d d _
      rw [h1, sumNat_swap d d (fun j l => sumNat d (fun k => kdelta i l * (x j * x k) * (y i * y j * y k * y l)))]
      apply sumNat_congr d; intro l _
      rw [sumNat_swap d d (fun j k => kdelta i l * (x j * x k) * (y i * y j * y k * y l))]
      apply sumNat_congr d; intro k _; apply sumNat_congr d; intro j _
      rw [Int.mul_comm (x j) (x k), hy_jl]
    rw [hsw]; exact hm1
  have hm4 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta j k * (x i * x l) * (y i * y j * y k * y l))))) =
      sqNorm d y * dot d x y * dot d x y := by
    rw [sumNat_swap d d (fun i j => sumNat d (fun k => sumNat d (fun l => kdelta j k * (x i * x l) * (y i * y j * y k * y l))))]
    have hre : sumNat d (fun j => sumNat d (fun i => sumNat d (fun k => sumNat d (fun l =>
        kdelta j k * (x i * x l) * (y i * y j * y k * y l))))) =
        sumNat d (fun j => sumNat d (fun i => sumNat d (fun k => sumNat d (fun l =>
        kdelta j k * (x i * x l) * (y j * y i * y k * y l))))) := by
      apply sumNat_congr d; intro j _; apply sumNat_congr d; intro i _
      apply sumNat_congr d; intro k _; apply sumNat_congr d; intro l _
      rw [hy_ij]
    rw [hre]; exact hm2
  have hm5 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta j l * (x i * x k) * (y i * y j * y k * y l))))) =
      sqNorm d y * dot d x y * dot d x y := by
    rw [sumNat_swap d d (fun i j => sumNat d (fun k => sumNat d (fun l => kdelta j l * (x i * x k) * (y i * y j * y k * y l))))]
    have hre : sumNat d (fun j => sumNat d (fun i => sumNat d (fun k => sumNat d (fun l =>
        kdelta j l * (x i * x k) * (y i * y j * y k * y l))))) =
        sumNat d (fun j => sumNat d (fun i => sumNat d (fun k => sumNat d (fun l =>
        kdelta j l * (x i * x k) * (y j * y i * y k * y l))))) := by
      apply sumNat_congr d; intro j _; apply sumNat_congr d; intro i _
      apply sumNat_congr d; intro k _; apply sumNat_congr d; intro l _
      rw [hy_ij]
    rw [hre]; exact hm3
  have hm6 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta k l * (x i * x j) * (y i * y j * y k * y l))))) =
      sqNorm d y * dot d x y * dot d x y := by
    have hsw : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta k l * (x i * x j) * (y i * y j * y k * y l))))) =
        sumNat d (fun k => sumNat d (fun l => sumNat d (fun i => sumNat d (fun j =>
        kdelta k l * (x i * x j) * (y k * y l * y i * y j))))) := by
      have s1 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
          kdelta k l * (x i * x j) * (y i * y j * y k * y l))))) =
          sumNat d (fun k => sumNat d (fun i => sumNat d (fun j => sumNat d (fun l =>
          kdelta k l * (x i * x j) * (y i * y j * y k * y l))))) := by
        rw [sumNat_congr d _ (fun i => sumNat d (fun k => sumNat d (fun j => sumNat d (fun l =>
            kdelta k l * (x i * x j) * (y i * y j * y k * y l))))) (fun i _ => sumNat_swap d d _)]
        exact sumNat_swap d d _
      rw [s1]
      apply sumNat_congr d; intro k _
      have s2 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun l =>
          kdelta k l * (x i * x j) * (y i * y j * y k * y l)))) =
          sumNat d (fun l => sumNat d (fun i => sumNat d (fun j =>
          kdelta k l * (x i * x j) * (y i * y j * y k * y l)))) := by
        rw [sumNat_congr d _ (fun i => sumNat d (fun l => sumNat d (fun j =>
            kdelta k l * (x i * x j) * (y i * y j * y k * y l)))) (fun i _ => sumNat_swap d d _)]
        exact sumNat_swap d d _
      rw [s2]
      apply sumNat_congr d; intro l _; apply sumNat_congr d; intro i _; apply sumNat_congr d; intro j _
      rw [hy_kl]
    rw [hsw]; exact hm1
  -- Evaluate the 3 last terms, each = sqNorm d y * sqNorm d y
  have hd2 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta i k * kdelta j l * (y i * y j * y k * y l))))) = sqNorm d y * sqNorm d y := by
    have hsw : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta i k * kdelta j l * (y i * y j * y k * y l))))) =
        sumNat d (fun i => sumNat d (fun k => sumNat d (fun j => sumNat d (fun l =>
        kdelta i k * kdelta j l * (y i * y k * y j * y l))))) := by
      apply sumNat_congr d; intro i _
      rw [sumNat_swap d d (fun j k => sumNat d (fun l => kdelta i k * kdelta j l * (y i * y j * y k * y l)))]
      apply sumNat_congr d; intro k _; apply sumNat_congr d; intro j _; apply sumNat_congr d; intro l _
      rw [hy_jk]
    rw [hsw]; exact hdd
  have hd3 : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      kdelta i l * kdelta j k * (y i * y j * y k * y l))))) = sqNorm d y * sqNorm d y := by
    have hsw : sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        kdelta i l * kdelta j k * (y i * y j * y k * y l))))) =
        sumNat d (fun i => sumNat d (fun l => sumNat d (fun k => sumNat d (fun j =>
        kdelta i l * kdelta k j * (y i * y l * y k * y j))))) := by
      apply sumNat_congr d; intro i _
      rw [sumNat_congr d _ (fun j => sumNat d (fun l => sumNat d (fun k =>
          kdelta i l * kdelta j k * (y i * y j * y k * y l)))) (fun j _ => sumNat_swap d d _)]
      rw [sumNat_swap d d (fun j l => sumNat d (fun k => kdelta i l * kdelta j k * (y i * y j * y k * y l)))]
      apply sumNat_congr d; intro l _
      rw [sumNat_swap d d (fun j k => kdelta i l * kdelta j k * (y i * y j * y k * y l))]
      apply sumNat_congr d; intro k _; apply sumNat_congr d; intro j _
      rw [kdelta_symm j k, hy_jl]
    rw [hsw]; exact hdd
  rw [ht1, hm1, hm2, hm3, hm4, hm5, hm6, hdd, hd2, hd3]
  exact zexpr_eq [(d : Int), sqNorm d x, sqNorm d y, dot d x y]
    ((zv0 + 2) * (zv0 + 4) * (zv3 * zv3 * zv3 * zv3)
      - (zv0 + 2) * zv1 * (zv2 * zv3 * zv3 + zv2 * zv3 * zv3 + zv2 * zv3 * zv3 + zv2 * zv3 * zv3 + zv2 * zv3 * zv3 + zv2 * zv3 * zv3)
      + zv1 * zv1 * (zv2 * zv2 + zv2 * zv2 + zv2 * zv2))
    ((zv0 + 2) * (zv0 + 4) * (zv3 * zv3 * zv3 * zv3)
      - 6 * (zv0 + 2) * zv1 * zv2 * (zv3 * zv3)
      + 3 * (zv1 * zv1) * (zv2 * zv2)) rfl

/-- Universal Gram identity for the traceless symmetric 4-tensor in arbitrary dimension $d$:
    $\sum_{i,j,k,l} \tilde{T}_{ijkl}^{(d)}(x) \tilde{T}_{ijkl}^{(d)}(y) = (d+2)(d+4)\,P_{4,\mathrm{num}}^{(d)}(\langle x, y \rangle, N)$
    when $\|x\|^2 = \|y\|^2 = N$. -/
theorem T4_gram_identity (d : Nat) (x y : Nat → Int) :
    sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      T4_entry d x i j k l * T4_entry d y i j k l)))) =
    ((d : Int) + 2) * ((d : Int) + 4) *
      (((d : Int) + 2) * ((d : Int) + 4) * (dot d x y * dot d x y * dot d x y * dot d x y)
       - 6 * ((d : Int) + 2) * sqNorm d x * sqNorm d y * (dot d x y * dot d x y)
       + 3 * (sqNorm d x * sqNorm d x) * (sqNorm d y * sqNorm d y)) := by
  have hexp : ∀ i j k l, T4_entry d x i j k l * T4_entry d y i j k l =
      ((d : Int) + 2) * ((d : Int) + 4) * (T4_entry d x i j k l * (y i * y j * y k * y l))
      - ((d : Int) + 2) * sqNorm d y *
          (T4_entry d x i j k l * (kdelta i j * (y k * y l))
         + T4_entry d x i j k l * (kdelta i k * (y j * y l))
         + T4_entry d x i j k l * (kdelta i l * (y j * y k))
         + T4_entry d x i j k l * (kdelta j k * (y i * y l))
         + T4_entry d x i j k l * (kdelta j l * (y i * y k))
         + T4_entry d x i j k l * (kdelta k l * (y i * y j)))
      + sqNorm d y * sqNorm d y *
          (T4_entry d x i j k l * (kdelta i j * kdelta k l)
         + T4_entry d x i j k l * (kdelta i k * kdelta j l)
         + T4_entry d x i j k l * (kdelta i l * kdelta j k)) := by
    intro i j k l
    unfold T4_entry
    dsimp only
    exact zexpr_eq [T4_entry d x i j k l, ((d : Int) + 2) * ((d : Int) + 4),
      ((d : Int) + 2) * sqNorm d y, sqNorm d y * sqNorm d y, y i * y j * y k * y l,
      kdelta i j * (y k * y l), kdelta i k * (y j * y l), kdelta i l * (y j * y k),
      kdelta j k * (y i * y l), kdelta j l * (y i * y k), kdelta k l * (y i * y j),
      kdelta i j * kdelta k l, kdelta i k * kdelta j l, kdelta i l * kdelta j k]
      (zv0 * (zv1 * zv4 - zv2 * (zv5 + zv6 + zv7 + zv8 + zv9 + zv10) + zv3 * (zv11 + zv12 + zv13)))
      (zv1 * (zv0 * zv4) - zv2 * (zv0 * zv5 + zv0 * zv6 + zv0 * zv7 + zv0 * zv8 + zv0 * zv9 + zv0 * zv10)
        + zv3 * (zv0 * zv11 + zv0 * zv12 + zv0 * zv13)) rfl
  simp only [hexp, sumNat_add, sumNat_sub, sumNat_mul_left]
  rw [sum4_T4_rank1 d x y,
      sum4_T4_delta_ij d x (fun k l => y k * y l),
      sum4_T4_delta_ik d x (fun j l => y j * y l),
      sum4_T4_delta_il d x (fun j k => y j * y k),
      sum4_T4_delta_jk d x (fun i l => y i * y l),
      sum4_T4_delta_jl d x (fun i k => y i * y k),
      sum4_T4_delta_kl d x (fun i j => y i * y j),
      sum4_T4_delta_ij d x (fun k l => kdelta k l),
      sum4_T4_delta_ik d x (fun j l => kdelta j l),
      sum4_T4_delta_il d x (fun j k => kdelta j k)]
  simp only [Int.add_zero, Int.mul_zero, Int.sub_zero]

/-- Double sum of $P_{4,\mathrm{num}}^{(d)}(\langle x_a, x_b \rangle, N)$ over any finite weighted
    configuration of vectors on the sphere $\|x_a\|^2 = N$ is unconditionally $\ge 0$. -/
theorem P4_gram_sum_nonneg (d m : Nat) (N : Int) (xs : Nat → Nat → Int) (ws : Nat → Int)
    (hnorm : ∀ a, a < m → sqNorm d (xs a) = N) :
    0 ≤ sumNat m (fun a => sumNat m (fun b =>
      ws a * ws b * P4_num d (dot d (xs a) (xs b)) N)) := by
  let c : Int := ((d : Int) + 2) * ((d : Int) + 4)
  have hcpos : 0 < c := by
    have h1 : (0 : Int) < (d : Int) + 2 := by omega
    have h2 : (0 : Int) < (d : Int) + 4 := by omega
    exact mul_pos_of_pos h1 h2
  -- Multiply by c > 0 and rewrite as sum_{i,j,k,l} (sum_a ws a * T4_entry d (xs a) i j k l)^2 >= 0!
  have hid : c * sumNat m (fun a => sumNat m (fun b =>
      ws a * ws b * P4_num d (dot d (xs a) (xs b)) N)) =
      sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
        let S := sumNat m (fun a => ws a * T4_entry d (xs a) i j k l)
        S * S)))) := by
    rw [← sumNat_mul_left]
    have hstep1 : sumNat m (fun a => c * sumNat m (fun b =>
        ws a * ws b * P4_num d (dot d (xs a) (xs b)) N)) =
        sumNat m (fun a => sumNat m (fun b =>
          sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
            (ws a * T4_entry d (xs a) i j k l) * (ws b * T4_entry d (xs b) i j k l))))))) := by
      apply sumNat_congr m; intro a ha
      rw [← sumNat_mul_left]
      apply sumNat_congr m; intro b hb
      have hna := hnorm a ha
      have hnb := hnorm b hb
      have hre : ∀ i j k l, (ws a * T4_entry d (xs a) i j k l) * (ws b * T4_entry d (xs b) i j k l) =
          (ws a * ws b) * (T4_entry d (xs a) i j k l * T4_entry d (xs b) i j k l) := fun i j k l => by
        exact zexpr_eq [ws a, T4_entry d (xs a) i j k l, ws b, T4_entry d (xs b) i j k l]
          ((zv0 * zv1) * (zv2 * zv3)) ((zv0 * zv2) * (zv1 * zv3)) rfl
      simp only [hre, sumNat_mul_left, T4_gram_identity, hna, hnb]
      unfold P4_num; dsimp only [c]
      exact zexpr_eq [(d : Int), ws a * ws b, dot d (xs a) (xs b), N]
        ((zv0 + 2) * (zv0 + 4) * (zv1 * ((zv0 + 2) * (zv0 + 4) * (zv2 * zv2 * zv2 * zv2) - 6 * (zv0 + 2) * (zv2 * zv2) * (zv3 * zv3) + 3 * (zv3 * zv3 * zv3 * zv3))))
        (zv1 * ((zv0 + 2) * (zv0 + 4) * ((zv0 + 2) * (zv0 + 4) * (zv2 * zv2 * zv2 * zv2) - 6 * (zv0 + 2) * zv3 * zv3 * (zv2 * zv2) + 3 * (zv3 * zv3) * (zv3 * zv3)))) rfl
    rw [hstep1]
    -- Swap sums m, m inside d, d, d, d
    have hswap_all : ∀ (F : Nat → Nat → Nat → Nat → Nat → Nat → Int),
        sumNat m (fun a => sumNat m (fun b =>
          sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l => F a b i j k l)))))) =
        sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
          sumNat m (fun a => sumNat m (fun b => F a b i j k l)))))) := by
      intro F
      -- Move `b` inside i,j,k,l then `a` inside i,j,k,l
      have move1 : ∀ (G : Nat → Nat → Nat → Nat → Nat → Int),
          sumNat m (fun b => sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l => G b i j k l))))) =
          sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l => sumNat m (fun b => G b i j k l))))) := by
        intro G
        rw [sumNat_swap m d]
        apply sumNat_congr d; intro i _
        rw [sumNat_swap m d]
        apply sumNat_congr d; intro j _
        rw [sumNat_swap m d]
        apply sumNat_congr d; intro k _
        exact sumNat_swap m d _
      rw [sumNat_congr m _ (fun a => sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
          sumNat m (fun b => F a b i j k l)))))) (fun a _ => move1 (F a))]
      exact move1 (fun a i j k l => sumNat m (fun b => F a b i j k l))
    rw [hswap_all]
    apply sumNat_congr d; intro i _; apply sumNat_congr d; intro j _
    apply sumNat_congr d; intro k _; apply sumNat_congr d; intro l _
    -- sum_a sum_b (f a * f b) = (sum_a f a) * (sum_b f b)
    have hfact : ∀ (f : Nat → Int),
        sumNat m (fun a => sumNat m (fun b => f a * f b)) = sumNat m f * sumNat m f := by
      intro f
      simp only [sumNat_mul_left, sumNat_mul_right]
    exact hfact (fun a => ws a * T4_entry d (xs a) i j k l)
  have hsqsum : 0 ≤ sumNat d (fun i => sumNat d (fun j => sumNat d (fun k => sumNat d (fun l =>
      let S := sumNat m (fun a => ws a * T4_entry d (xs a) i j k l)
      S * S)))) := by
    apply sumNat_nonneg; intro i _
    apply sumNat_nonneg; intro j _
    apply sumNat_nonneg; intro k _
    apply sumNat_nonneg; intro l _
    exact sq_nonneg _
  rw [← hid] at hsqsum
  by_cases hneg : 0 ≤ sumNat m (fun a => sumNat m (fun b => ws a * ws b * P4_num d (dot d (xs a) (xs b)) N))
  · exact hneg
  · have hlt : 0 < -(sumNat m (fun a => sumNat m (fun b => ws a * ws b * P4_num d (dot d (xs a) (xs b)) N))) := by omega
    have hmp := mul_pos_of_pos hcpos hlt
    rw [Int.mul_neg] at hmp
    omega

/-- **Unconditional Lemma 6.10 (`arXiv:2612.18655`) in $d = 10$**:
    For ANY finite spherical configuration $x_0, \dots, x_{s-1} \in \mathbb{Z}^{10}$ with common
    squared norm $N$, $\sum_{a, b = 0}^{s-1} P_{10,\mathrm{num}}(\langle x_a, x_b \rangle, N) \ge 0$,
    with ZERO external positive-semidefiniteness assumption. -/
theorem lemma610_unconditional_psd (s : Nat) (N : Int) (xs : Nat → Nat → Int)
    (hnorm : ∀ a, a < s → sqNorm 10 (xs a) = N) :
    0 ≤ sumNat s (fun a => sumNat s (fun b => P10_num (dot 10 (xs a) (xs b)) N)) := by
  have h := P4_gram_sum_nonneg 10 s N xs (fun _ => 1) hnorm
  have heq : sumNat s (fun a => sumNat s (fun b => 1 * 1 * P4_num ((10 : Nat) : Int) (dot 10 (xs a) (xs b)) N)) =
      3 * sumNat s (fun a => sumNat s (fun b => P10_num (dot 10 (xs a) (xs b)) N)) := by
    rw [← sumNat_mul_left]
    apply sumNat_congr s; intro a _
    rw [← sumNat_mul_left]
    apply sumNat_congr s; intro b _
    rw [Int.one_mul, Int.one_mul]
    exact (P4_d10_eq_P10 (dot 10 (xs a) (xs b)) N).1
  rw [heq] at h
  omega

/-! ## Part 3: Exact Universal Certification of `arXiv:2612.18655` Theorem 1.4 (`d = 10`) -/

/-- Denominator-cleared (`× 1320000`) homogeneous degree-4 polynomial $1320000\, q^4 F_h(p/q)$ from
    Li & Zong (`arXiv:2612.18655`, p. 81):
    $F_h(\mu) = \frac{539}{50} - h + \frac{1137}{10000}(\mu - \frac{8}{3})\binom{h}{2} - 23 h P(1 - \mu/4)$. -/
def F_scaled (h : Nat) (p q : Int) : Int :=
  let hi : Int := h
  14229600 * (q * q * q * q)
  - 1320000 * hi * (q * q * q * q)
  + 25014 * hi * (hi - 1) * (3 * p - 8 * q) * (q * q * q)
  - 28750 * hi * (7 * ((4 * q - p) * (4 * q - p) * (4 * q - p) * (4 * q - p))
                - 48 * ((4 * q - p) * (4 * q - p)) * (q * q)
                + 32 * (q * q * q * q))

/-- Scaled $6 \cdot d(h) = \max\{0,\; 6(h - 18),\; h(h - 1) - 510\}$. -/
def d_scaled6 (h : Nat) : Int :=
  let hi : Int := h
  let t1 : Int := 6 * (hi - 18)
  let t2 : Int := hi * (hi - 1) - 510
  let m01 : Int := if 0 ≤ t1 then t1 else 0
  if m01 ≤ t2 then t2 else m01

/-- Scaled $1320000 \cdot G_h(2) = 1320000 \cdot (F_h(2) + 5 + \frac{3}{5} d(h))$. -/
def G_at_2_scaled (h : Nat) : Int :=
  F_scaled h 2 1 + 6600000 + 132000 * d_scaled6 h

/-- Scaled $1320000 \cdot G_6(4) = 1320000 \cdot (F_6(4) - \frac{7137}{2500})$. -/
def G6_at_4_scaled : Int :=
  F_scaled 6 4 1 - 3768336

/-- Exact strict positivity $G_6(4) = 239/13750 > 0$ (`1320000 * 239 / 13750 = 22944`). -/
theorem G6_at_4_scaled_pos : G6_at_4_scaled = 22944 ∧ G6_at_4_scaled > 0 := by
  decide

/-- Exact quadratic closed form for $G_{25 + k}(2)$ when $h = 25 + k \ge 25$. -/
private theorem G_at_2_scaled_tail (k : Nat) :
    G_at_2_scaled (25 + k) =
    81972 * ((k : Int) * (k : Int)) + 4076628 * (k : Int) + 4192800 := by
  have hd : d_scaled6 (25 + k) = ((25 + k : Nat) : Int) * (((25 + k : Nat) : Int) - 1) - 510 := by
    unfold d_scaled6
    have hk : 0 ≤ (k : Int) := Int.natCast_nonneg k
    have hhi : ((25 + k : Nat) : Int) = 25 + (k : Int) := by omega
    rw [hhi]
    have ht1 : 0 ≤ 6 * (25 + (k : Int) - 18) := by omega
    have hdiff : 6 * (25 + (k : Int) - 18) ≤ (25 + (k : Int)) * (25 + (k : Int) - 1) - 510 := by
      have hid : (25 + (k : Int)) * (25 + (k : Int) - 1) - 510 - 6 * (25 + (k : Int) - 18) =
          (k : Int) * (k : Int) + 43 * (k : Int) + 48 := by
        exact zexpr_eq [(k : Int)]
          ((25 + zv0) * (25 + zv0 - 1) - 510 - 6 * (25 + zv0 - 18))
          (zv0 * zv0 + 43 * zv0 + 48) rfl
      have hsq : 0 ≤ (k : Int) * (k : Int) := sq_nonneg _
      omega
    simp only [ht1, hdiff, ↓reduceIte]
  unfold G_at_2_scaled F_scaled
  rw [hd]
  have hhi : ((25 + k : Nat) : Int) = 25 + (k : Int) := by omega
  rw [hhi]
  exact zexpr_eq [(k : Int)]
    (14229600 * (1 * 1 * 1 * 1) - 1320000 * (25 + zv0) * (1 * 1 * 1 * 1)
      + 25014 * (25 + zv0) * ((25 + zv0) - 1) * (3 * 2 - 8 * 1) * (1 * 1 * 1)
      - 28750 * (25 + zv0) * (7 * ((4 * 1 - 2) * (4 * 1 - 2) * (4 * 1 - 2) * (4 * 1 - 2))
                    - 48 * ((4 * 1 - 2) * (4 * 1 - 2)) * (1 * 1) + 32 * (1 * 1 * 1 * 1))
      + 6600000 + 132000 * ((25 + zv0) * ((25 + zv0) - 1) - 510))
    (81972 * (zv0 * zv0) + 4076628 * zv0 + 4192800) rfl

private theorem G_at_2_scaled_le24 : ∀ h : Nat, h ≤ 24 → G_at_2_scaled h > 0 := by
  intro h hh
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => decide
  | n + 25 => omega

/-- **Universal strict positivity $G_h(2) > 0$ for ALL $h \in \mathbb{N}$**
    (minimum over $\mathbb{N}$ is $1032/6875$ at $h = 24$, and strictly increasing quadratic for $h \ge 25$). -/
theorem G_at_2_scaled_pos_all (h : Nat) : G_at_2_scaled h > 0 := by
  by_cases hh : h ≤ 24
  · exact G_at_2_scaled_le24 h hh
  · obtain ⟨k, rfl⟩ : ∃ k, h = 25 + k := ⟨h - 25, by omega⟩
    rw [G_at_2_scaled_tail k]
    have hk : 0 ≤ (k : Int) := Int.natCast_nonneg k
    have hsq : 0 ≤ (k : Int) * (k : Int) := sq_nonneg _
    omega

/-- Exact Bernstein coefficients $B_0, \dots, B_4$ of $L^4 F_{\mathrm{scaled}}(h, p, q)$ on
    $[a/L, b/L]$ with $b - a = 1$, $u = Lp - aq$, $v = bq - Lp$. -/
def bernB0 (h : Nat) (a _b L : Int) : Int :=
  let hi : Int := h
  let A := 4 * L - a
  let C := 3 * a - 8 * L
  let K0 := 14229600 - 2240000 * hi
  let K1 := 25014 * hi * (hi - 1)
  let K2 := -28750 * hi
  K0 * (L * L * L * L) + K1 * (L * L * L) * C + K2 * (7 * (A * A * A * A) - 48 * (L * L) * (A * A))

def bernB1 (h : Nat) (a b L : Int) : Int :=
  let hi : Int := h
  let A := 4 * L - a
  let B := 4 * L - b
  let C := 3 * a - 8 * L
  let D := 3 * b - 8 * L
  let K0 := 14229600 - 2240000 * hi
  let K1 := 25014 * hi * (hi - 1)
  let K2 := -28750 * hi
  K0 * 4 * (L * L * L * L) + K1 * (L * L * L) * (3 * C + D)
  + K2 * (28 * (A * A * A) * B - 96 * (L * L) * (A * A + A * B))

def bernB2 (h : Nat) (a b L : Int) : Int :=
  let hi : Int := h
  let A := 4 * L - a
  let B := 4 * L - b
  let C := 3 * a - 8 * L
  let D := 3 * b - 8 * L
  let K0 := 14229600 - 2240000 * hi
  let K1 := 25014 * hi * (hi - 1)
  let K2 := -28750 * hi
  K0 * 6 * (L * L * L * L) + K1 * (L * L * L) * (3 * C + 3 * D)
  + K2 * (42 * (A * A) * (B * B) - 48 * (L * L) * (A * A + 4 * A * B + B * B))

def bernB3 (h : Nat) (a b L : Int) : Int :=
  let hi : Int := h
  let A := 4 * L - a
  let B := 4 * L - b
  let C := 3 * a - 8 * L
  let D := 3 * b - 8 * L
  let K0 := 14229600 - 2240000 * hi
  let K1 := 25014 * hi * (hi - 1)
  let K2 := -28750 * hi
  K0 * 4 * (L * L * L * L) + K1 * (L * L * L) * (C + 3 * D)
  + K2 * (28 * A * (B * B * B) - 96 * (L * L) * (A * B + B * B))

def bernB4 (h : Nat) (_a b L : Int) : Int :=
  let hi : Int := h
  let B := 4 * L - b
  let D := 3 * b - 8 * L
  let K0 := 14229600 - 2240000 * hi
  let K1 := 25014 * hi * (hi - 1)
  let K2 := -28750 * hi
  K0 * (L * L * L * L) + K1 * (L * L * L) * D + K2 * (7 * (B * B * B * B) - 48 * (L * L) * (B * B))

/-- Homogeneous scaling identity $F_{\mathrm{scaled}}(h, Lp, Lq) = L^4 F_{\mathrm{scaled}}(h, p, q)$. -/
private theorem F_scaled_homog (h : Nat) (L p q : Int) :
    F_scaled h (L * p) (L * q) = (L * L * L * L) * F_scaled h p q := by
  unfold F_scaled
  dsimp only
  have hL4 : ∀ t : Int, (L * t) * (L * t) * (L * t) * (L * t) = (L * L * L * L) * (t * t * t * t) := fun t =>
    zexpr_eq [L, t] ((zv0 * zv1) * (zv0 * zv1) * (zv0 * zv1) * (zv0 * zv1)) ((zv0 * zv0 * zv0 * zv0) * (zv1 * zv1 * zv1 * zv1)) rfl
  have hL22 : ∀ a b : Int, ((L * a) * (L * a)) * ((L * b) * (L * b)) = (L * L * L * L) * ((a * a) * (b * b)) := fun a b =>
    zexpr_eq [L, a, b] (((zv0 * zv1) * (zv0 * zv1)) * ((zv0 * zv2) * (zv0 * zv2))) ((zv0 * zv0 * zv0 * zv0) * ((zv1 * zv1) * (zv2 * zv2))) rfl
  have hL13 : ∀ a b : Int, (L * a) * ((L * b) * (L * b) * (L * b)) = (L * L * L * L) * (a * (b * b * b)) := fun a b =>
    zexpr_eq [L, a, b] ((zv0 * zv1) * ((zv0 * zv2) * (zv0 * zv2) * (zv0 * zv2))) ((zv0 * zv0 * zv0 * zv0) * (zv1 * (zv2 * zv2 * zv2))) rfl
  have hlin1 : 3 * (L * p) - 8 * (L * q) = L * (3 * p - 8 * q) :=
    zexpr_eq [L, p, q] (3 * (zv0 * zv1) - 8 * (zv0 * zv2)) (zv0 * (3 * zv1 - 8 * zv2)) rfl
  have hlin2 : 4 * (L * q) - L * p = L * (4 * q - p) :=
    zexpr_eq [L, p, q] (4 * (zv0 * zv2) - zv0 * zv1) (zv0 * (4 * zv2 - zv1)) rfl
  have hq4 := hL4 q
  have hr4 := hL4 (4 * q - p)
  have hr2q2 := hL22 (4 * q - p) q
  have hlin1q3 : (3 * (L * p) - 8 * (L * q)) * ((L * q) * (L * q) * (L * q)) =
      (L * L * L * L) * ((3 * p - 8 * q) * (q * q * q)) := by
    rw [hlin1]; exact hL13 (3 * p - 8 * q) q
  rw [hlin2, Int.mul_assoc 48, Int.mul_assoc 48, hr4, hr2q2, hq4]
  have hmid : 25014 * (h : Int) * ((h : Int) - 1) * (3 * (L * p) - 8 * (L * q)) * ((L * q) * (L * q) * (L * q)) =
      (L * L * L * L) * (25014 * (h : Int) * ((h : Int) - 1) * (3 * p - 8 * q) * (q * q * q)) := by
    rw [Int.mul_assoc (25014 * (h : Int) * ((h : Int) - 1)), hlin1q3,
        Int.mul_assoc (25014 * (h : Int) * ((h : Int) - 1)), Int.mul_left_comm (25014 * (h : Int) * ((h : Int) - 1))]
  rw [hmid]
  exact zexpr_eq [L * L * L * L, 14229600, 1320000 * (h : Int), q * q * q * q,
    25014 * (h : Int) * ((h : Int) - 1) * (3 * p - 8 * q) * (q * q * q), 28750 * (h : Int),
    (4 * q - p) * (4 * q - p) * (4 * q - p) * (4 * q - p),
    ((4 * q - p) * (4 * q - p)) * (q * q)]
    (zv1 * (zv0 * zv3) - zv2 * (zv0 * zv3) + zv0 * zv4 - zv5 * (7 * (zv0 * zv6) - 48 * (zv0 * zv7) + 32 * (zv0 * zv3)))
    (zv0 * (zv1 * zv3 - zv2 * zv3 + zv4 - zv5 * (7 * zv6 - 48 * zv7 + 32 * zv3))) rfl

/-- Exact homogeneous Bernstein identity:
    $F_{\mathrm{scaled}}(h, a v + b u, L(u + v)) = \sum_{j=0}^4 B_j(h, a, b, L)\, u^j v^{4-j}$. -/
private theorem F_scaled_bernstein_eq (h : Nat) (a b L u v : Int) :
    F_scaled h (a * v + b * u) (L * (u + v)) =
    bernB0 h a b L * (v * v * v * v)
    + bernB1 h a b L * (u * (v * v * v))
    + bernB2 h a b L * ((u * u) * (v * v))
    + bernB3 h a b L * ((u * u * u) * v)
    + bernB4 h a b L * (u * u * u * u) := by
  let A := 4 * L - a
  let B := 4 * L - b
  let C := 3 * a - 8 * L
  let D := 3 * b - 8 * L
  let hi : Int := h
  let K0 := 14229600 - 2240000 * hi
  let K1 := 25014 * hi * (hi - 1)
  let K2 := -28750 * hi
  have h1 : (L * (u + v)) * (L * (u + v)) * (L * (u + v)) * (L * (u + v)) =
      (L * L * L * L) * (v * v * v * v) + 4 * (L * L * L * L) * (u * (v * v * v))
      + 6 * (L * L * L * L) * ((u * u) * (v * v)) + 4 * (L * L * L * L) * ((u * u * u) * v)
      + (L * L * L * L) * (u * u * u * u) := by
    exact zexpr_eq [L, u, v]
      ((zv0 * (zv1 + zv2)) * (zv0 * (zv1 + zv2)) * (zv0 * (zv1 + zv2)) * (zv0 * (zv1 + zv2)))
      ((zv0 * zv0 * zv0 * zv0) * (zv2 * zv2 * zv2 * zv2) + 4 * (zv0 * zv0 * zv0 * zv0) * (zv1 * (zv2 * zv2 * zv2))
       + 6 * (zv0 * zv0 * zv0 * zv0) * ((zv1 * zv1) * (zv2 * zv2)) + 4 * (zv0 * zv0 * zv0 * zv0) * ((zv1 * zv1 * zv1) * zv2)
       + (zv0 * zv0 * zv0 * zv0) * (zv1 * zv1 * zv1 * zv1)) rfl
  have h2 : (3 * (a * v + b * u) - 8 * (L * (u + v))) * ((L * (u + v)) * (L * (u + v)) * (L * (u + v))) =
      (L * L * L) * C * (v * v * v * v) + (L * L * L) * (3 * C + D) * (u * (v * v * v))
      + (L * L * L) * (3 * C + 3 * D) * ((u * u) * (v * v))
      + (L * L * L) * (C + 3 * D) * ((u * u * u) * v) + (L * L * L) * D * (u * u * u * u) := by
    have hlin : 3 * (a * v + b * u) - 8 * (L * (u + v)) = C * v + D * u := by
      exact zexpr_eq [a, b, L, u, v]
        (3 * (zv0 * zv4 + zv1 * zv3) - 8 * (zv2 * (zv3 + zv4)))
        ((3 * zv0 - 8 * zv2) * zv4 + (3 * zv1 - 8 * zv2) * zv3) rfl
    rw [hlin]
    exact zexpr_eq [C, D, L, u, v]
      ((zv0 * zv4 + zv1 * zv3) * ((zv2 * (zv3 + zv4)) * (zv2 * (zv3 + zv4)) * (zv2 * (zv3 + zv4))))
      ((zv2 * zv2 * zv2) * zv0 * (zv4 * zv4 * zv4 * zv4) + (zv2 * zv2 * zv2) * (3 * zv0 + zv1) * (zv3 * (zv4 * zv4 * zv4))
       + (zv2 * zv2 * zv2) * (3 * zv0 + 3 * zv1) * ((zv3 * zv3) * (zv4 * zv4))
       + (zv2 * zv2 * zv2) * (zv0 + 3 * zv1) * ((zv3 * zv3 * zv3) * zv4) + (zv2 * zv2 * zv2) * zv1 * (zv3 * zv3 * zv3 * zv3)) rfl
  have h3 : 7 * ((4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u)) *
                 (4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u)))
      - 48 * ((4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u))) *
             ((L * (u + v)) * (L * (u + v))) =
      (7 * (A * A * A * A) - 48 * (L * L) * (A * A)) * (v * v * v * v)
      + (28 * (A * A * A) * B - 96 * (L * L) * (A * A + A * B)) * (u * (v * v * v))
      + (42 * (A * A) * (B * B) - 48 * (L * L) * (A * A + 4 * A * B + B * B)) * ((u * u) * (v * v))
      + (28 * A * (B * B * B) - 96 * (L * L) * (A * B + B * B)) * ((u * u * u) * v)
      + (7 * (B * B * B * B) - 48 * (L * L) * (B * B)) * (u * u * u * u) := by
    have hlin : 4 * (L * (u + v)) - (a * v + b * u) = A * v + B * u := by
      exact zexpr_eq [a, b, L, u, v]
        (4 * (zv2 * (zv3 + zv4)) - (zv0 * zv4 + zv1 * zv3))
        ((4 * zv2 - zv0) * zv4 + (4 * zv2 - zv1) * zv3) rfl
    rw [hlin]
    exact zexpr_eq [A, B, L, u, v]
      (7 * ((zv0 * zv4 + zv1 * zv3) * (zv0 * zv4 + zv1 * zv3) * (zv0 * zv4 + zv1 * zv3) * (zv0 * zv4 + zv1 * zv3)) - 48 * ((zv0 * zv4 + zv1 * zv3) * (zv0 * zv4 + zv1 * zv3)) * ((zv2 * (zv3 + zv4)) * (zv2 * (zv3 + zv4))))
      ((7 * (zv0 * zv0 * zv0 * zv0) - 48 * (zv2 * zv2) * (zv0 * zv0)) * (zv4 * zv4 * zv4 * zv4)
       + (28 * (zv0 * zv0 * zv0) * zv1 - 96 * (zv2 * zv2) * (zv0 * zv0 + zv0 * zv1)) * (zv3 * (zv4 * zv4 * zv4))
       + (42 * (zv0 * zv0) * (zv1 * zv1) - 48 * (zv2 * zv2) * (zv0 * zv0 + 4 * zv0 * zv1 + zv1 * zv1)) * ((zv3 * zv3) * (zv4 * zv4))
       + (28 * zv0 * (zv1 * zv1 * zv1) - 96 * (zv2 * zv2) * (zv0 * zv1 + zv1 * zv1)) * ((zv3 * zv3 * zv3) * zv4)
       + (7 * (zv1 * zv1 * zv1 * zv1) - 48 * (zv2 * zv2) * (zv1 * zv1)) * (zv3 * zv3 * zv3 * zv3)) rfl
  -- Combine linearly in (K0, K1, K2)
  have hcomb : F_scaled h (a * v + b * u) (L * (u + v)) =
      K0 * ((L * (u + v)) * (L * (u + v)) * (L * (u + v)) * (L * (u + v)))
      + K1 * ((3 * (a * v + b * u) - 8 * (L * (u + v))) * ((L * (u + v)) * (L * (u + v)) * (L * (u + v))))
      + K2 * (7 * ((4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u)) *
                   (4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u)))
            - 48 * ((4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u))) *
                   ((L * (u + v)) * (L * (u + v)))) := by
    unfold F_scaled
    dsimp only [K0, K1, K2, hi]
    rw [Int.mul_assoc (25014 * (h : Int) * ((h : Int) - 1))]
    exact zexpr_eq [(h : Int), (L * (u + v)) * (L * (u + v)) * (L * (u + v)) * (L * (u + v)),
      (3 * (a * v + b * u) - 8 * (L * (u + v))) * ((L * (u + v)) * (L * (u + v)) * (L * (u + v))),
      7 * ((4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u)) *
           (4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u)))
      - 48 * ((4 * (L * (u + v)) - (a * v + b * u)) * (4 * (L * (u + v)) - (a * v + b * u))) *
             ((L * (u + v)) * (L * (u + v)))]
      (14229600 * zv1 - 1320000 * zv0 * zv1 + 25014 * zv0 * (zv0 - 1) * zv2 - 28750 * zv0 * (zv3 + 32 * zv1))
      ((14229600 - 2240000 * zv0) * zv1 + (25014 * zv0 * (zv0 - 1)) * zv2 + ((ZExpr.const (-28750)) * zv0) * zv3) rfl
  rw [hcomb, h1, h2, h3]
  have hk0 : K0 * ((L * L * L * L) * (v * v * v * v) + 4 * (L * L * L * L) * (u * (v * v * v))
      + 6 * (L * L * L * L) * ((u * u) * (v * v)) + 4 * (L * L * L * L) * ((u * u * u) * v)
      + (L * L * L * L) * (u * u * u * u)) =
      (K0 * (L * L * L * L)) * (v * v * v * v) + (K0 * 4 * (L * L * L * L)) * (u * (v * v * v))
      + (K0 * 6 * (L * L * L * L)) * ((u * u) * (v * v)) + (K0 * 4 * (L * L * L * L)) * ((u * u * u) * v)
      + (K0 * (L * L * L * L)) * (u * u * u * u) :=
    zexpr_eq [K0, L * L * L * L, v * v * v * v, u * (v * v * v), (u * u) * (v * v), (u * u * u) * v, u * u * u * u]
      (zv0 * (zv1 * zv2 + 4 * zv1 * zv3 + 6 * zv1 * zv4 + 4 * zv1 * zv5 + zv1 * zv6))
      ((zv0 * zv1) * zv2 + (zv0 * 4 * zv1) * zv3 + (zv0 * 6 * zv1) * zv4 + (zv0 * 4 * zv1) * zv5 + (zv0 * zv1) * zv6) rfl
  have hk1 : K1 * ((L * L * L) * C * (v * v * v * v) + (L * L * L) * (3 * C + D) * (u * (v * v * v))
      + (L * L * L) * (3 * C + 3 * D) * ((u * u) * (v * v))
      + (L * L * L) * (C + 3 * D) * ((u * u * u) * v) + (L * L * L) * D * (u * u * u * u)) =
      (K1 * (L * L * L) * C) * (v * v * v * v) + (K1 * (L * L * L) * (3 * C + D)) * (u * (v * v * v))
      + (K1 * (L * L * L) * (3 * C + 3 * D)) * ((u * u) * (v * v))
      + (K1 * (L * L * L) * (C + 3 * D)) * ((u * u * u) * v) + (K1 * (L * L * L) * D) * (u * u * u * u) :=
    zexpr_eq [K1, L * L * L, C, 3 * C + D, 3 * C + 3 * D, C + 3 * D, D,
      v * v * v * v, u * (v * v * v), (u * u) * (v * v), (u * u * u) * v, u * u * u * u]
      (zv0 * (zv1 * zv2 * zv7 + zv1 * zv3 * zv8 + zv1 * zv4 * zv9 + zv1 * zv5 * zv10 + zv1 * zv6 * zv11))
      ((zv0 * zv1 * zv2) * zv7 + (zv0 * zv1 * zv3) * zv8 + (zv0 * zv1 * zv4) * zv9 + (zv0 * zv1 * zv5) * zv10 + (zv0 * zv1 * zv6) * zv11) rfl
  have hk2 : K2 * ((7 * (A * A * A * A) - 48 * (L * L) * (A * A)) * (v * v * v * v)
      + (28 * (A * A * A) * B - 96 * (L * L) * (A * A + A * B)) * (u * (v * v * v))
      + (42 * (A * A) * (B * B) - 48 * (L * L) * (A * A + 4 * A * B + B * B)) * ((u * u) * (v * v))
      + (28 * A * (B * B * B) - 96 * (L * L) * (A * B + B * B)) * ((u * u * u) * v)
      + (7 * (B * B * B * B) - 48 * (L * L) * (B * B)) * (u * u * u * u)) =
      (K2 * (7 * (A * A * A * A) - 48 * (L * L) * (A * A))) * (v * v * v * v)
      + (K2 * (28 * (A * A * A) * B - 96 * (L * L) * (A * A + A * B))) * (u * (v * v * v))
      + (K2 * (42 * (A * A) * (B * B) - 48 * (L * L) * (A * A + 4 * A * B + B * B))) * ((u * u) * (v * v))
      + (K2 * (28 * A * (B * B * B) - 96 * (L * L) * (A * B + B * B))) * ((u * u * u) * v)
      + (K2 * (7 * (B * B * B * B) - 48 * (L * L) * (B * B))) * (u * u * u * u) :=
    zexpr_eq [K2,
      7 * (A * A * A * A) - 48 * (L * L) * (A * A),
      28 * (A * A * A) * B - 96 * (L * L) * (A * A + A * B),
      42 * (A * A) * (B * B) - 48 * (L * L) * (A * A + 4 * A * B + B * B),
      28 * A * (B * B * B) - 96 * (L * L) * (A * B + B * B),
      7 * (B * B * B * B) - 48 * (L * L) * (B * B),
      v * v * v * v, u * (v * v * v), (u * u) * (v * v), (u * u * u) * v, u * u * u * u]
      (zv0 * (zv1 * zv6 + zv2 * zv7 + zv3 * zv8 + zv4 * zv9 + zv5 * zv10))
      ((zv0 * zv1) * zv6 + (zv0 * zv2) * zv7 + (zv0 * zv3) * zv8 + (zv0 * zv4) * zv9 + (zv0 * zv5) * zv10) rfl
  rw [hk0, hk1, hk2]
  unfold bernB0 bernB1 bernB2 bernB3 bernB4
  dsimp only [K0, K1, K2, A, B, C, D, hi]
  simp only [Int.add_mul]
  omega

/-- **Universal degree-4 Bernstein positivity certificate** on any interval $[a/L, b/L]$ with
    $b - a = 1$: if all five Bernstein coefficients $B_0, \dots, B_4$ are strictly positive,
    then $F_{\mathrm{scaled}}(h, p, q) > 0$ for ALL rational $p/q \in [a/L, b/L]$. -/
theorem F_scaled_bernstein_pos (h : Nat) (a b L : Int) (hL : 0 < L) (hab : b - a = 1)
    (h0 : bernB0 h a b L > 0) (h1 : bernB1 h a b L > 0) (h2 : bernB2 h a b L > 0)
    (h3 : bernB3 h a b L > 0) (h4 : bernB4 h a b L > 0)
    (p q : Int) (hq : 0 < q) (hlo : a * q ≤ L * p) (hhi : L * p ≤ b * q) :
    F_scaled h p q > 0 := by
  let u := L * p - a * q
  let v := b * q - L * p
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hv : 0 ≤ v := by dsimp [v]; omega
  have huv : u + v = q := by
    dsimp [u, v]
    have hba : b * q - a * q = q := by rw [← Int.sub_mul, hab, Int.one_mul]
    omega
  have hp : a * v + b * u = L * p := by
    dsimp [u, v]
    have h1 : a * (b * q - L * p) + b * (L * p - a * q) = (b - a) * (L * p) := by
      exact zexpr_eq [a, b, L, p, q]
        (zv0 * (zv1 * zv4 - zv2 * zv3) + zv1 * (zv2 * zv3 - zv0 * zv4))
        ((zv1 - zv0) * (zv2 * zv3)) rfl
    rw [h1, hab, Int.one_mul]
  have hscale : (L * L * L * L) * F_scaled h p q =
      bernB0 h a b L * (v * v * v * v)
      + bernB1 h a b L * (u * (v * v * v))
      + bernB2 h a b L * ((u * u) * (v * v))
      + bernB3 h a b L * ((u * u * u) * v)
      + bernB4 h a b L * (u * u * u * u) := by
    rw [← F_scaled_homog h L p q, ← hp, ← huv]
    exact F_scaled_bernstein_eq h a b L u v
  have ht0 : 0 ≤ bernB0 h a b L * (v * v * v * v) :=
    mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hv hv) hv) hv)
  have ht1 : 0 ≤ bernB1 h a b L * (u * (v * v * v)) :=
    mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg hu (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hv hv) hv))
  have ht2 : 0 ≤ bernB2 h a b L * ((u * u) * (v * v)) :=
    mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hu hu) (mul_nonneg_of_nonneg hv hv))
  have ht3 : 0 ≤ bernB3 h a b L * ((u * u * u) * v) :=
    mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hu hu) hu) hv)
  have ht4 : 0 ≤ bernB4 h a b L * (u * u * u * u) :=
    mul_nonneg_of_nonneg (by omega) (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg hu hu) hu) hu)
  have hsum_pos : 0 < (L * L * L * L) * F_scaled h p q := by
    rw [hscale]
    by_cases hup : 0 < u
    · have h4p : 0 < bernB4 h a b L * (u * u * u * u) :=
        mul_pos_of_pos h4 (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos hup hup) hup) hup)
      omega
    · have hvp : 0 < v := by omega
      have h0p : 0 < bernB0 h a b L * (v * v * v * v) :=
        mul_pos_of_pos h0 (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos hvp hvp) hvp) hvp)
      omega
  have hL4 : 0 < L * L * L * L := mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos hL hL) hL) hL
  exact pos_of_mul_pos_left hL4 hsum_pos

private theorem bern23_all_pos (h : Nat) (hh : h ≤ 18) :
    bernB0 h 2 3 1 > 0 ∧ bernB1 h 2 3 1 > 0 ∧ bernB2 h 2 3 1 > 0 ∧
    bernB3 h 2 3 1 > 0 ∧ bernB4 h 2 3 1 > 0 := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 => decide
  | n + 19 => omega

/-- **Universal positivity $F_h(\mu) > 0$ on $\mu \in [2, 3]$ for all $0 \le h \le 18$**
    (single-interval exact degree-4 Bernstein certificate). -/
theorem Fh_pos_on_2_3 (h : Nat) (hh : h ≤ 18) (p q : Int) (hq : 0 < q)
    (hlo : 2 * q ≤ p) (hhi : p ≤ 3 * q) : F_scaled h p q > 0 := by
  rcases bern23_all_pos h hh with ⟨h0, h1, h2, h3, h4⟩
  exact F_scaled_bernstein_pos h 2 3 1 (by decide) (by decide) h0 h1 h2 h3 h4 p q hq
    (by omega) (by omega)

private theorem bern34_le8_pos (h : Nat) (hh : h ≤ 8) :
    bernB0 h 3 4 1 > 0 ∧ bernB1 h 3 4 1 > 0 ∧ bernB2 h 3 4 1 > 0 ∧
    bernB3 h 3 4 1 > 0 ∧ bernB4 h 3 4 1 > 0 := by
  match h with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
  | n + 9 => omega

/-- **Universal positivity $F_h(\mu) > 0$ on $\mu \in [3, 4]$ for all $0 \le h \le 10$**
    (1 interval for $h \le 8$, 2 intervals $[3, 7/2] \cup [7/2, 4]$ for $h = 9$, and
    4 adaptive intervals $[3, 7/2] \cup [7/2, 15/4] \cup [15/4, 31/8] \cup [31/8, 4]$ for $h = 10$). -/
theorem Fh_pos_on_3_4 (h : Nat) (hh : h ≤ 10) (p q : Int) (hq : 0 < q)
    (hlo : 3 * q ≤ p) (hhi : p ≤ 4 * q) : F_scaled h p q > 0 := by
  by_cases h8 : h ≤ 8
  · rcases bern34_le8_pos h h8 with ⟨h0, h1, h2, h3, h4⟩
    exact F_scaled_bernstein_pos h 3 4 1 (by decide) (by decide) h0 h1 h2 h3 h4 p q hq
      (by omega) (by omega)
  · by_cases h9 : h = 9
    · subst h9
      by_cases hm : 2 * p ≤ 7 * q
      · exact F_scaled_bernstein_pos 9 6 7 2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) p q hq (by omega) (by omega)
      · exact F_scaled_bernstein_pos 9 7 8 2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) p q hq (by omega) (by omega)
    · have h10 : h = 10 := by omega
      subst h10
      by_cases m1 : 2 * p ≤ 7 * q
      · exact F_scaled_bernstein_pos 10 6 7 2 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) p q hq (by omega) (by omega)
      · by_cases m2 : 4 * p ≤ 15 * q
        · exact F_scaled_bernstein_pos 10 14 15 4 (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) p q hq (by omega) (by omega)
        · by_cases m3 : 8 * p ≤ 31 * q
          · exact F_scaled_bernstein_pos 10 30 31 8 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) p q hq (by omega) (by omega)
          · exact F_scaled_bernstein_pos 10 31 32 8 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) p q hq (by omega) (by omega)

/-- Exact $n_L$-cancellation identity in Li & Zong Theorem 1.4:
    $\frac{1137}{10000} \cdot 12 + \frac{3}{5} \cdot 12 - \frac{7137}{2500} \cdot 3 = 0$. -/
theorem nL_exact_cancellation :
    1137 * 12 + 6000 * 12 = 28548 * 3 := by
  decide

/-- Exact quadratic threshold of Theorem 1.4:
    $25 (s^2 - 34 s) < 551397 \implies s \le 166 \implies 2 s \le 332 < 336$. -/
theorem thm14_quadratic_bound (s : Nat) (h : 25 * (s * s) < 25 * (34 * s) + 551397) :
    s ≤ 166 ∧ 2 * s ≤ 332 ∧ 332 < 336 := by
  have hs : s ≤ 166 := by
    by_cases hle : s ≤ 166
    · exact hle
    · obtain ⟨k, rfl⟩ : ∃ k, s = 167 + k := ⟨s - 167, by omega⟩
      have hsq : 25 * ((167 + k) * (167 + k)) = 25 * (34 * (167 + k)) + 555275 + 25 * (k * k + 300 * k) := by
        have hk : (167 + k) * (167 + k) = 34 * (167 + k) + 22211 + (k * k + 300 * k) := by
          have : (167 + k) * (167 + k) = 167 * 167 + 334 * k + k * k := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
            omega
          omega
        omega
      omega
  exact ⟨hs, by omega, by decide⟩

/-- Sharpness of the Theorem 1.4 quadratic threshold at $s = 166$ vs $s = 167$. -/
theorem thm14_quadratic_tight :
    25 * (166 * 166 - 34 * 166) = 547800 ∧ 547800 < 551397 ∧
    25 * (167 * 167 - 34 * 167) = 555275 ∧ 555275 > 551397 := by
  decide

/-- **Complete Theorem 1.4 Aggregate Implication (`arXiv:2612.18655`, pp. 81–82):**
    Given any 10D lattice parameters `(s, nL)` and denominator-cleared (`× 10000`) coset sums
    satisfying the five Section 6 inequalities — strictly positive aggregate $G$-sum,
    $\sum_B h_B = \binom{s}{2}$, Lemma 6.8/6.9 $\mu$-excess $\le 12 n_L$, Lemma 6.10 harmonic
    bound $\sum_B h_B P(1 - \mu(B)/4) \ge -s/2$, and $D_4$-count balance — the $n_L$ terms
    cancel identically and force $s \le 166$, hence $2 s \le 332 < 336$. -/
theorem thm14_coset_aggregation (s nL : Nat)
    (sumMuExcess10000 sumHP10000 sumD10000 count46 : Int)
    (hGpos : 0 < 107800 * 1023 - 5000 * ((s : Int) * ((s : Int) - 1))
                 + sumMuExcess10000 - 23 * sumHP10000
                 + 50000 * (s : Int) + 6000 * sumD10000 - 28548 * count46)
    (hMu : sumMuExcess10000 ≤ 1137 * (12 * (nL : Int)))
    (hL610 : sumHP10000 ≥ -5000 * (s : Int))
    (hD : sumD10000 ≤ 12 * (nL : Int))
    (hC46 : count46 ≥ 3 * (nL : Int)) :
    s ≤ 166 ∧ 2 * s ≤ 332 ∧ 332 < 336 := by
  have hcancel : 1137 * (12 * (nL : Int)) + 6000 * (12 * (nL : Int)) - 28548 * (3 * (nL : Int)) = 0 := by
    omega
  have hineq : 5000 * ((s : Int) * ((s : Int) - 1)) < 107800 * 1023 + 165000 * (s : Int) := by
    omega
  have hnat : 25 * (s * s) < 25 * (34 * s) + 551397 := by
    have h1 : (s : Int) * ((s : Int) - 1) = (s : Int) * (s : Int) - (s : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    rw [h1] at hineq
    have h2 : 25 * ((s : Int) * (s : Int)) < 25 * (34 * (s : Int)) + 551397 := by omega
    have h3 : ((25 * (s * s) : Nat) : Int) < ((25 * (34 * s) + 551397 : Nat) : Int) := by
      simpa [Int.natCast_add, Int.natCast_mul] using h2
    exact Int.ofNat_lt.mp h3
  exact thm14_quadratic_bound s hnat

/-! ## Part 4: Unconditional Lower-Bound Lattice Witness (`2 Λ_{10}`, `κ*(B^{10}) ≥ 336`) -/

/-- Exact integer coordinates of a vector in the glued 10D lattice $L_{336} \cong 2 \Lambda_{10}$
    with quadratic form $\sum_{i=0}^8 x_i^2 + 3 x_9^2$. -/
structure Vec10 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  a  : Int
  b  : Int
  deriving DecidableEq, Repr

def zero10 : Vec10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def neg10 (u : Vec10) : Vec10 :=
  ⟨-u.x0, -u.x1, -u.x2, -u.x3, -u.x4, -u.x5, -u.x6, -u.x7, -u.a, -u.b⟩

def add10 (u v : Vec10) : Vec10 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3,
   u.x4 + v.x4, u.x5 + v.x5, u.x6 + v.x6, u.x7 + v.x7, u.a + v.a, u.b + v.b⟩

def sub10 (u v : Vec10) : Vec10 := add10 u (neg10 v)

def gram10 (u v : Vec10) : Int :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 +
  u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7 +
  u.a * v.a + 3 * (u.b * v.b)

def norm8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Int :=
  x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 + x5 * x5 + x6 * x6 + x7 * x7

/-- Scaled $E_8$ lattice (minimum squared norm 8): all 8 coordinates share the same parity
    and their sum is divisible by 4. -/
def inE8 (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Prop :=
  x1 % 2 = x0 % 2 ∧ x2 % 2 = x0 % 2 ∧ x3 % 2 = x0 % 2 ∧ x4 % 2 = x0 % 2 ∧
  x5 % 2 = x0 % 2 ∧ x6 % 2 = x0 % 2 ∧ x7 % 2 = x0 % 2 ∧
  (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) % 4 = 0

instance (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Decidable (inE8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  unfold inE8; infer_instance

/-- Glued 10D lattice $L_{336} = \{(x; a, b) \in \frac{1}{2} E_8 \times A_2 : \phi_{E_8}(x) = \phi_{2A_2}(a, b)\}$
    realizing $2 \Lambda_{10}$ (minimum squared norm 8, determinant $786432 = 3 \cdot 2^{18}$,
    center density $\delta = 1/(16\sqrt{3})$). -/
def inL336 (v : Vec10) : Prop :=
  (v.a - v.b) % 2 = 0 ∧
  let m1 := (v.a + v.b) / 2
  let m2 := v.b
  let r1 := m1 % 2
  let r2 := m2 % 2
  (r1 = 0 ∧ r2 = 0 ∧ inE8 v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7) ∨
  (r1 = 1 ∧ r2 = 0 ∧ inE8 (v.x0 - 2) v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7) ∨
  (r1 = 0 ∧ r2 = 1 ∧ inE8 (v.x0 - 1) (v.x1 - 1) (v.x2 - 1) (v.x3 - 1) v.x4 v.x5 v.x6 v.x7) ∨
  (r1 = 1 ∧ r2 = 1 ∧ inE8 (v.x0 + 1) (v.x1 - 1) (v.x2 - 1) (v.x3 - 1) v.x4 v.x5 v.x6 v.x7)

instance (v : Vec10) : Decidable (inL336 v) := by
  unfold inL336; infer_instance

theorem inL336_zero : inL336 zero10 := by decide

private theorem inE8_add (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : Int)
    (hx : inE8 x0 x1 x2 x3 x4 x5 x6 x7) (hy : inE8 y0 y1 y2 y3 y4 y5 y6 y7) :
    inE8 (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) (x4 + y4) (x5 + y5) (x6 + y6) (x7 + y7) := by
  rcases hx with ⟨p1, p2, p3, p4, p5, p6, p7, hsx⟩
  rcases hy with ⟨q1, q2, q3, q4, q5, q6, q7, hsy⟩
  have hmod2 : ∀ a b c d : Int, b % 2 = a % 2 → d % 2 = c % 2 → (b + d) % 2 = (a + c) % 2 := by
    intro a b c d h1 h2; omega
  have hmod4 : ∀ s t : Int, s % 4 = 0 → t % 4 = 0 → (s + t) % 4 = 0 := by
    intro s t h1 h2; omega
  refine ⟨hmod2 _ _ _ _ p1 q1, hmod2 _ _ _ _ p2 q2, hmod2 _ _ _ _ p3 q3,
          hmod2 _ _ _ _ p4 q4, hmod2 _ _ _ _ p5 q5, hmod2 _ _ _ _ p6 q6,
          hmod2 _ _ _ _ p7 q7, ?_⟩
  have hsum_eq : (x0 + y0) + (x1 + y1) + (x2 + y2) + (x3 + y3) + (x4 + y4) + (x5 + y5) + (x6 + y6) + (x7 + y7) =
      (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) + (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7) := by omega
  rw [hsum_eq]
  exact hmod4 _ _ hsx hsy

private theorem inE8_neg (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (hx : inE8 x0 x1 x2 x3 x4 x5 x6 x7) :
    inE8 (-x0) (-x1) (-x2) (-x3) (-x4) (-x5) (-x6) (-x7) := by
  rcases hx with ⟨p1, p2, p3, p4, p5, p6, p7, hsx⟩
  have hmod2 : ∀ a b : Int, b % 2 = a % 2 → (-b) % 2 = (-a) % 2 := by intro a b h; omega
  have hmod4 : ∀ s : Int, s % 4 = 0 → (-s) % 4 = 0 := by intro s h; omega
  refine ⟨hmod2 _ _ p1, hmod2 _ _ p2, hmod2 _ _ p3, hmod2 _ _ p4,
          hmod2 _ _ p5, hmod2 _ _ p6, hmod2 _ _ p7, ?_⟩
  have hsum_eq : -x0 + -x1 + -x2 + -x3 + -x4 + -x5 + -x6 + -x7 =
      -(x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) := by omega
  rw [hsum_eq]
  exact hmod4 _ hsx

private theorem inE8_shift (x0 x1 x2 x3 x4 x5 x6 x7 d0 d1 d2 d3 d4 d5 d6 d7 : Int)
    (hx : inE8 x0 x1 x2 x3 x4 x5 x6 x7) (hd : inE8 d0 d1 d2 d3 d4 d5 d6 d7) :
    inE8 (x0 + d0) (x1 + d1) (x2 + d2) (x3 + d3) (x4 + d4) (x5 + d5) (x6 + d6) (x7 + d7) :=
  inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx hd

private theorem inE8_eq_congr (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int)
    (e0 : a0 = b0) (e1 : a1 = b1) (e2 : a2 = b2) (e3 : a3 = b3)
    (e4 : a4 = b4) (e5 : a5 = b5) (e6 : a6 = b6) (e7 : a7 = b7)
    (h : inE8 a0 a1 a2 a3 a4 a5 a6 a7) : inE8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  subst e0 e1 e2 e3 e4 e5 e6 e7; exact h

theorem inL336_add (u v : Vec10) (hu : inL336 u) (hv : inL336 v) : inL336 (add10 u v) := by
  unfold inL336 add10 at *
  dsimp only at *
  rcases hu with ⟨habu, hcu⟩
  rcases hv with ⟨habv, hcv⟩
  refine ⟨by omega, ?_⟩
  have hm1 : (u.a + v.a + (u.b + v.b)) / 2 = (u.a + u.b) / 2 + (v.a + v.b) / 2 := by omega
  rw [hm1]
  have h04 : inE8 4 0 0 0 0 0 0 0 := by decide
  have h2222 : inE8 2 2 2 2 0 0 0 0 := by decide
  have hm2222 : inE8 (-2) 2 2 2 0 0 0 0 := by decide
  rcases hcu with ⟨hu1, hu2, hue⟩ | ⟨hu1, hu2, hue⟩ | ⟨hu1, hu2, hue⟩ | ⟨hu1, hu2, hue⟩ <;>
  rcases hcv with ⟨hv1, hv2, hve⟩ | ⟨hv1, hv2, hve⟩ | ⟨hv1, hv2, hve⟩ | ⟨hv1, hv2, hve⟩
  · left; refine ⟨by omega, by omega, inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve⟩
  · right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; right; right; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) h04)
  · right; right; right; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) h04)
  · right; right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; right; right; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) h04)
  · left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) h2222)
  · right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) hm2222)
  · right; right; right; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve)
  · right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) hm2222)
  · left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_add _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hue hve) hm2222)

theorem inL336_neg (u : Vec10) (hu : inL336 u) : inL336 (neg10 u) := by
  unfold inL336 neg10 at *
  dsimp only at *
  rcases hu with ⟨hab, hc⟩
  refine ⟨by omega, ?_⟩
  have hm1 : (-u.a + -u.b) / 2 = -((u.a + u.b) / 2) := by omega
  rw [hm1]
  have hm4 : inE8 (-4) 0 0 0 0 0 0 0 := by decide
  have hm2 : inE8 (-2) (-2) (-2) (-2) 0 0 0 0 := by decide
  have hp2 : inE8 2 (-2) (-2) (-2) 0 0 0 0 := by decide
  rcases hc with ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
  · left; refine ⟨by omega, by omega, inE8_neg _ _ _ _ _ _ _ _ he⟩
  · right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_neg _ _ _ _ _ _ _ _ he) hm4)
  · right; right; left; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_neg _ _ _ _ _ _ _ _ he) hm2)
  · right; right; right; refine ⟨by omega, by omega, ?_⟩
    exact inE8_eq_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inE8_shift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (inE8_neg _ _ _ _ _ _ _ _ he) hp2)

theorem inL336_sub (u v : Vec10) (hu : inL336 u) (hv : inL336 v) : inL336 (sub10 u v) :=
  inL336_add u (neg10 v) hu (inL336_neg v hv)

private theorem odd_sq_ge_one (x : Int) (h : x % 2 = 1) : 1 ≤ x * x := by
  by_cases h0 : 0 < x
  · have : 1 ≤ x := by omega
    have := Int.mul_le_mul this this (by omega) (by omega)
    omega
  · have : 1 ≤ -x := by omega
    have hmul := Int.mul_le_mul this this (by omega) (by omega)
    rw [Int.neg_mul_neg] at hmul
    omega

private theorem nonzero_even_sq_ge_four (x : Int) (he : x % 2 = 0) (hne : x ≠ 0) : 4 ≤ x * x := by
  by_cases h0 : 0 < x
  · have : 2 ≤ x := by omega
    have := Int.mul_le_mul this this (by omega) (by omega)
    omega
  · have : 2 ≤ -x := by omega
    have hmul := Int.mul_le_mul this this (by omega) (by omega)
    rw [Int.neg_mul_neg] at hmul
    omega

private theorem ge_two_sq_ge_four (x : Int) (h : 2 ≤ x ∨ x ≤ -2) : 4 ≤ x * x := by
  rcases h with h1 | h2
  · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
  · have h' : 2 ≤ -x := by omega
    have hmul := Int.mul_le_mul h' h' (by omega) (by omega)
    rw [Int.neg_mul_neg] at hmul; omega

/-- Every nonzero vector of our scaled $E_8$ has squared norm $\ge 8$. -/
theorem inE8_min_norm (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (he : inE8 x0 x1 x2 x3 x4 x5 x6 x7)
    (hne : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0 ∨ x7 ≠ 0) :
    8 ≤ norm8 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold inE8 at he
  unfold norm8
  rcases he with ⟨p1, p2, p3, p4, p5, p6, p7, hsum⟩
  by_cases hp : x0 % 2 = 1
  · have s0 := odd_sq_ge_one x0 hp
    have s1 := odd_sq_ge_one x1 (by omega)
    have s2 := odd_sq_ge_one x2 (by omega)
    have s3 := odd_sq_ge_one x3 (by omega)
    have s4 := odd_sq_ge_one x4 (by omega)
    have s5 := odd_sq_ge_one x5 (by omega)
    have s6 := odd_sq_ge_one x6 (by omega)
    have s7 := odd_sq_ge_one x7 (by omega)
    omega
  · have p0 : x0 % 2 = 0 := by omega
    -- All coordinates are even and sum ≡ 0 (mod 4). Either some |x_i| >= 4 (sq >= 16)
    -- or at least two coordinates are nonzero even (each sq >= 4, sum >= 8).
    have sq0 := sq_nonneg x0; have sq1 := sq_nonneg x1; have sq2 := sq_nonneg x2; have sq3 := sq_nonneg x3
    have sq4 := sq_nonneg x4; have sq5 := sq_nonneg x5; have sq6 := sq_nonneg x6; have sq7 := sq_nonneg x7
    by_cases hb : (4 ≤ x0 ∨ x0 ≤ -4) ∨ (4 ≤ x1 ∨ x1 ≤ -4) ∨ (4 ≤ x2 ∨ x2 ≤ -4) ∨ (4 ≤ x3 ∨ x3 ≤ -4) ∨
                  (4 ≤ x4 ∨ x4 ≤ -4) ∨ (4 ≤ x5 ∨ x5 ≤ -4) ∨ (4 ≤ x6 ∨ x6 ≤ -4) ∨ (4 ≤ x7 ∨ x7 ≤ -4)
    · have h4sq : ∀ y : Int, (4 ≤ y ∨ y ≤ -4) → 16 ≤ y * y := fun y hy => by
        rcases hy with h1 | h2
        · have := Int.mul_le_mul h1 h1 (by omega) (by omega); omega
        · have h' : 4 ≤ -y := by omega
          have hm := Int.mul_le_mul h' h' (by omega) (by omega)
          rw [Int.neg_mul_neg] at hm; omega
      rcases hb with h | h | h | h | h | h | h | h <;>
        (have := h4sq _ h; omega)
    · -- Every coordinate is in {-2, 0, 2}: x_i^2 = 4 * nz(x_i) and x_i ≡ 2 * nz(x_i) (mod 4).
      have hsmall : ∀ y : Int, y % 2 = 0 → ¬ (4 ≤ y ∨ y ≤ -4) → (y = -2 ∨ y = 0 ∨ y = 2) := by
        intro y hy hnb; omega
      have hpar : ∀ y : Int, y % 2 = x0 % 2 → y % 2 = 0 := by intro y hy; omega
      have c0 := hsmall x0 p0 (fun h => hb (Or.inl h))
      have c1 := hsmall x1 (hpar x1 p1) (fun h => hb (Or.inr (Or.inl h)))
      have c2 := hsmall x2 (hpar x2 p2) (fun h => hb (Or.inr (Or.inr (Or.inl h))))
      have c3 := hsmall x3 (hpar x3 p3) (fun h => hb (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      have c4 := hsmall x4 (hpar x4 p4) (fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      have c5 := hsmall x5 (hpar x5 p5) (fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      have c6 := hsmall x6 (hpar x6 p6) (fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      have c7 := hsmall x7 (hpar x7 p7) (fun h => hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
      have hprop : ∀ y : Int, (y = -2 ∨ y = 0 ∨ y = 2) →
          ∃ k : Int, y * y = 4 * k ∧ (y - 2 * k) % 4 = 0 ∧ (0 ≤ k) ∧ (y ≠ 0 → 1 ≤ k) := by
        intro y hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, by decide, by decide, by decide, fun _ => by decide⟩
        · exact ⟨0, by decide, by decide, by decide, fun h => absurd rfl h⟩
        · exact ⟨1, by decide, by decide, by decide, fun _ => by decide⟩
      rcases hprop x0 c0 with ⟨k0, e0, m0, z0, n0⟩
      rcases hprop x1 c1 with ⟨k1, e1, m1, z1, n1⟩
      rcases hprop x2 c2 with ⟨k2, e2, m2, z2, n2⟩
      rcases hprop x3 c3 with ⟨k3, e3, m3, z3, n3⟩
      rcases hprop x4 c4 with ⟨k4, e4, m4, z4, n4⟩
      rcases hprop x5 c5 with ⟨k5, e5, m5, z5, n5⟩
      rcases hprop x6 c6 with ⟨k6, e6, m6, z6, n6⟩
      rcases hprop x7 c7 with ⟨k7, e7, m7, z7, n7⟩
      rw [e0, e1, e2, e3, e4, e5, e6, e7]
      clear c0 c1 c2 c3 c4 c5 c6 c7 e0 e1 e2 e3 e4 e5 e6 e7 p0 p1 p2 p3 p4 p5 p6 p7 hpar hsmall hb
      have hge1 : 1 ≤ k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 := by
        rcases hne with h | h | h | h | h | h | h | h
        · have := n0 h; omega
        · have := n1 h; omega
        · have := n2 h; omega
        · have := n3 h; omega
        · have := n4 h; omega
        · have := n5 h; omega
        · have := n6 h; omega
        · have := n7 h; omega
      clear hne n0 n1 n2 n3 n4 n5 n6 n7
      have heven : (2 * (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7)) % 4 = 0 := by
        have hdiff : ((x0 - 2 * k0) + (x1 - 2 * k1) + (x2 - 2 * k2) + (x3 - 2 * k3) +
                      (x4 - 2 * k4) + (x5 - 2 * k5) + (x6 - 2 * k6) + (x7 - 2 * k7)) % 4 = 0 := by
          have ha : ∀ a b : Int, a % 4 = 0 → b % 4 = 0 → (a + b) % 4 = 0 := by intro a b ha hb; omega
          exact ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ (ha _ _ m0 m1) m2) m3) m4) m5) m6) m7
        have hrew : (x0 - 2 * k0) + (x1 - 2 * k1) + (x2 - 2 * k2) + (x3 - 2 * k3) +
                    (x4 - 2 * k4) + (x5 - 2 * k5) + (x6 - 2 * k6) + (x7 - 2 * k7) =
            (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) -
            2 * (k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7) := by omega
        rw [hrew] at hdiff
        have hs0 : ∀ s t : Int, s % 4 = 0 → (s - t) % 4 = 0 → t % 4 = 0 := by intro s t h1 h2; omega
        exact hs0 _ _ hsum hdiff
      omega

private theorem deepHole1_min_norm (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (he : inE8 (x0 - 2) x1 x2 x3 x4 x5 x6 x7) :
    4 ≤ norm8 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold inE8 at he; unfold norm8
  rcases he with ⟨p1, p2, p3, p4, p5, p6, p7, hsum⟩
  by_cases hp : x0 % 2 = 1
  · have hpar1 : ∀ y : Int, y % 2 = (x0 - 2) % 2 → y % 2 = 1 := by intro y hy; omega
    have s0 := odd_sq_ge_one x0 hp; have s1 := odd_sq_ge_one x1 (hpar1 x1 p1)
    have s2 := odd_sq_ge_one x2 (hpar1 x2 p2); have s3 := odd_sq_ge_one x3 (hpar1 x3 p3)
    have s4 := sq_nonneg x4; have s5 := sq_nonneg x5; have s6 := sq_nonneg x6; have s7 := sq_nonneg x7
    omega
  · have p0 : x0 % 2 = 0 := by omega
    have hpar0 : ∀ y : Int, y % 2 = (x0 - 2) % 2 → y % 2 = 0 := by intro y hy; omega
    have e1 := hpar0 x1 p1; have e2 := hpar0 x2 p2; have e3 := hpar0 x3 p3
    have e4 := hpar0 x4 p4; have e5 := hpar0 x5 p5; have e6 := hpar0 x6 p6; have e7 := hpar0 x7 p7
    have hne : x0 ≠ 0 ∨ x1 ≠ 0 ∨ x2 ≠ 0 ∨ x3 ≠ 0 ∨ x4 ≠ 0 ∨ x5 ≠ 0 ∨ x6 ≠ 0 ∨ x7 ≠ 0 := by
      by_cases z0 : x0 = 0
      · by_cases z1 : x1 = 0
        · by_cases z2 : x2 = 0
          · by_cases z3 : x3 = 0
            · by_cases z4 : x4 = 0
              · by_cases z5 : x5 = 0
                · by_cases z6 : x6 = 0
                  · by_cases z7 : x7 = 0
                    · subst z0 z1 z2 z3 z4 z5 z6 z7; simp at hsum
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z7))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z6))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z5)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z4))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl z3)))
          · exact Or.inr (Or.inr (Or.inl z2))
        · exact Or.inr (Or.inl z1)
      · exact Or.inl z0
    have sq0 := sq_nonneg x0; have sq1 := sq_nonneg x1; have sq2 := sq_nonneg x2; have sq3 := sq_nonneg x3
    have sq4 := sq_nonneg x4; have sq5 := sq_nonneg x5; have sq6 := sq_nonneg x6; have sq7 := sq_nonneg x7
    rcases hne with h | h | h | h | h | h | h | h
    · have := nonzero_even_sq_ge_four x0 p0 h; omega
    · have := nonzero_even_sq_ge_four x1 e1 h; omega
    · have := nonzero_even_sq_ge_four x2 e2 h; omega
    · have := nonzero_even_sq_ge_four x3 e3 h; omega
    · have := nonzero_even_sq_ge_four x4 e4 h; omega
    · have := nonzero_even_sq_ge_four x5 e5 h; omega
    · have := nonzero_even_sq_ge_four x6 e6 h; omega
    · have := nonzero_even_sq_ge_four x7 e7 h; omega

private theorem deepHole23_min_norm (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (hp01 : x1 % 2 = x0 % 2) (hp02 : x2 % 2 = x0 % 2) (hp03 : x3 % 2 = x0 % 2)
    (hp45 : x5 % 2 = x4 % 2) (hp46 : x6 % 2 = x4 % 2) (hp47 : x7 % 2 = x4 % 2)
    (hopp : x4 % 2 ≠ x0 % 2) :
    4 ≤ norm8 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold norm8
  have sq0 := sq_nonneg x0; have sq1 := sq_nonneg x1; have sq2 := sq_nonneg x2; have sq3 := sq_nonneg x3
  have sq4 := sq_nonneg x4; have sq5 := sq_nonneg x5; have sq6 := sq_nonneg x6; have sq7 := sq_nonneg x7
  by_cases hp : x0 % 2 = 1
  · have s0 := odd_sq_ge_one x0 hp; have s1 := odd_sq_ge_one x1 (by omega)
    have s2 := odd_sq_ge_one x2 (by omega); have s3 := odd_sq_ge_one x3 (by omega)
    omega
  · have s4 := odd_sq_ge_one x4 (by omega); have s5 := odd_sq_ge_one x5 (by omega)
    have s6 := odd_sq_ge_one x6 (by omega); have s7 := odd_sq_ge_one x7 (by omega)
    omega

private theorem A2_nonzero_min_norm (a b : Int) (hab : (a - b) % 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    4 ≤ a * a + 3 * (b * b) := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by omega
    have h4 := nonzero_even_sq_ge_four a (by omega) ha
    omega
  · by_cases hb1 : b = 1 ∨ b = -1
    · have ha : a % 2 = 1 := by omega
      have h1 := odd_sq_ge_one a ha
      rcases hb1 with rfl | rfl <;> omega
    · have h2 : 2 ≤ b ∨ b ≤ -2 :=
        if hpos : 2 ≤ b then Or.inl hpos else Or.inr (by omega)
      have h4 := ge_two_sq_ge_four b h2
      have ha := sq_nonneg a
      omega

private theorem twoA2_nonzero_min_norm (a b : Int) (hab : (a - b) % 2 = 0)
    (hr1 : ((a + b) / 2) % 2 = 0) (hr2 : b % 2 = 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    16 ≤ a * a + 3 * (b * b) := by
  let a' := a / 2
  let b' := b / 2
  have ha : a = 2 * a' := by dsimp [a']; omega
  have hb : b = 2 * b' := by dsimp [b']; omega
  have hab' : (a' - b') % 2 = 0 := by dsimp [a', b']; omega
  have hne' : a' ≠ 0 ∨ b' ≠ 0 :=
    if ha' : a' = 0 then Or.inr (by dsimp [a', b'] at *; omega) else Or.inl ha'
  have h4 := A2_nonzero_min_norm a' b' hab' hne'
  rw [ha, hb]
  have hid : (2 * a') * (2 * a') + 3 * ((2 * b') * (2 * b')) = 4 * (a' * a' + 3 * (b' * b')) := by
    exact zexpr_eq [a', b'] ((2 * zv0) * (2 * zv0) + 3 * ((2 * zv1) * (2 * zv1))) (4 * (zv0 * zv0 + 3 * (zv1 * zv1))) rfl
  omega

/-- **Universal minimum-norm theorem for $L_{336} \cong 2 \Lambda_{10}$**:
    Every nonzero vector $v \in L_{336}$ satisfies $\langle v, v \rangle \ge 8$. -/
theorem L336_min_norm_ge_8 (v : Vec10) (hv : inL336 v) (hne : v ≠ zero10) :
    8 ≤ gram10 v v := by
  unfold inL336 at hv
  dsimp only at hv
  rcases hv with ⟨hab, hcos⟩
  have hgram : gram10 v v = norm8 v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7 + (v.a * v.a + 3 * (v.b * v.b)) := by
    unfold gram10 norm8; omega
  rw [hgram]
  have hn8_nn : 0 ≤ norm8 v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7 := by
    unfold norm8
    have := sq_nonneg v.x0; have := sq_nonneg v.x1; have := sq_nonneg v.x2; have := sq_nonneg v.x3
    have := sq_nonneg v.x4; have := sq_nonneg v.x5; have := sq_nonneg v.x6; have := sq_nonneg v.x7
    omega
  have ha2_nn : 0 ≤ v.a * v.a + 3 * (v.b * v.b) := by
    have := sq_nonneg v.a; have := sq_nonneg v.b; omega
  rcases hcos with ⟨hr1, hr2, he⟩ | ⟨hr1, hr2, he⟩ | ⟨hr1, hr2, he⟩ | ⟨hr1, hr2, he⟩
  · by_cases hab0 : v.a = 0 ∧ v.b = 0
    · have hxne : v.x0 ≠ 0 ∨ v.x1 ≠ 0 ∨ v.x2 ≠ 0 ∨ v.x3 ≠ 0 ∨ v.x4 ≠ 0 ∨ v.x5 ≠ 0 ∨ v.x6 ≠ 0 ∨ v.x7 ≠ 0 := by
        rcases v with ⟨x0, x1, x2, x3, x4, x5, x6, x7, a, b⟩
        dsimp only at hab0
        rcases hab0 with ⟨rfl, rfl⟩
        by_cases z0 : x0 = 0
        · by_cases z1 : x1 = 0
          · by_cases z2 : x2 = 0
            · by_cases z3 : x3 = 0
              · by_cases z4 : x4 = 0
                · by_cases z5 : x5 = 0
                  · by_cases z6 : x6 = 0
                    · by_cases z7 : x7 = 0
                      · subst z0 z1 z2 z3 z4 z5 z6 z7; exact absurd rfl hne
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z7))))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z6))))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z5)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z4))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl z3)))
            · exact Or.inr (Or.inr (Or.inl z2))
          · exact Or.inr (Or.inl z1)
        · exact Or.inl z0
      have h8 := inE8_min_norm v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7 he hxne
      omega
    · have hne_ab : v.a ≠ 0 ∨ v.b ≠ 0 :=
        if ha0 : v.a = 0 then Or.inr (fun hb0 => hab0 ⟨ha0, hb0⟩) else Or.inl ha0
      have h16 := twoA2_nonzero_min_norm v.a v.b hab hr1 hr2 hne_ab
      omega
  · have hne_ab : v.a ≠ 0 ∨ v.b ≠ 0 :=
      if ha0 : v.a = 0 then Or.inr (by omega) else Or.inl ha0
    have h4x := deepHole1_min_norm v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7 he
    have h4y := A2_nonzero_min_norm v.a v.b hab hne_ab
    omega
  · have hne_ab : v.a ≠ 0 ∨ v.b ≠ 0 :=
      if ha0 : v.a = 0 then Or.inr (by omega) else Or.inl ha0
    unfold inE8 at he
    have h4x := deepHole23_min_norm v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4y := A2_nonzero_min_norm v.a v.b hab hne_ab
    omega
  · have hne_ab : v.a ≠ 0 ∨ v.b ≠ 0 :=
      if ha0 : v.a = 0 then Or.inr (by omega) else Or.inl ha0
    unfold inE8 at he
    have h4x := deepHole23_min_norm v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4y := A2_nonzero_min_norm v.a v.b hab hne_ab
    omega

/-- Any two distinct minimal vectors of $L_{336}$ automatically have pairwise cosine $\le 1/2$
    (i.e. $2 \langle u, v \rangle \le 8$, angular separation $\ge 60^\circ$). -/
theorem L336_distinct_minimal_angle (u v : Vec10)
    (hu : inL336 u) (hv : inL336 v)
    (hnu : gram10 u u = 8) (hnv : gram10 v v = 8) (hne : u ≠ v) :
    2 * gram10 u v ≤ 8 := by
  have hsub : inL336 (sub10 u v) := inL336_sub u v hu hv
  have hsub_ne : sub10 u v ≠ zero10 := by
    intro h0
    apply hne
    rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7, ua, ub⟩
    rcases v with ⟨v0, v1, v2, v3, v4, v5, v6, v7, va, vb⟩
    unfold sub10 add10 neg10 zero10 at h0
    dsimp only at h0
    injection h0 with e0 e1 e2 e3 e4 e5 e6 e7 ea eb
    have h0' : u0 = v0 := by omega
    have h1' : u1 = v1 := by omega
    have h2' : u2 = v2 := by omega
    have h3' : u3 = v3 := by omega
    have h4' : u4 = v4 := by omega
    have h5' : u5 = v5 := by omega
    have h6' : u6 = v6 := by omega
    have h7' : u7 = v7 := by omega
    have ha' : ua = va := by omega
    have hb' : ub = vb := by omega
    rw [h0', h1', h2', h3', h4', h5', h6', h7', ha', hb']
  have hge := L336_min_norm_ge_8 (sub10 u v) hsub hsub_ne
  have hpol : gram10 (sub10 u v) (sub10 u v) = gram10 u u + gram10 v v - 2 * gram10 u v := by
    unfold gram10 sub10 add10 neg10
    have hsq : ∀ x y : Int, (x + -y) * (x + -y) = x * x + y * y - 2 * (x * y) := fun x y => by
      exact zexpr_eq [x, y] ((zv0 + -zv1) * (zv0 + -zv1)) (zv0 * zv0 + zv1 * zv1 - 2 * (zv0 * zv1)) rfl
    rw [hsq u.x0 v.x0, hsq u.x1 v.x1, hsq u.x2 v.x2, hsq u.x3 v.x3,
        hsq u.x4 v.x4, hsq u.x5 v.x5, hsq u.x6 v.x6, hsq u.x7 v.x7,
        hsq u.a v.a, hsq u.b v.b]
    omega
  omega

/-- Strictly lexicographically sorted 336 minimal vectors of $L_{336} \cong 2 \Lambda_{10}$
    (240 from $E_8 \times \{0\}$ plus 32 each from the three deep-hole cosets), split into
    7 chunks of 48 vectors for linear-depth Pure-`Init` kernel verification. -/
private def w336_0 : List Vec10 := [
  ⟨-2, -2, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-2, 0, -2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-2, 0, 0, -2, 0, 0, 0, 0, 0, 0⟩, ⟨-2, 0, 0, 0, -2, 0, 0, 0, 0, 0⟩,
  ⟨-2, 0, 0, 0, 0, -2, 0, 0, 0, 0⟩, ⟨-2, 0, 0, 0, 0, 0, -2, 0, 0, 0⟩,
  ⟨-2, 0, 0, 0, 0, 0, 0, -2, 0, 0⟩, ⟨-2, 0, 0, 0, 0, 0, 0, 0, -2, 0⟩,
  ⟨-2, 0, 0, 0, 0, 0, 0, 0, 2, 0⟩, ⟨-2, 0, 0, 0, 0, 0, 0, 2, 0, 0⟩,
  ⟨-2, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨-2, 0, 0, 0, 0, 2, 0, 0, 0, 0⟩,
  ⟨-2, 0, 0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨-2, 0, 0, 2, 0, 0, 0, 0, 0, 0⟩,
  ⟨-2, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨-2, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨-1, -1, -1, -1, -1, -1, -1, -1, 0, 0⟩, ⟨-1, -1, -1, -1, -1, -1, 1, 1, 0, 0⟩,
  ⟨-1, -1, -1, -1, -1, 1, -1, 1, 0, 0⟩, ⟨-1, -1, -1, -1, -1, 1, 1, -1, 0, 0⟩,
  ⟨-1, -1, -1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, -1, -1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, -1, -1, -1, 1, -1, -1, 1, 0, 0⟩, ⟨-1, -1, -1, -1, 1, -1, 1, -1, 0, 0⟩,
  ⟨-1, -1, -1, -1, 1, 1, -1, -1, 0, 0⟩, ⟨-1, -1, -1, -1, 1, 1, 1, 1, 0, 0⟩,
  ⟨-1, -1, -1, 1, -1, -1, -1, 1, 0, 0⟩, ⟨-1, -1, -1, 1, -1, -1, 1, -1, 0, 0⟩,
  ⟨-1, -1, -1, 1, -1, 1, -1, -1, 0, 0⟩, ⟨-1, -1, -1, 1, -1, 1, 1, 1, 0, 0⟩,
  ⟨-1, -1, -1, 1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, -1, -1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨-1, -1, -1, 1, 1, -1, -1, -1, 0, 0⟩, ⟨-1, -1, -1, 1, 1, -1, 1, 1, 0, 0⟩,
  ⟨-1, -1, -1, 1, 1, 1, -1, 1, 0, 0⟩, ⟨-1, -1, -1, 1, 1, 1, 1, -1, 0, 0⟩,
  ⟨-1, -1, 1, -1, -1, -1, -1, 1, 0, 0⟩, ⟨-1, -1, 1, -1, -1, -1, 1, -1, 0, 0⟩,
  ⟨-1, -1, 1, -1, -1, 1, -1, -1, 0, 0⟩, ⟨-1, -1, 1, -1, -1, 1, 1, 1, 0, 0⟩,
  ⟨-1, -1, 1, -1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, -1, 1, -1, 0, 0, 0, 0, 1, 1⟩,
  ⟨-1, -1, 1, -1, 1, -1, -1, -1, 0, 0⟩, ⟨-1, -1, 1, -1, 1, -1, 1, 1, 0, 0⟩,
  ⟨-1, -1, 1, -1, 1, 1, -1, 1, 0, 0⟩, ⟨-1, -1, 1, -1, 1, 1, 1, -1, 0, 0⟩,
  ⟨-1, -1, 1, 1, -1, -1, -1, -1, 0, 0⟩, ⟨-1, -1, 1, 1, -1, -1, 1, 1, 0, 0⟩
]
private def w336_1 : List Vec10 := [
  ⟨-1, -1, 1, 1, -1, 1, -1, 1, 0, 0⟩, ⟨-1, -1, 1, 1, -1, 1, 1, -1, 0, 0⟩,
  ⟨-1, -1, 1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, -1, 1, 1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, -1, 1, 1, 1, -1, -1, 1, 0, 0⟩, ⟨-1, -1, 1, 1, 1, -1, 1, -1, 0, 0⟩,
  ⟨-1, -1, 1, 1, 1, 1, -1, -1, 0, 0⟩, ⟨-1, -1, 1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨-1, 1, -1, -1, -1, -1, -1, 1, 0, 0⟩, ⟨-1, 1, -1, -1, -1, -1, 1, -1, 0, 0⟩,
  ⟨-1, 1, -1, -1, -1, 1, -1, -1, 0, 0⟩, ⟨-1, 1, -1, -1, -1, 1, 1, 1, 0, 0⟩,
  ⟨-1, 1, -1, -1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, 1, -1, -1, 0, 0, 0, 0, 1, 1⟩,
  ⟨-1, 1, -1, -1, 1, -1, -1, -1, 0, 0⟩, ⟨-1, 1, -1, -1, 1, -1, 1, 1, 0, 0⟩,
  ⟨-1, 1, -1, -1, 1, 1, -1, 1, 0, 0⟩, ⟨-1, 1, -1, -1, 1, 1, 1, -1, 0, 0⟩,
  ⟨-1, 1, -1, 1, -1, -1, -1, -1, 0, 0⟩, ⟨-1, 1, -1, 1, -1, -1, 1, 1, 0, 0⟩,
  ⟨-1, 1, -1, 1, -1, 1, -1, 1, 0, 0⟩, ⟨-1, 1, -1, 1, -1, 1, 1, -1, 0, 0⟩,
  ⟨-1, 1, -1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, 1, -1, 1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, 1, -1, 1, 1, -1, -1, 1, 0, 0⟩, ⟨-1, 1, -1, 1, 1, -1, 1, -1, 0, 0⟩,
  ⟨-1, 1, -1, 1, 1, 1, -1, -1, 0, 0⟩, ⟨-1, 1, -1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨-1, 1, 1, -1, -1, -1, -1, -1, 0, 0⟩, ⟨-1, 1, 1, -1, -1, -1, 1, 1, 0, 0⟩,
  ⟨-1, 1, 1, -1, -1, 1, -1, 1, 0, 0⟩, ⟨-1, 1, 1, -1, -1, 1, 1, -1, 0, 0⟩,
  ⟨-1, 1, 1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨-1, 1, 1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨-1, 1, 1, -1, 1, -1, -1, 1, 0, 0⟩, ⟨-1, 1, 1, -1, 1, -1, 1, -1, 0, 0⟩,
  ⟨-1, 1, 1, -1, 1, 1, -1, -1, 0, 0⟩, ⟨-1, 1, 1, -1, 1, 1, 1, 1, 0, 0⟩,
  ⟨-1, 1, 1, 1, -1, -1, -1, 1, 0, 0⟩, ⟨-1, 1, 1, 1, -1, -1, 1, -1, 0, 0⟩,
  ⟨-1, 1, 1, 1, -1, 1, -1, -1, 0, 0⟩, ⟨-1, 1, 1, 1, -1, 1, 1, 1, 0, 0⟩,
  ⟨-1, 1, 1, 1, 0, 0, 0, 0, -1, -1⟩, ⟨-1, 1, 1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨-1, 1, 1, 1, 1, -1, -1, -1, 0, 0⟩, ⟨-1, 1, 1, 1, 1, -1, 1, 1, 0, 0⟩,
  ⟨-1, 1, 1, 1, 1, 1, -1, 1, 0, 0⟩, ⟨-1, 1, 1, 1, 1, 1, 1, -1, 0, 0⟩
]
private def w336_2 : List Vec10 := [
  ⟨0, -2, -2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, -2, 0, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, -2, 0, 0, -2, 0, 0, 0, 0, 0⟩, ⟨0, -2, 0, 0, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, -2, 0, 0, 0, 0, -2, 0, 0, 0⟩, ⟨0, -2, 0, 0, 0, 0, 0, -2, 0, 0⟩,
  ⟨0, -2, 0, 0, 0, 0, 0, 0, -2, 0⟩, ⟨0, -2, 0, 0, 0, 0, 0, 0, 2, 0⟩,
  ⟨0, -2, 0, 0, 0, 0, 0, 2, 0, 0⟩, ⟨0, -2, 0, 0, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, -2, 0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, -2, 0, 0, 2, 0, 0, 0, 0, 0⟩,
  ⟨0, -2, 0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨0, -2, 2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -2, -2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, -2, 0, -2, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, -2, 0, 0, -2, 0, 0, 0, 0⟩, ⟨0, 0, -2, 0, 0, 0, -2, 0, 0, 0⟩,
  ⟨0, 0, -2, 0, 0, 0, 0, -2, 0, 0⟩, ⟨0, 0, -2, 0, 0, 0, 0, 0, -2, 0⟩,
  ⟨0, 0, -2, 0, 0, 0, 0, 0, 2, 0⟩, ⟨0, 0, -2, 0, 0, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, -2, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, -2, 0, 0, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, -2, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 0, -2, 2, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, -2, -2, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, -2, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, -2, 0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, -2, 0, 0, 0, -2, 0, 0⟩,
  ⟨0, 0, 0, -2, 0, 0, 0, 0, -2, 0⟩, ⟨0, 0, 0, -2, 0, 0, 0, 0, 2, 0⟩,
  ⟨0, 0, 0, -2, 0, 0, 0, 2, 0, 0⟩, ⟨0, 0, 0, -2, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, -2, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 0, -2, 2, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, -2, -2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, -2, 0, -2, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, -2, 0, 0, -2, 0, 0⟩, ⟨0, 0, 0, 0, -2, 0, 0, 0, -2, 0⟩,
  ⟨0, 0, 0, 0, -2, 0, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, -2, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 0, 0, -2, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, -2, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, -1, -1, -1, -1, -1, 1⟩, ⟨0, 0, 0, 0, -1, -1, -1, -1, 1, -1⟩,
  ⟨0, 0, 0, 0, -1, -1, -1, 1, -1, -1⟩, ⟨0, 0, 0, 0, -1, -1, -1, 1, 1, 1⟩
]
private def w336_3 : List Vec10 := [
  ⟨0, 0, 0, 0, -1, -1, 1, -1, -1, -1⟩, ⟨0, 0, 0, 0, -1, -1, 1, -1, 1, 1⟩,
  ⟨0, 0, 0, 0, -1, -1, 1, 1, -1, 1⟩, ⟨0, 0, 0, 0, -1, -1, 1, 1, 1, -1⟩,
  ⟨0, 0, 0, 0, -1, 1, -1, -1, -1, -1⟩, ⟨0, 0, 0, 0, -1, 1, -1, -1, 1, 1⟩,
  ⟨0, 0, 0, 0, -1, 1, -1, 1, -1, 1⟩, ⟨0, 0, 0, 0, -1, 1, -1, 1, 1, -1⟩,
  ⟨0, 0, 0, 0, -1, 1, 1, -1, -1, 1⟩, ⟨0, 0, 0, 0, -1, 1, 1, -1, 1, -1⟩,
  ⟨0, 0, 0, 0, -1, 1, 1, 1, -1, -1⟩, ⟨0, 0, 0, 0, -1, 1, 1, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, 0, -2, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, -2, 0, -2, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, -2, 0, 0, -2, 0⟩, ⟨0, 0, 0, 0, 0, -2, 0, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, 0, -2, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0, -2, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, -2, -2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, -2, 0, -2, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, -2, 0, 2, 0⟩, ⟨0, 0, 0, 0, 0, 0, -2, 2, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, -2, -2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, -2, 2, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 2, -2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 2, 2, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 2, -2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 2, 0, -2, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 2, 0, 2, 0⟩, ⟨0, 0, 0, 0, 0, 0, 2, 2, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 2, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 2, 0, -2, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 2, 0, 0, -2, 0⟩, ⟨0, 0, 0, 0, 0, 2, 0, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, 0, 2, 0, 2, 0, 0⟩, ⟨0, 0, 0, 0, 0, 2, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, -1, -1, -1, -1, -1⟩, ⟨0, 0, 0, 0, 1, -1, -1, -1, 1, 1⟩,
  ⟨0, 0, 0, 0, 1, -1, -1, 1, -1, 1⟩, ⟨0, 0, 0, 0, 1, -1, -1, 1, 1, -1⟩,
  ⟨0, 0, 0, 0, 1, -1, 1, -1, -1, 1⟩, ⟨0, 0, 0, 0, 1, -1, 1, -1, 1, -1⟩,
  ⟨0, 0, 0, 0, 1, -1, 1, 1, -1, -1⟩, ⟨0, 0, 0, 0, 1, -1, 1, 1, 1, 1⟩,
  ⟨0, 0, 0, 0, 1, 1, -1, -1, -1, 1⟩, ⟨0, 0, 0, 0, 1, 1, -1, -1, 1, -1⟩,
  ⟨0, 0, 0, 0, 1, 1, -1, 1, -1, -1⟩, ⟨0, 0, 0, 0, 1, 1, -1, 1, 1, 1⟩
]
private def w336_4 : List Vec10 := [
  ⟨0, 0, 0, 0, 1, 1, 1, -1, -1, -1⟩, ⟨0, 0, 0, 0, 1, 1, 1, -1, 1, 1⟩,
  ⟨0, 0, 0, 0, 1, 1, 1, 1, -1, 1⟩, ⟨0, 0, 0, 0, 1, 1, 1, 1, 1, -1⟩,
  ⟨0, 0, 0, 0, 2, -2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, -2, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 0, -2, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 0, -2, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 0, 0, 2, 0⟩, ⟨0, 0, 0, 0, 2, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 2, -2, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 2, 0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0, -2, 0, 0⟩,
  ⟨0, 0, 0, 2, 0, 0, 0, 0, -2, 0⟩, ⟨0, 0, 0, 2, 0, 0, 0, 0, 2, 0⟩,
  ⟨0, 0, 0, 2, 0, 0, 0, 2, 0, 0⟩, ⟨0, 0, 0, 2, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, 2, 0, 2, 0, 0, 0, 0⟩, ⟨0, 0, 0, 2, 2, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 2, -2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 2, 0, -2, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 2, 0, 0, -2, 0, 0, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, -2, 0, 0, 0⟩,
  ⟨0, 0, 2, 0, 0, 0, 0, -2, 0, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 0, -2, 0⟩,
  ⟨0, 0, 2, 0, 0, 0, 0, 0, 2, 0⟩, ⟨0, 0, 2, 0, 0, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 2, 0, 0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 2, 0, 0, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 0, 0, 0⟩, ⟨0, 0, 2, 2, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 2, -2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, -2, 0, 0, 0, 0, 0, 0⟩,
  ⟨0, 2, 0, 0, -2, 0, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, -2, 0, 0, 0, 0⟩,
  ⟨0, 2, 0, 0, 0, 0, -2, 0, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, -2, 0, 0⟩,
  ⟨0, 2, 0, 0, 0, 0, 0, 0, -2, 0⟩, ⟨0, 2, 0, 0, 0, 0, 0, 0, 2, 0⟩,
  ⟨0, 2, 0, 0, 0, 0, 0, 2, 0, 0⟩, ⟨0, 2, 0, 0, 0, 0, 2, 0, 0, 0⟩,
  ⟨0, 2, 0, 0, 0, 2, 0, 0, 0, 0⟩, ⟨0, 2, 0, 0, 2, 0, 0, 0, 0, 0⟩,
  ⟨0, 2, 0, 2, 0, 0, 0, 0, 0, 0⟩, ⟨0, 2, 2, 0, 0, 0, 0, 0, 0, 0⟩
]
private def w336_5 : List Vec10 := [
  ⟨1, -1, -1, -1, -1, -1, -1, 1, 0, 0⟩, ⟨1, -1, -1, -1, -1, -1, 1, -1, 0, 0⟩,
  ⟨1, -1, -1, -1, -1, 1, -1, -1, 0, 0⟩, ⟨1, -1, -1, -1, -1, 1, 1, 1, 0, 0⟩,
  ⟨1, -1, -1, -1, 0, 0, 0, 0, -1, -1⟩, ⟨1, -1, -1, -1, 0, 0, 0, 0, 1, 1⟩,
  ⟨1, -1, -1, -1, 1, -1, -1, -1, 0, 0⟩, ⟨1, -1, -1, -1, 1, -1, 1, 1, 0, 0⟩,
  ⟨1, -1, -1, -1, 1, 1, -1, 1, 0, 0⟩, ⟨1, -1, -1, -1, 1, 1, 1, -1, 0, 0⟩,
  ⟨1, -1, -1, 1, -1, -1, -1, -1, 0, 0⟩, ⟨1, -1, -1, 1, -1, -1, 1, 1, 0, 0⟩,
  ⟨1, -1, -1, 1, -1, 1, -1, 1, 0, 0⟩, ⟨1, -1, -1, 1, -1, 1, 1, -1, 0, 0⟩,
  ⟨1, -1, -1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨1, -1, -1, 1, 0, 0, 0, 0, 1, -1⟩,
  ⟨1, -1, -1, 1, 1, -1, -1, 1, 0, 0⟩, ⟨1, -1, -1, 1, 1, -1, 1, -1, 0, 0⟩,
  ⟨1, -1, -1, 1, 1, 1, -1, -1, 0, 0⟩, ⟨1, -1, -1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨1, -1, 1, -1, -1, -1, -1, -1, 0, 0⟩, ⟨1, -1, 1, -1, -1, -1, 1, 1, 0, 0⟩,
  ⟨1, -1, 1, -1, -1, 1, -1, 1, 0, 0⟩, ⟨1, -1, 1, -1, -1, 1, 1, -1, 0, 0⟩,
  ⟨1, -1, 1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨1, -1, 1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨1, -1, 1, -1, 1, -1, -1, 1, 0, 0⟩, ⟨1, -1, 1, -1, 1, -1, 1, -1, 0, 0⟩,
  ⟨1, -1, 1, -1, 1, 1, -1, -1, 0, 0⟩, ⟨1, -1, 1, -1, 1, 1, 1, 1, 0, 0⟩,
  ⟨1, -1, 1, 1, -1, -1, -1, 1, 0, 0⟩, ⟨1, -1, 1, 1, -1, -1, 1, -1, 0, 0⟩,
  ⟨1, -1, 1, 1, -1, 1, -1, -1, 0, 0⟩, ⟨1, -1, 1, 1, -1, 1, 1, 1, 0, 0⟩,
  ⟨1, -1, 1, 1, 0, 0, 0, 0, -1, -1⟩, ⟨1, -1, 1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨1, -1, 1, 1, 1, -1, -1, -1, 0, 0⟩, ⟨1, -1, 1, 1, 1, -1, 1, 1, 0, 0⟩,
  ⟨1, -1, 1, 1, 1, 1, -1, 1, 0, 0⟩, ⟨1, -1, 1, 1, 1, 1, 1, -1, 0, 0⟩,
  ⟨1, 1, -1, -1, -1, -1, -1, -1, 0, 0⟩, ⟨1, 1, -1, -1, -1, -1, 1, 1, 0, 0⟩,
  ⟨1, 1, -1, -1, -1, 1, -1, 1, 0, 0⟩, ⟨1, 1, -1, -1, -1, 1, 1, -1, 0, 0⟩,
  ⟨1, 1, -1, -1, 0, 0, 0, 0, -1, 1⟩, ⟨1, 1, -1, -1, 0, 0, 0, 0, 1, -1⟩,
  ⟨1, 1, -1, -1, 1, -1, -1, 1, 0, 0⟩, ⟨1, 1, -1, -1, 1, -1, 1, -1, 0, 0⟩
]
private def w336_6 : List Vec10 := [
  ⟨1, 1, -1, -1, 1, 1, -1, -1, 0, 0⟩, ⟨1, 1, -1, -1, 1, 1, 1, 1, 0, 0⟩,
  ⟨1, 1, -1, 1, -1, -1, -1, 1, 0, 0⟩, ⟨1, 1, -1, 1, -1, -1, 1, -1, 0, 0⟩,
  ⟨1, 1, -1, 1, -1, 1, -1, -1, 0, 0⟩, ⟨1, 1, -1, 1, -1, 1, 1, 1, 0, 0⟩,
  ⟨1, 1, -1, 1, 0, 0, 0, 0, -1, -1⟩, ⟨1, 1, -1, 1, 0, 0, 0, 0, 1, 1⟩,
  ⟨1, 1, -1, 1, 1, -1, -1, -1, 0, 0⟩, ⟨1, 1, -1, 1, 1, -1, 1, 1, 0, 0⟩,
  ⟨1, 1, -1, 1, 1, 1, -1, 1, 0, 0⟩, ⟨1, 1, -1, 1, 1, 1, 1, -1, 0, 0⟩,
  ⟨1, 1, 1, -1, -1, -1, -1, 1, 0, 0⟩, ⟨1, 1, 1, -1, -1, -1, 1, -1, 0, 0⟩,
  ⟨1, 1, 1, -1, -1, 1, -1, -1, 0, 0⟩, ⟨1, 1, 1, -1, -1, 1, 1, 1, 0, 0⟩,
  ⟨1, 1, 1, -1, 0, 0, 0, 0, -1, -1⟩, ⟨1, 1, 1, -1, 0, 0, 0, 0, 1, 1⟩,
  ⟨1, 1, 1, -1, 1, -1, -1, -1, 0, 0⟩, ⟨1, 1, 1, -1, 1, -1, 1, 1, 0, 0⟩,
  ⟨1, 1, 1, -1, 1, 1, -1, 1, 0, 0⟩, ⟨1, 1, 1, -1, 1, 1, 1, -1, 0, 0⟩,
  ⟨1, 1, 1, 1, -1, -1, -1, -1, 0, 0⟩, ⟨1, 1, 1, 1, -1, -1, 1, 1, 0, 0⟩,
  ⟨1, 1, 1, 1, -1, 1, -1, 1, 0, 0⟩, ⟨1, 1, 1, 1, -1, 1, 1, -1, 0, 0⟩,
  ⟨1, 1, 1, 1, 0, 0, 0, 0, -1, 1⟩, ⟨1, 1, 1, 1, 0, 0, 0, 0, 1, -1⟩,
  ⟨1, 1, 1, 1, 1, -1, -1, 1, 0, 0⟩, ⟨1, 1, 1, 1, 1, -1, 1, -1, 0, 0⟩,
  ⟨1, 1, 1, 1, 1, 1, -1, -1, 0, 0⟩, ⟨1, 1, 1, 1, 1, 1, 1, 1, 0, 0⟩,
  ⟨2, -2, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨2, 0, -2, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 0, 0, -2, 0, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, -2, 0, 0, 0, 0, 0⟩,
  ⟨2, 0, 0, 0, 0, -2, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, -2, 0, 0, 0⟩,
  ⟨2, 0, 0, 0, 0, 0, 0, -2, 0, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 0, -2, 0⟩,
  ⟨2, 0, 0, 0, 0, 0, 0, 0, 2, 0⟩, ⟨2, 0, 0, 0, 0, 0, 0, 2, 0, 0⟩,
  ⟨2, 0, 0, 0, 0, 0, 2, 0, 0, 0⟩, ⟨2, 0, 0, 0, 0, 2, 0, 0, 0, 0⟩,
  ⟨2, 0, 0, 0, 2, 0, 0, 0, 0, 0⟩, ⟨2, 0, 0, 2, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 0, 2, 0, 0, 0, 0, 0, 0, 0⟩, ⟨2, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩
]

/-- Complete sorted list of all 336 minimal vectors of $L_{336} \cong 2 \Lambda_{10}$. -/
def witness336Sorted : List Vec10 :=
  w336_0 ++ (w336_1 ++ (w336_2 ++ (w336_3 ++ (w336_4 ++ (w336_5 ++ w336_6)))))

private def toList10 (v : Vec10) : List Int :=
  [v.x0, v.x1, v.x2, v.x3, v.x4, v.x5, v.x6, v.x7, v.a, v.b]

private def listLt : List Int → List Int → Bool
  | [], _ => false
  | _, [] => false
  | x :: xs, y :: ys =>
    match zEq x y with
    | true => listLt xs ys
    | false => zLt x y

private theorem listLt_irrefl (xs : List Int) : listLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold listLt
    have hbeq : zEq x x = true := (zEq_eq_true x x).mpr rfl
    rw [hbeq]
    exact ih

private theorem listLt_trans (xs ys zs : List Int)
    (h1 : listLt xs ys = true) (h2 : listLt ys zs = true) : listLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil => cases h1
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs =>
        unfold listLt at h1 h2 ⊢
        cases hxy : zEq x y with
        | false =>
          rw [hxy] at h1
          have hxlt : x < y := (zLt_eq_true x y).mp h1
          cases hyz : zEq y z with
          | false =>
            rw [hyz] at h2
            have hylt : y < z := (zLt_eq_true y z).mp h2
            have hne : zEq x z = false := by
              cases hxz : zEq x z with
              | false => rfl
              | true => have := (zEq_eq_true x z).mp hxz; omega
            rw [hne]
            exact (zLt_eq_true x z).mpr (by omega)
          | true =>
            rw [hyz] at h2
            have hyz_eq : y = z := (zEq_eq_true y z).mp hyz
            subst hyz_eq
            rw [hxy]
            exact (zLt_eq_true x y).mpr hxlt
        | true =>
          rw [hxy] at h1
          have hxy_eq : x = y := (zEq_eq_true x y).mp hxy
          subst hxy_eq
          cases hyz : zEq x z with
          | false => rw [hyz] at h2; exact h2
          | true => rw [hyz] at h2; exact ih ys zs h1 h2

private def vec10Lt (u v : Vec10) : Bool := listLt (toList10 u) (toList10 v)

private theorem vec10Lt_irrefl (u : Vec10) : vec10Lt u u = false :=
  listLt_irrefl (toList10 u)

private theorem vec10Lt_trans (u v w : Vec10)
    (h1 : vec10Lt u v = true) (h2 : vec10Lt v w = true) : vec10Lt u w = true :=
  listLt_trans (toList10 u) (toList10 v) (toList10 w) h1 h2

private def strictSorted : List Vec10 → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => vec10Lt x y && strictSorted (y :: rest)

private theorem strictSorted_head_lt_all (x : Vec10) (xs : List Vec10)
    (h : strictSorted (x :: xs) = true) : ∀ y ∈ xs, vec10Lt x y = true := by
  induction xs generalizing x with
  | nil => intro y hy; cases hy
  | cons z zs ih =>
    intro y hy
    unfold strictSorted at h
    have hxz : vec10Lt x z = true := by cases h1 : vec10Lt x z <;> simp_all
    have hrest : strictSorted (z :: zs) = true := by cases h2 : strictSorted (z :: zs) <;> simp_all
    cases hy with
    | head => exact hxz
    | tail _ hmem => exact vec10Lt_trans x z y hxz (ih z hrest y hmem)

private theorem strictSorted_nodup (xs : List Vec10) (h : strictSorted xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    have hlt := strictSorted_head_lt_all x rest h
    have hrest : strictSorted rest = true := by
      cases rest with
      | nil => rfl
      | cons z zs =>
        unfold strictSorted at h
        cases h2 : strictSorted (z :: zs) <;> simp_all
    refine List.nodup_cons.mpr ⟨?_, ih hrest⟩
    intro hmem
    have hxx := hlt x hmem
    rw [vec10Lt_irrefl] at hxx
    cases hxx

private def lastLtHead : List Vec10 → List Vec10 → Bool
  | [], _ => true
  | _, [] => true
  | [x], y :: _ => vec10Lt x y
  | _ :: xs, ys => lastLtHead xs ys

private theorem strictSorted_append (xs ys : List Vec10)
    (hx : strictSorted xs = true) (hy : strictSorted ys = true)
    (hlink : lastLtHead xs ys = true) : strictSorted (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
        simp only [List.cons_append, List.nil_append, strictSorted]
        unfold lastLtHead at hlink
        rw [hlink, hy]; rfl
    | cons x2 rest2 =>
      cases ys with
      | nil => simp only [List.append_nil]; exact hx
      | cons y ys' =>
        simp only [List.cons_append, strictSorted] at hx ⊢
        have h1 : vec10Lt x x2 = true := by cases h : vec10Lt x x2 <;> simp_all
        have h2 : strictSorted (x2 :: rest2) = true := by cases h : strictSorted (x2 :: rest2) <;> simp_all
        have hlink' : lastLtHead (x2 :: rest2) (y :: ys') = true := hlink
        have hrec := ih h2 hlink'
        rw [h1, ← List.cons_append, hrec]; rfl

private def inE8Bool (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Bool :=
  let p := x0 % 2
  zEq (x1 % 2) p && zEq (x2 % 2) p && zEq (x3 % 2) p &&
  zEq (x4 % 2) p && zEq (x5 % 2) p && zEq (x6 % 2) p &&
  zEq (x7 % 2) p && zEq ((x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) % 4) 0

private theorem inE8Bool_sound (x0 x1 x2 x3 x4 x5 x6 x7 : Int)
    (h : inE8Bool x0 x1 x2 x3 x4 x5 x6 x7 = true) : inE8 x0 x1 x2 x3 x4 x5 x6 x7 := by
  unfold inE8Bool at h
  simp only [Bool.and_eq_true, zEq_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private def checkElemBool (v : Vec10) : Bool :=
  let m1 := (v.a + v.b) / 2
  let r1 := m1 % 2
  let r2 := v.b % 2
  zEq ((v.a - v.b) % 2) 0 && zEq (gram10 v v) 8 &&
  ((zEq r1 0 && zEq r2 0 && inE8Bool v.x0 v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7) ||
   (zEq r1 1 && zEq r2 0 && inE8Bool (v.x0 - 2) v.x1 v.x2 v.x3 v.x4 v.x5 v.x6 v.x7) ||
   (zEq r1 0 && zEq r2 1 && inE8Bool (v.x0 - 1) (v.x1 - 1) (v.x2 - 1) (v.x3 - 1) v.x4 v.x5 v.x6 v.x7) ||
   (zEq r1 1 && zEq r2 1 && inE8Bool (v.x0 + 1) (v.x1 - 1) (v.x2 - 1) (v.x3 - 1) v.x4 v.x5 v.x6 v.x7))

private theorem checkElemBool_sound (v : Vec10) (h : checkElemBool v = true) :
    inL336 v ∧ gram10 v v = 8 := by
  unfold checkElemBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, zEq_eq_true] at h
  rcases h with ⟨⟨hab, hnorm⟩, hcos⟩
  refine ⟨⟨hab, ?_⟩, hnorm⟩
  rcases hcos with (((⟨⟨h1, h2⟩, he⟩ | ⟨⟨h1, h2⟩, he⟩) | ⟨⟨h1, h2⟩, he⟩) | ⟨⟨h1, h2⟩, he⟩)
  · left; exact ⟨h1, h2, inE8Bool_sound _ _ _ _ _ _ _ _ he⟩
  · right; left; exact ⟨h1, h2, inE8Bool_sound _ _ _ _ _ _ _ _ he⟩
  · right; right; left; exact ⟨h1, h2, inE8Bool_sound _ _ _ _ _ _ _ _ he⟩
  · right; right; right; exact ⟨h1, h2, inE8Bool_sound _ _ _ _ _ _ _ _ he⟩

private theorem chunk0_ok : w336_0.length = 48 ∧ strictSorted w336_0 = true ∧ w336_0.all checkElemBool = true := ⟨rfl, rfl, rfl⟩
private theorem chunk1_ok : w336_1.length = 48 ∧ strictSorted w336_1 = true ∧ w336_1.all checkElemBool = true := ⟨rfl, rfl, rfl⟩
private theorem chunk2_ok : w336_2.length = 48 ∧ strictSorted w336_2 = true ∧ w336_2.all checkElemBool = true := ⟨rfl, rfl, rfl⟩
private theorem chunk3_ok : w336_3.length = 48 ∧ strictSorted w336_3 = true ∧ w336_3.all checkElemBool = true := ⟨rfl, rfl, rfl⟩
private theorem chunk4_ok : w336_4.length = 48 ∧ strictSorted w336_4 = true ∧ w336_4.all checkElemBool = true := ⟨rfl, rfl, rfl⟩
private theorem chunk5_ok : w336_5.length = 48 ∧ strictSorted w336_5 = true ∧ w336_5.all checkElemBool = true := ⟨rfl, rfl, rfl⟩
private theorem chunk6_ok : w336_6.length = 48 ∧ strictSorted w336_6 = true ∧ w336_6.all checkElemBool = true := ⟨rfl, rfl, rfl⟩

private theorem chunk_links_ok :
    lastLtHead w336_0 (w336_1 ++ (w336_2 ++ (w336_3 ++ (w336_4 ++ (w336_5 ++ w336_6))))) = true ∧
    lastLtHead w336_1 (w336_2 ++ (w336_3 ++ (w336_4 ++ (w336_5 ++ w336_6)))) = true ∧
    lastLtHead w336_2 (w336_3 ++ (w336_4 ++ (w336_5 ++ w336_6))) = true ∧
    lastLtHead w336_3 (w336_4 ++ (w336_5 ++ w336_6)) = true ∧
    lastLtHead w336_4 (w336_5 ++ w336_6) = true ∧
    lastLtHead w336_5 w336_6 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem all_append_ok (xs ys : List Vec10) (f : Vec10 → Bool)
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  simp only [List.all_append, hx, hy]; rfl

/-- **Unconditional 10D Lattice Kissing Lower Bound ($\kappa^*(B^{10}) \ge 336$):**
    The explicit sorted witness `witness336Sorted` has 336 pairwise distinct vectors,
    all belonging to the full-rank integral lattice $L_{336} \cong 2 \Lambda_{10}$ with
    squared norm 8, and every distinct pair automatically satisfies $2 \langle u, v \rangle \le 8$. -/
theorem lambda10_kissing_lower_bound_336 :
    witness336Sorted.length = 336 ∧
    witness336Sorted.Nodup ∧
    (∀ v ∈ witness336Sorted, inL336 v ∧ gram10 v v = 8) ∧
    (∀ u ∈ witness336Sorted, ∀ v ∈ witness336Sorted, u ≠ v → 2 * gram10 u v ≤ 8) := by
  rcases chunk0_ok with ⟨l0, s0, a0⟩
  rcases chunk1_ok with ⟨l1, s1, a1⟩
  rcases chunk2_ok with ⟨l2, s2, a2⟩
  rcases chunk3_ok with ⟨l3, s3, a3⟩
  rcases chunk4_ok with ⟨l4, s4, a4⟩
  rcases chunk5_ok with ⟨l5, s5, a5⟩
  rcases chunk6_ok with ⟨l6, s6, a6⟩
  rcases chunk_links_ok with ⟨k0, k1, k2, k3, k4, k5⟩
  have hlen : witness336Sorted.length = 336 := by
    unfold witness336Sorted
    simp only [List.length_append, l0, l1, l2, l3, l4, l5, l6]
  have hsort : strictSorted witness336Sorted = true := by
    unfold witness336Sorted
    exact strictSorted_append _ _ s0
      (strictSorted_append _ _ s1
        (strictSorted_append _ _ s2
          (strictSorted_append _ _ s3
            (strictSorted_append _ _ s4
              (strictSorted_append _ _ s5 s6 k5) k4) k3) k2) k1) k0
  have hall : witness336Sorted.all checkElemBool = true := by
    unfold witness336Sorted
    exact all_append_ok _ _ _ a0
      (all_append_ok _ _ _ a1
        (all_append_ok _ _ _ a2
          (all_append_ok _ _ _ a3
            (all_append_ok _ _ _ a4
              (all_append_ok _ _ _ a5 a6)))))
  have hnodup : witness336Sorted.Nodup := strictSorted_nodup witness336Sorted hsort
  have hmem : ∀ v ∈ witness336Sorted, inL336 v ∧ gram10 v v = 8 := by
    intro v hv
    exact checkElemBool_sound v (List.all_eq_true.mp hall v hv)
  refine ⟨hlen, hnodup, hmem, ?_⟩
  intro u hu v hv hne
  rcases hmem u hu with ⟨huL, hun⟩
  rcases hmem v hv with ⟨hvL, hvn⟩
  exact L336_distinct_minimal_angle u v huL hvL hun hvn hne

/-! ## Part 5: Cross-Dimension Transfer & Universal Obstruction Atlas -/

/-- Homogeneous numerator of $P_2^{(d)}(p/q) = (d p^2 - q^2)/((d - 1) q^2)$. -/
def P2_num (d p q : Int) : Int := d * (p * p) - q * q

/-- Parametric degree-4 even antipodal Delsarte polynomial for $3 \le d \le 9$
    (classical Levenshtein/Delsarte degree-4 bound):
    with $c_2(d) = \frac{(d-1)(d+2)(20-d)}{(10-d)(d+4)} > 0$ and
    $c_4(d) = \frac{4d(d^2-1)}{(10-d)(d+4)} > 0$, cleared by $(10 - d)(d + 4) q^4$:
    $1 + c_2 P_2^{(d)}(t) + c_4 P_4^{(d)}(t) = \frac{4d(d+2)}{10-d} t^2 (t^2 - 1/4) \le 0$
    on $[-1/2, 1/2]$, and $f_d(1) = \frac{3d(d+2)}{10-d}$. -/
theorem deg4_antipodal_parametric_d3_to_9 (d p q : Int) (hdlo : 3 ≤ d) (hdhi : d ≤ 9) :
    let D := (10 - d) * (d + 4)
    let c2_num := (d - 1) * (d + 2) * (20 - d)
    let c4_num := 4 * d * (d * d - 1)
    0 < D ∧ 0 < c2_num ∧ 0 < c4_num ∧
    -- Exact factorization of cleared f_d(p/q) = D*q^4 + c2_num*q^2*(d*p^2-q^2)/(d-1) + c4_num*P4_num/(d^2-1)
    -- Using cancelled denominators: c2/(d-1) = (d+2)(20-d)/D and c4/(d^2-1) = 4d/D:
    D * (q * q * q * q) + (d + 2) * (20 - d) * P2_num d p q * (q * q) + 4 * d * P4_num d p q =
      d * (d + 2) * (d + 4) * (p * p) * (4 * (p * p) - q * q) ∧
    -- Exact nonpositivity on [-1/2, 1/2] (i.e. 4*p^2 <= q^2):
    (4 * (p * p) ≤ q * q →
      D * (q * q * q * q) + (d + 2) * (20 - d) * P2_num d p q * (q * q) + 4 * d * P4_num d p q ≤ 0) ∧
    -- Exact value at t = 1: D + c2_num + c4_num = 3 * d * (d + 2) * (d + 4) -> f_d(1) = 3d(d+2)/(10-d)
    D + c2_num + c4_num = 3 * d * (d + 2) * (d + 4) := by
  dsimp only
  have hD : 0 < (10 - d) * (d + 4) := mul_pos_of_pos (by omega) (by omega)
  have hc2 : 0 < (d - 1) * (d + 2) * (20 - d) :=
    mul_pos_of_pos (mul_pos_of_pos (by omega) (by omega)) (by omega)
  have hc4 : 0 < 4 * d * (d * d - 1) := by
    have hdd : 0 < d * d - 1 := by
      have : 9 ≤ d * d := Int.mul_le_mul hdlo hdlo (by omega) (by omega)
      omega
    exact mul_pos_of_pos (by omega) hdd
  have hfact : (10 - d) * (d + 4) * (q * q * q * q) +
      (d + 2) * (20 - d) * P2_num d p q * (q * q) + 4 * d * P4_num d p q =
      d * (d + 2) * (d + 4) * (p * p) * (4 * (p * p) - q * q) := by
    unfold P2_num P4_num
    exact zexpr_eq [d, p, q]
      ((10 - zv0) * (zv0 + 4) * (zv2 * zv2 * zv2 * zv2)
       + (zv0 + 2) * (20 - zv0) * (zv0 * (zv1 * zv1) - zv2 * zv2) * (zv2 * zv2)
       + 4 * zv0 * ((zv0 + 2) * (zv0 + 4) * (zv1 * zv1 * zv1 * zv1) - 6 * (zv0 + 2) * (zv1 * zv1) * (zv2 * zv2) + 3 * (zv2 * zv2 * zv2 * zv2)))
      (zv0 * (zv0 + 2) * (zv0 + 4) * (zv1 * zv1) * (4 * (zv1 * zv1) - zv2 * zv2)) rfl
  have hf1 : (10 - d) * (d + 4) + (d - 1) * (d + 2) * (20 - d) + 4 * d * (d * d - 1) =
      3 * d * (d + 2) * (d + 4) := by
    exact zexpr_eq [d]
      ((10 - zv0) * (zv0 + 4) + (zv0 - 1) * (zv0 + 2) * (20 - zv0) + 4 * zv0 * (zv0 * zv0 - 1))
      (3 * zv0 * (zv0 + 2) * (zv0 + 4)) rfl
  refine ⟨hD, hc2, hc4, hfact, ?_, hf1⟩
  intro hle
  rw [hfact]
  have hcoef : 0 ≤ d * (d + 2) * (d + 4) * (p * p) :=
    mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega)) (sq_nonneg p)
  have hneg : 0 ≤ -(4 * (p * p) - q * q) := by omega
  have hm := mul_nonneg_of_nonneg hcoef hneg
  rw [Int.mul_neg] at hm
  omega

/-- **Universal 2-Point Farkas Obstruction for ALL $d \ge 10$ (Degree-4 Even Antipodal LP):**
    With positive weights $w_0 = d - 4 > 0$ at $t = 0$ and $w_{1/2} = 4 > 0$ at $t = 1/2$,
    for EVERY $d \ge 10$ and EVERY nonnegative rational coefficients $c_2 = a_2/D \ge 0$,
    $c_4 = a_4/D \ge 0$ ($D > 0$), the weighted combination $w_0 f(0) + w_{1/2} f(1/2) > 0$.
    Hence NO degree-4 even polynomial $1 + c_2 P_2^{(d)} + c_4 P_4^{(d)}$ with $c_2, c_4 \ge 0$
    can be nonpositive on $[-1/2, 1/2]$ in any dimension $d \ge 10$. -/
theorem deg4_farkas_obstruction_all_d_ge_10 (d : Int) (hd : 10 ≤ d)
    (a2 a4 D : Int) (hD : 0 < D) (_ha2 : 0 ≤ a2) (ha4 : 0 ≤ a4) :
    let w0 := d - 4
    let wH := (4 : Int)
    -- Denominator-cleared (× 16 * (d^2 - 1) * D) values of f(0) and f(1/2):
    let f0 := 16 * (d * d - 1) * D - 16 * (d + 1) * a2 + 48 * a4
    let fH := 16 * (d * d - 1) * D + 4 * (d + 1) * (d - 4) * a2 + (d * d - 18 * d + 8) * a4
    0 < w0 ∧ 0 < wH ∧
    w0 * f0 + wH * fH = 16 * d * (d * d - 1) * D + 4 * (d - 10) * (d + 4) * a4 ∧
    0 < w0 * f0 + wH * fH := by
  dsimp only
  have hid : (d - 4) * (16 * (d * d - 1) * D - 16 * (d + 1) * a2 + 48 * a4) +
      4 * (16 * (d * d - 1) * D + 4 * (d + 1) * (d - 4) * a2 + (d * d - 18 * d + 8) * a4) =
      16 * d * (d * d - 1) * D + 4 * (d - 10) * (d + 4) * a4 := by
    exact zexpr_eq [d, a2, a4, D]
      ((zv0 - 4) * (16 * (zv0 * zv0 - 1) * zv3 - 16 * (zv0 + 1) * zv1 + 48 * zv2)
       + 4 * (16 * (zv0 * zv0 - 1) * zv3 + 4 * (zv0 + 1) * (zv0 - 4) * zv1 + (zv0 * zv0 - 18 * zv0 + 8) * zv2))
      (16 * zv0 * (zv0 * zv0 - 1) * zv3 + 4 * (zv0 - 10) * (zv0 + 4) * zv2) rfl
  have hdd : 0 < d * d - 1 := by
    have : 100 ≤ d * d := Int.mul_le_mul hd hd (by omega) (by omega)
    omega
  have ht1 : 0 < 16 * d * (d * d - 1) * D :=
    mul_pos_of_pos (mul_pos_of_pos (by omega) hdd) hD
  have ht2 : 0 ≤ 4 * (d - 10) * (d + 4) * a4 :=
    mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) ha4
  refine ⟨by omega, by decide, hid, by omega⟩

/-- **Second Sharp Obstruction Wall at $d \ge 18$ (`P_4^{(d)}(1/2)` Reflection & Sign Flip):**
    $16 (d^2 - 1) P_4^{(d)}(1/2) = d^2 - 18 d + 8 = (d - 9)^2 - 73$ (symmetric around $d = 9$),
    strictly negative at $d = 17$ ($-9 / (16 \cdot 288) = -1/512$), and strictly positive for
    ALL $d \ge 18$ (alongside $P_4^{(d)}(0) = 3/(d^2 - 1) > 0$), destroying negative $\mu = 2$
    coset compensation. -/
theorem P4_half_reflection_and_wall_d_ge_18 (d : Int) :
    P4_num d 1 2 = d * d - 18 * d + 8 ∧
    d * d - 18 * d + 8 = (d - 9) * (d - 9) - 73 ∧
    P4_num 17 1 2 = -9 ∧
    P4_num 18 1 2 = 8 ∧
    (18 ≤ d → 0 < P4_num d 1 2 ∧ 0 < P4_num d 0 1) := by
  have h1 : P4_num d 1 2 = d * d - 18 * d + 8 := by
    unfold P4_num
    exact zexpr_eq [d]
      ((zv0 + 2) * (zv0 + 4) * (1 * 1 * 1 * 1) - 6 * (zv0 + 2) * (1 * 1) * (2 * 2) + 3 * (2 * 2 * 2 * 2))
      (zv0 * zv0 - 18 * zv0 + 8) rfl
  have h2 : d * d - 18 * d + 8 = (d - 9) * (d - 9) - 73 := by
    exact zexpr_eq [d] (zv0 * zv0 - 18 * zv0 + 8) ((zv0 - 9) * (zv0 - 9) - 73) rfl
  refine ⟨h1, h2, by decide, by decide, ?_⟩
  intro hd
  rw [h1, h2]
  have h9 : 9 ≤ d - 9 := by omega
  have hsq : 81 ≤ (d - 9) * (d - 9) := Int.mul_le_mul h9 h9 (by omega) (by omega)
  refine ⟨by omega, ?_⟩
  unfold P4_num
  simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.zero_add]
  decide

/-- Numerator of $P_6^{(d)}(u)$ as a cubic in $u = t^2 = p/q$:
    $(d - 1)(d + 1)(d + 3) q^3 P_6^{(d)}(p/q) = (d+4)(d+6)(d+8) p^3 - 15(d+4)(d+6) p^2 q + 45(d+4) p q^2 - 15 q^3$. -/
def P6u_num (d p q : Int) : Int :=
  (d + 4) * (d + 6) * (d + 8) * (p * p * p)
  - 15 * (d + 4) * (d + 6) * (p * p) * q
  + 45 * (d + 4) * p * (q * q)
  - 15 * (q * q * q)

/-- **Universal 2-Point Farkas Obstruction for ALL $d \ge 18$ (Degree-6 Even Antipodal LP):**
    At $u_1(d) = \frac{d - 10}{(d - 4)(d + 2)} \in (0, 1/4)$ and $u_2 = 1/4$ with positive weights
    $w_1(d) = (d - 4)^2 (d + 2) > 0$ and $w_2(d) = 32 (d - 1) > 0$, we have identically:
    - $\langle w, P_2^{(d)} \rangle = 0$,
    - $\langle w, P_4^{(d)} \rangle = 0$,
    - $\langle w, P_6^{(d)} \rangle \propto (d + 6)(d + 8)(d^2 - 6d + 32)(d^2 - 18d + 8) > 0$ for ALL $d \ge 18$!
    Crucially, the exact same quadratic factor $(d^2 - 18d + 8)$ governs BOTH the $P_4^{(d)}(1/2)$
    sign-flip wall and the universal degree-6 even antipodal Farkas infeasibility wall at $d \ge 18$. -/
theorem deg6_farkas_obstruction_all_d_ge_18 (d : Int) (hd : 18 ≤ d)
    (a2 a4 a6 D : Int) (hD : 0 < D) (_ha2 : 0 ≤ a2) (_ha4 : 0 ≤ a4) (ha6 : 0 ≤ a6) :
    let u1_p := d - 10
    let u1_q := (d - 4) * (d + 2)
    let w1 := (d - 4) * (d - 4) * (d + 2)
    let w2 := 32 * (d - 1)
    -- u1(d) lies strictly in (0, 1/4):
    0 < u1_p ∧ 4 * u1_p < u1_q ∧ 0 < w1 ∧ 0 < w2 ∧
    -- Exact vanishing of <w, P_2> and <w, P_4>:
    w1 * (4 * (d * u1_p - u1_q)) + w2 * (u1_q * (d - 4)) = 0 ∧
    w1 * (16 * ((d + 2) * (d + 4) * (u1_p * u1_p) - 6 * (d + 2) * u1_p * u1_q + 3 * (u1_q * u1_q)))
      + w2 * ((u1_q * u1_q) * (d * d - 18 * d + 8)) = 0 ∧
    -- Exact factorization of <w, P_6> showing the shared (d^2 - 18*d + 8) wall factor:
    w1 * (64 * P6u_num d u1_p u1_q) + w2 * ((u1_q * u1_q * u1_q) * P6u_num d 1 4) =
      32 * (d - 1) * (d - 4) * (d - 4) * (d + 2) * (d + 6) * (d + 8) *
      (d * d - 6 * d + 32) * (d * d - 18 * d + 8) ∧
    -- Consequently w1*f(u1) + w2*f(1/4) > 0 for every nonnegative (a2, a4, a6) / D:
    0 < (w1 + w2) * 64 * (d - 1) * (d + 1) * (d + 3) * (u1_q * u1_q * u1_q) * D
        + (w1 * (64 * P6u_num d u1_p u1_q) + w2 * ((u1_q * u1_q * u1_q) * P6u_num d 1 4)) * a6 := by
  dsimp only
  have hu1_pos : 0 < d - 10 := by omega
  have hquad_pos : 0 < d * d - 6 * d + 32 := by
    have h1 : d * d - 6 * d + 32 = (d - 3) * (d - 3) + 23 := by
      exact zexpr_eq [d] (zv0 * zv0 - 6 * zv0 + 32) ((zv0 - 3) * (zv0 - 3) + 23) rfl
    have hsq := sq_nonneg (d - 3)
    omega
  have hu1_lt : 4 * (d - 10) < (d - 4) * (d + 2) := by
    have h1 : (d - 4) * (d + 2) - 4 * (d - 10) = d * d - 6 * d + 32 := by
      exact zexpr_eq [d] ((zv0 - 4) * (zv0 + 2) - 4 * (zv0 - 10)) (zv0 * zv0 - 6 * zv0 + 32) rfl
    omega
  have hw1 : 0 < (d - 4) * (d - 4) * (d + 2) :=
    mul_pos_of_pos (mul_pos_of_pos (by omega) (by omega)) (by omega)
  have hw2 : 0 < 32 * (d - 1) := by omega
  have hp2_zero : (d - 4) * (d - 4) * (d + 2) * (4 * (d * (d - 10) - (d - 4) * (d + 2)))
      + 32 * (d - 1) * ((d - 4) * (d + 2) * (d - 4)) = 0 := by
    exact zexpr_eq [d]
      ((zv0 - 4) * (zv0 - 4) * (zv0 + 2) * (4 * (zv0 * (zv0 - 10) - (zv0 - 4) * (zv0 + 2)))
       + 32 * (zv0 - 1) * ((zv0 - 4) * (zv0 + 2) * (zv0 - 4))) 0 rfl
  have hp4_zero : (d - 4) * (d - 4) * (d + 2) *
      (16 * ((d + 2) * (d + 4) * ((d - 10) * (d - 10))
             - 6 * (d + 2) * (d - 10) * ((d - 4) * (d + 2))
             + 3 * (((d - 4) * (d + 2)) * ((d - 4) * (d + 2)))))
      + 32 * (d - 1) * ((((d - 4) * (d + 2)) * ((d - 4) * (d + 2))) * (d * d - 18 * d + 8)) = 0 := by
    exact zexpr_eq [d]
      ((zv0 - 4) * (zv0 - 4) * (zv0 + 2) *
        (16 * ((zv0 + 2) * (zv0 + 4) * ((zv0 - 10) * (zv0 - 10)) - 6 * (zv0 + 2) * (zv0 - 10) * ((zv0 - 4) * (zv0 + 2)) + 3 * (((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2)))))
       + 32 * (zv0 - 1) * ((((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2))) * (zv0 * zv0 - 18 * zv0 + 8))) 0 rfl
  have hp6_eq : (d - 4) * (d - 4) * (d + 2) * (64 * P6u_num d (d - 10) ((d - 4) * (d + 2)))
      + 32 * (d - 1) * (((d - 4) * (d + 2)) * ((d - 4) * (d + 2)) * ((d - 4) * (d + 2)) * P6u_num d 1 4) =
      32 * (d - 1) * (d - 4) * (d - 4) * (d + 2) * (d + 6) * (d + 8) *
      (d * d - 6 * d + 32) * (d * d - 18 * d + 8) := by
    unfold P6u_num
    exact zexpr_eq [d]
      ((zv0 - 4) * (zv0 - 4) * (zv0 + 2) *
        (64 * ((zv0 + 4) * (zv0 + 6) * (zv0 + 8) * ((zv0 - 10) * (zv0 - 10) * (zv0 - 10))
               - 15 * (zv0 + 4) * (zv0 + 6) * ((zv0 - 10) * (zv0 - 10)) * ((zv0 - 4) * (zv0 + 2))
               + 45 * (zv0 + 4) * (zv0 - 10) * (((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2))) - 15 * (((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2)))))
       + 32 * (zv0 - 1) * (((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2)) * ((zv0 - 4) * (zv0 + 2)) *
         ((zv0 + 4) * (zv0 + 6) * (zv0 + 8) * (1 * 1 * 1)
          - 15 * (zv0 + 4) * (zv0 + 6) * (1 * 1) * 4
          + 45 * (zv0 + 4) * 1 * (4 * 4) - 15 * (4 * 4 * 4))))
      (32 * (zv0 - 1) * (zv0 - 4) * (zv0 - 4) * (zv0 + 2) * (zv0 + 6) * (zv0 + 8) *
        (zv0 * zv0 - 6 * zv0 + 32) * (zv0 * zv0 - 18 * zv0 + 8)) rfl
  refine ⟨hu1_pos, hu1_lt, hw1, hw2, hp2_zero, hp4_zero, hp6_eq, ?_⟩
  rw [hp6_eq]
  have huq_pos : 0 < (d - 4) * (d + 2) := mul_pos_of_pos (by omega) (by omega)
  have ht1 : 0 < ((d - 4) * (d - 4) * (d + 2) + 32 * (d - 1)) * 64 * (d - 1) * (d + 1) * (d + 3) *
      (((d - 4) * (d + 2)) * ((d - 4) * (d + 2)) * ((d - 4) * (d + 2))) * D := by
    have p1 : 0 < ((d - 4) * (d - 4) * (d + 2) + 32 * (d - 1)) * 64 := by omega
    have p3 : 0 < ((d - 4) * (d + 2)) * ((d - 4) * (d + 2)) * ((d - 4) * (d + 2)) :=
      mul_pos_of_pos (mul_pos_of_pos huq_pos huq_pos) huq_pos
    exact mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos (mul_pos_of_pos p1 (by omega)) (by omega)) (by omega)) p3) hD
  have hwall : 0 < d * d - 18 * d + 8 := by
    have hw := (P4_half_reflection_and_wall_d_ge_18 d).2.2.2.2 hd
    rw [(P4_half_reflection_and_wall_d_ge_18 d).1] at hw
    exact hw.1
  have hp6_pos : 0 < 32 * (d - 1) * (d - 4) * (d - 4) * (d + 2) * (d + 6) * (d + 8) *
      (d * d - 6 * d + 32) * (d * d - 18 * d + 8) :=
    mul_pos_of_pos
      (mul_pos_of_pos
        (mul_pos_of_pos
          (mul_pos_of_pos
            (mul_pos_of_pos
              (mul_pos_of_pos
                (mul_pos_of_pos (by omega) (by omega))
                (by omega))
              (by omega))
            (by omega))
          (by omega))
        hquad_pos)
      hwall
  have ht2 : 0 ≤ 32 * (d - 1) * (d - 4) * (d - 4) * (d + 2) * (d + 6) * (d + 8) *
      (d * d - 6 * d + 32) * (d * d - 18 * d + 8) * a6 :=
    mul_nonneg_of_nonneg (by omega) ha6
  omega

end LatticeKissing10D
