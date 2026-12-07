/-
SPDX-License-Identifier: Apache-2.0
Ground0PCWSCFunctor: Exact-operator braid Para(Optic) x PolyTr x PC-WSC-Seq in Pure-Init
Lean 4.36.0 ([] axioms, zero Mathlib).

Models an L-layer sequential weight-space compiler as an iterated ParaLens / OrgTr
chain with exact-Q per-layer residual drift e_l and Lipschitz gain K_l, proves the
exact functorial drift-propagation inequality, and proves constructively the
Obstruction Duality Theorem (universal fraction-free integer nullspace existence
whenever N_cal < K yielding arbitrary cal-invisible eval drift vs full-rank span
forcing zero hidden eval drift).
-/

import Ground0ParaOptic
import Ground0PolyTr

namespace Ground0PCWSCFunctor

open Ground0ParaOptic
open Ground0PolyTr

/-! ## Section 1: Exact Non-Negative Rationals `QNonNeg` (Ordered Semiring, `[]` Axioms) -/

/-- Exact non-negative rational `num / den` with positive denominator `den > 0`. -/
structure QNonNeg where
  num : Nat
  den : Nat
  hden : 0 < den

def qnnZero : QNonNeg := { num := 0, den := 1, hden := Nat.zero_lt_succ 0 }
def qnnOne : QNonNeg := { num := 1, den := 1, hden := Nat.zero_lt_succ 0 }

def qnnEq (a b : QNonNeg) : Prop := a.num * b.den = b.num * a.den

def qnnLe (a b : QNonNeg) : Prop := a.num * b.den ≤ b.num * a.den

def qnnAdd (a b : QNonNeg) : QNonNeg :=
  { num := a.num * b.den + b.num * a.den
    den := a.den * b.den
    hden := Nat.mul_pos a.hden b.hden }

def qnnMul (a b : QNonNeg) : QNonNeg :=
  { num := a.num * b.num
    den := a.den * b.den
    hden := Nat.mul_pos a.hden b.hden }

def qnnPow (a : QNonNeg) : Nat → QNonNeg
  | 0 => qnnOne
  | n + 1 => qnnMul a (qnnPow a n)

def qnnGeoSum (k : QNonNeg) : Nat → QNonNeg
  | 0 => qnnZero
  | n + 1 => qnnAdd (qnnPow k n) (qnnGeoSum k n)

theorem nat_le_of_mul_le_mul_pos_right {a b c : Nat} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  cases nat_lt_or_ge b a with
  | inr hle => exact hle
  | inl hlt =>
      have hgt : b * c < a * c := Nat.mul_lt_mul_of_pos_right hlt hc
      exact False.elim (Nat.not_lt_of_ge h hgt)

theorem nat_mul4_mid_swap (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [nat_mul_assoc a b (c * d), ← nat_mul_assoc b c d, Nat.mul_comm b c,
      nat_mul_assoc c b d, ← nat_mul_assoc a c (b * d)]

theorem qnnEq_refl (a : QNonNeg) : qnnEq a a := rfl

theorem qnnEq_symm {a b : QNonNeg} (h : qnnEq a b) : qnnEq b a := h.symm

theorem qnnEq_trans {a b c : QNonNeg} (h1 : qnnEq a b) (h2 : qnnEq b c) : qnnEq a c := by
  unfold qnnEq at h1 h2 ⊢
  apply nat_mul_pos_right_cancel b.hden
  rw [nat_mul_assoc a.num c.den b.den, Nat.mul_comm c.den b.den, ← nat_mul_assoc a.num b.den c.den,
      h1, nat_mul_assoc b.num a.den c.den, Nat.mul_comm a.den c.den, ← nat_mul_assoc b.num c.den a.den,
      h2, nat_mul_assoc c.num b.den a.den, Nat.mul_comm b.den a.den, ← nat_mul_assoc c.num a.den b.den]

theorem qnnLe_refl (a : QNonNeg) : qnnLe a a := Nat.le_refl (a.num * a.den)

theorem qnnLe_of_eq {a b : QNonNeg} (h : qnnEq a b) : qnnLe a b := by
  unfold qnnLe
  rw [h]
  exact Nat.le_refl _

theorem qnnLe_antisym_eq {a b : QNonNeg} (h1 : qnnLe a b) (h2 : qnnLe b a) : qnnEq a b :=
  Nat.le_antisymm h1 h2

theorem qnnLe_trans {a b c : QNonNeg} (h1 : qnnLe a b) (h2 : qnnLe b c) : qnnLe a c := by
  unfold qnnLe at h1 h2 ⊢
  apply nat_le_of_mul_le_mul_pos_right b.hden
  have m1 : (a.num * b.den) * c.den ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
  have m2 : (b.num * c.den) * a.den ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
  have hl : (a.num * c.den) * b.den = (a.num * b.den) * c.den := by
    rw [nat_mul_assoc, Nat.mul_comm c.den b.den, ← nat_mul_assoc]
  have hm : (b.num * a.den) * c.den = (b.num * c.den) * a.den := by
    rw [nat_mul_assoc, Nat.mul_comm a.den c.den, ← nat_mul_assoc]
  have hr : (c.num * b.den) * a.den = (c.num * a.den) * b.den := by
    rw [nat_mul_assoc, Nat.mul_comm b.den a.den, ← nat_mul_assoc]
  rw [hl, ← hr]
  rw [hm] at m1
  exact Nat.le_trans m1 m2

theorem qnnLe_eq_left {a b c : QNonNeg} (heq : qnnEq a b) (hle : qnnLe b c) : qnnLe a c :=
  qnnLe_trans (qnnLe_of_eq heq) hle

theorem qnnLe_eq_right {a b c : QNonNeg} (hle : qnnLe a b) (heq : qnnEq b c) : qnnLe a c :=
  qnnLe_trans hle (qnnLe_of_eq heq)

theorem qnnAdd_comm (a b : QNonNeg) : qnnEq (qnnAdd a b) (qnnAdd b a) := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
    (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Nat.add_comm (a.num * b.den) (b.num * a.den), Nat.mul_comm b.den a.den]

theorem qnnAdd_assoc (a b c : QNonNeg) :
    qnnEq (qnnAdd (qnnAdd a b) c) (qnnAdd a (qnnAdd b c)) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) * (a.den * (b.den * c.den)) =
    (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) * ((a.den * b.den) * c.den)
  rw [nat_add_mul (a.num * b.den) (b.num * a.den) c.den,
      nat_add_mul (b.num * c.den) (c.num * b.den) a.den,
      nat_mul_assoc a.num b.den c.den, nat_mul_assoc b.num a.den c.den,
      Nat.mul_comm a.den c.den, ← nat_mul_assoc b.num c.den a.den,
      Nat.mul_comm a.den b.den, ← nat_mul_assoc c.num b.den a.den,
      Nat.add_assoc, Nat.mul_comm b.den a.den, nat_mul_assoc a.den b.den c.den]

theorem qnnAdd_zero_left (a : QNonNeg) : qnnEq (qnnAdd qnnZero a) a := by
  change (0 * a.den + a.num * 1) * a.den = a.num * (1 * a.den)
  rw [Nat.zero_mul, Nat.zero_add, Nat.mul_one, Nat.one_mul]

theorem qnnAdd_zero_right (a : QNonNeg) : qnnEq (qnnAdd a qnnZero) a :=
  qnnEq_trans (qnnAdd_comm a qnnZero) (qnnAdd_zero_left a)

theorem qnnMul_comm (a b : QNonNeg) : qnnEq (qnnMul a b) (qnnMul b a) := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  rw [Nat.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem qnnMul_assoc (a b c : QNonNeg) :
    qnnEq (qnnMul (qnnMul a b) c) (qnnMul a (qnnMul b c)) := by
  change ((a.num * b.num) * c.num) * (a.den * (b.den * c.den)) =
    (a.num * (b.num * c.num)) * ((a.den * b.den) * c.den)
  rw [nat_mul_assoc a.num b.num c.num, nat_mul_assoc a.den b.den c.den]

theorem qnnMul_one_left (a : QNonNeg) : qnnEq (qnnMul qnnOne a) a := by
  change (1 * a.num) * a.den = a.num * (1 * a.den)
  rw [Nat.one_mul, Nat.one_mul]

theorem qnnMul_one_right (a : QNonNeg) : qnnEq (qnnMul a qnnOne) a :=
  qnnEq_trans (qnnMul_comm a qnnOne) (qnnMul_one_left a)

theorem qnnMul_zero_left (a : QNonNeg) : qnnEq (qnnMul qnnZero a) qnnZero := by
  change (0 * a.num) * 1 = 0 * (1 * a.den)
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]

theorem qnnMul_zero_right (a : QNonNeg) : qnnEq (qnnMul a qnnZero) qnnZero :=
  qnnEq_trans (qnnMul_comm a qnnZero) (qnnMul_zero_left a)

theorem qnnMul_add_left (a b c : QNonNeg) :
    qnnEq (qnnMul a (qnnAdd b c)) (qnnAdd (qnnMul a b) (qnnMul a c)) := by
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
    ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den))
  rw [Nat.mul_add a.num (b.num * c.den) (c.num * b.den),
      nat_add_mul, nat_add_mul]
  have h1 : (a.num * (b.num * c.den)) * ((a.den * b.den) * (a.den * c.den)) =
      ((a.num * b.num) * (a.den * c.den)) * (a.den * (b.den * c.den)) := by
    rw [← nat_mul_assoc a.num b.num c.den, nat_mul_assoc (a.num * b.num) c.den,
        nat_mul_assoc (a.num * b.num) (a.den * c.den)]
    apply congrArg (Nat.mul (a.num * b.num))
    rw [nat_mul4_mid_swap a.den b.den a.den c.den,
        ← nat_mul_assoc c.den (a.den * a.den) (b.den * c.den),
        Nat.mul_comm c.den (a.den * a.den), nat_mul_assoc (a.den * a.den) c.den (b.den * c.den),
        nat_mul4_mid_swap a.den c.den a.den (b.den * c.den)]
  have h2 : (a.num * (c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
      ((a.num * c.num) * (a.den * b.den)) * (a.den * (b.den * c.den)) := by
    rw [← nat_mul_assoc a.num c.num b.den, nat_mul_assoc (a.num * c.num) b.den,
        nat_mul_assoc (a.num * c.num) (a.den * b.den)]
    apply congrArg (Nat.mul (a.num * c.num))
    rw [nat_mul4_mid_swap a.den b.den a.den c.den,
        ← nat_mul_assoc b.den (a.den * a.den) (b.den * c.den),
        Nat.mul_comm b.den (a.den * a.den), nat_mul_assoc (a.den * a.den) b.den (b.den * c.den),
        nat_mul4_mid_swap a.den b.den a.den (b.den * c.den)]
  rw [h1, h2]

theorem qnnAdd_le_add {a1 a2 b1 b2 : QNonNeg} (ha : qnnLe a1 a2) (hb : qnnLe b1 b2) :
    qnnLe (qnnAdd a1 b1) (qnnAdd a2 b2) := by
  change (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) ≤
    (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den)
  rw [nat_add_mul, nat_add_mul]
  have h1 : (a1.num * b1.den) * (a2.den * b2.den) ≤ (a2.num * b2.den) * (a1.den * b1.den) := by
    rw [nat_mul4_mid_swap a1.num b1.den a2.den b2.den,
        nat_mul4_mid_swap a2.num b2.den a1.den b1.den, Nat.mul_comm b2.den b1.den]
    exact Nat.mul_le_mul_right (b1.den * b2.den) ha
  have h2 : (b1.num * a1.den) * (a2.den * b2.den) ≤ (b2.num * a2.den) * (a1.den * b1.den) := by
    have hl : (b1.num * a1.den) * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by
      rw [Nat.mul_comm a2.den b2.den, nat_mul4_mid_swap b1.num a1.den b2.den a2.den]
    have hr : (b2.num * a2.den) * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by
      rw [Nat.mul_comm a1.den b1.den, nat_mul4_mid_swap b2.num a2.den b1.den a1.den,
          Nat.mul_comm a2.den a1.den]
    rw [hl, hr]
    exact Nat.mul_le_mul_right (a1.den * a2.den) hb
  exact nat_le_add_both h1 h2

theorem qnnMul_le_mul {a1 a2 b1 b2 : QNonNeg} (ha : qnnLe a1 a2) (hb : qnnLe b1 b2) :
    qnnLe (qnnMul a1 b1) (qnnMul a2 b2) := by
  change (a1.num * b1.num) * (a2.den * b2.den) ≤ (a2.num * b2.num) * (a1.den * b1.den)
  rw [nat_mul4_mid_swap a1.num b1.num a2.den b2.den,
      nat_mul4_mid_swap a2.num b2.num a1.den b1.den]
  exact nat_mul_le_mul_both ha hb

theorem qnnAdd_eq_congr {a1 a2 b1 b2 : QNonNeg} (ha : qnnEq a1 a2) (hb : qnnEq b1 b2) :
    qnnEq (qnnAdd a1 b1) (qnnAdd a2 b2) :=
  qnnLe_antisym_eq
    (qnnAdd_le_add (qnnLe_of_eq ha) (qnnLe_of_eq hb))
    (qnnAdd_le_add (qnnLe_of_eq (qnnEq_symm ha)) (qnnLe_of_eq (qnnEq_symm hb)))

theorem qnnMul_eq_congr {a1 a2 b1 b2 : QNonNeg} (ha : qnnEq a1 a2) (hb : qnnEq b1 b2) :
    qnnEq (qnnMul a1 b1) (qnnMul a2 b2) :=
  qnnLe_antisym_eq
    (qnnMul_le_mul (qnnLe_of_eq ha) (qnnLe_of_eq hb))
    (qnnMul_le_mul (qnnLe_of_eq (qnnEq_symm ha)) (qnnLe_of_eq (qnnEq_symm hb)))

/-! ## Section 2: L-Layer Sequential Weight-Space Compiler (`ParaLens` x `OrgTr` Functor) -/

/-- Per-layer exact-Q Lipschitz gain `K_l` and local compilation error `e_l`. -/
structure LayerSpec where
  gain : QNonNeg
  err  : QNonNeg

/-- A single compiled `PC-WSC` weight layer bundled with its base matrix, benign vector,
mask, perturbation, `OrgTr` compilation state automaton, and exact-Q `(K_l, e_l)` spec. -/
structure CompiledLayer (d : Nat) where
  W0     : Mat d d
  benign : Vec d
  mask   : Mat d d
  delta  : Mat d d
  org    : OrgCoalition Nat (homPoly 2 2) (homPoly 2 2)
  spec   : LayerSpec

/-- Base forward map of a compiled layer (`W0 · x`). -/
def CompiledLayer.baseFwd {d : Nat} (L : CompiledLayer d) (x : Vec d) : Vec d :=
  matVec L.W0 x

/-- Compiled forward map of a layer via its `ParaLens` (`pcwscLayerLens`). -/
def CompiledLayer.compFwd {d : Nat} (L : CompiledLayer d) (x : Vec d) : Vec d :=
  (pcwscLayerLens L.W0 L.benign L.mask).fwd L.delta x

/-- Compiled backward pullback of a layer via its `ParaLens`. -/
def CompiledLayer.compBwd {d : Nat} (L : CompiledLayer d) (x dy : Vec d) : Mat d d × Vec d :=
  (pcwscLayerLens L.W0 L.benign L.mask).bwd L.delta x dy

/-- Iterated base forward chain across `L` sequential layers. -/
def chainBaseFwd {d : Nat} : List (CompiledLayer d) → Vec d → Vec d
  | [], x => x
  | L :: ls, x => chainBaseFwd ls (L.baseFwd x)

/-- Iterated compiled `ParaLens` forward chain across `L` sequential layers. -/
def chainCompFwd {d : Nat} : List (CompiledLayer d) → Vec d → Vec d
  | [], x => x
  | L :: ls, x => chainCompFwd ls (L.compFwd x)

/-- Iterated reverse-mode input-cotangent pullback across `L` sequential `ParaLens` layers. -/
def chainCompBwdInput {d : Nat} : List (CompiledLayer d) → Vec d → Vec d → Vec d
  | [], _, dy => dy
  | L :: ls, x, dy =>
      let dyMid := chainCompBwdInput ls (L.compFwd x) dy
      (L.compBwd x dyMid).2

/-- Iterated `OrgTr` sequential coalition across a chain of compiled layers (state = `List Nat`). -/
def chainOrgStep {d : Nat} : List (CompiledLayer d) → List Nat → Fin 2 → Fin 2 → List Nat
  | [], [], _, _ => []
  | [], _ :: _, _, _ => []
  | _ :: _, [], _, _ => []
  | L :: ls, s :: ss, i, dir =>
      let i' := L.org.onPos s i
      L.org.step s i dir :: chainOrgStep ls ss i' dir

theorem chainBaseFwd_nil {d : Nat} (x : Vec d) : chainBaseFwd ([] : List (CompiledLayer d)) x = x := rfl

theorem chainCompFwd_nil {d : Nat} (x : Vec d) : chainCompFwd ([] : List (CompiledLayer d)) x = x := rfl

/-- Exact forward functoriality of the sequential weight-space compiler under chain concatenation. -/
theorem chainCompFwd_append {d : Nat} (ls1 ls2 : List (CompiledLayer d)) (x : Vec d) :
    chainCompFwd (ls1 ++ ls2) x = chainCompFwd ls2 (chainCompFwd ls1 x) := by
  induction ls1 generalizing x with
  | nil => rfl
  | cons L ls1 ih => exact ih (L.compFwd x)

theorem chainBaseFwd_append {d : Nat} (ls1 ls2 : List (CompiledLayer d)) (x : Vec d) :
    chainBaseFwd (ls1 ++ ls2) x = chainBaseFwd ls2 (chainBaseFwd ls1 x) := by
  induction ls1 generalizing x with
  | nil => rfl
  | cons L ls1 ih => exact ih (L.baseFwd x)

/-- Exact reverse-mode pullback functoriality under chain concatenation. -/
theorem chainCompBwdInput_append {d : Nat} (ls1 ls2 : List (CompiledLayer d)) (x dy : Vec d) :
    chainCompBwdInput (ls1 ++ ls2) x dy =
      chainCompBwdInput ls1 x (chainCompBwdInput ls2 (chainCompFwd ls1 x) dy) := by
  induction ls1 generalizing x with
  | nil => rfl
  | cons L ls1 ih =>
      change (L.compBwd x (chainCompBwdInput (ls1 ++ ls2) (L.compFwd x) dy)).2 =
        (L.compBwd x (chainCompBwdInput ls1 (L.compFwd x) (chainCompBwdInput ls2 (chainCompFwd ls1 (L.compFwd x)) dy))).2
      rw [ih (L.compFwd x)]

/-- Benign-chain alignment predicate: each layer's benign vector matches the propagated benign activation. -/
def BenignAligned {d : Nat} : List (CompiledLayer d) → Vec d → Prop
  | [], _ => True
  | L :: ls, g => (∀ i : Fin d, L.benign i = g i) ∧ BenignAligned ls (L.baseFwd g)

theorem vec_ext_matVec {d : Nat} (A : Mat d d) (x y : Vec d) (h : ∀ j : Fin d, x j = y j)
    (i : Fin d) : matVec A x i = matVec A y i := by
  unfold matVec vDot
  exact finSum_congr _ _ (fun j => congrArg (fun z => A i j * z) (h j))

theorem compiledLayer_compFwd_congr {d : Nat} (L : CompiledLayer d) (x y : Vec d)
    (h : ∀ j : Fin d, x j = y j) (i : Fin d) : L.compFwd x i = L.compFwd y i :=
  vec_ext_matVec (pcwscWeff L.W0 L.benign L.mask L.delta) x y h i

theorem compiledLayer_baseFwd_congr {d : Nat} (L : CompiledLayer d) (x y : Vec d)
    (h : ∀ j : Fin d, x j = y j) (i : Fin d) : L.baseFwd x i = L.baseFwd y i :=
  vec_ext_matVec L.W0 x y h i

theorem chainCompFwd_congr {d : Nat} (ls : List (CompiledLayer d)) (x y : Vec d)
    (h : ∀ j : Fin d, x j = y j) (i : Fin d) :
    chainCompFwd ls x i = chainCompFwd ls y i := by
  induction ls generalizing x y with
  | nil => exact h i
  | cons L ls ih =>
      exact ih (L.compFwd x) (L.compFwd y) (fun j => compiledLayer_compFwd_congr L x y h j)

/-- Exact L-layer benign invariance: along any benign-aligned `PC-WSC` chain,
compiled forward activations match the unmodified base chain bit-for-bit across ALL `L` layers! -/
theorem chain_benign_invariant_all_layers {d : Nat} (ls : List (CompiledLayer d)) (g : Vec d)
    (hal : BenignAligned ls g) (i : Fin d) :
    chainCompFwd ls g i = chainBaseFwd ls g i := by
  induction ls generalizing g with
  | nil => rfl
  | cons L ls ih =>
      have h1 : ∀ j : Fin d, L.compFwd g j = L.baseFwd g j := by
        intro j
        have hc : L.compFwd g j = L.compFwd L.benign j :=
          compiledLayer_compFwd_congr L g L.benign (fun k => (hal.1 k).symm) j
        have hb : L.baseFwd L.benign j = L.baseFwd g j :=
          compiledLayer_baseFwd_congr L L.benign g hal.1 j
        have hinv : L.compFwd L.benign j = L.baseFwd L.benign j :=
          pcwsc_fwd_benign_invariant L.W0 L.benign L.mask L.delta j
        rw [hc, hinv, hb]
      have h2 := chainCompFwd_congr ls (L.compFwd g) (L.baseFwd g) h1 i
      exact Eq.trans h2 (ih (L.baseFwd g) hal.2)

/-- List-level `OrgTr` state invariant preservation across an arbitrary L-layer chain. -/
def ChainOrgInv {d : Nat} (Inv : Nat → Prop) : List (CompiledLayer d) → List Nat → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | L :: ls, s :: ss => Inv s ∧ L.org.PreservesInv Inv ∧ ChainOrgInv Inv ls ss

theorem chainOrgStep_preserves_inv {d : Nat} (Inv : Nat → Prop)
    (ls : List (CompiledLayer d)) (ss : List Nat) (i dir : Fin 2)
    (h : ChainOrgInv Inv ls ss) :
    ChainOrgInv Inv ls (chainOrgStep ls ss i dir) := by
  induction ls generalizing ss i with
  | nil =>
      cases ss with
      | nil => trivial
      | cons _ _ => exact False.elim h
  | cons L ls ih =>
      cases ss with
      | nil => exact False.elim h
      | cons s ss =>
          unfold chainOrgStep
          exact ⟨h.2.1 s i dir h.1, h.2.1, ih ss (L.org.onPos s i) h.2.2⟩

/-! ## Section 3: Exact-Q Functorial Drift-Propagation Inequalities (`PC-WSC-Seq`) -/

/-- Exact-Q Lawvere hemimetric / pseudometric structure on activation space `Vec d`
(`dist_zero` and `dist_tri`; symmetry and separation are not required by the telescopic drift bounds). -/
structure DriftMetric (d : Nat) where
  dist      : Vec d → Vec d → QNonNeg
  dist_zero : ∀ x, qnnEq (dist x x) qnnZero
  dist_tri  : ∀ x y z, qnnLe (dist x z) (qnnAdd (dist x y) (dist y z))

/-- Uniform-in-`x` per-layer exact-Q Lipschitz + local-compilation-error contract `(K_l, e_l)`. -/
structure LayerContract {d : Nat} (M : DriftMetric d) (L : CompiledLayer d) : Prop where
  lip : ∀ x y : Vec d, qnnLe (M.dist (L.baseFwd x) (L.baseFwd y)) (qnnMul L.spec.gain (M.dist x y))
  err : ∀ x : Vec d, qnnLe (M.dist (L.compFwd x) (L.baseFwd x)) L.spec.err

/-- Fundamental single-layer drift step: `d(comp(x'), base(x)) ≤ K_l * d_in + e_l`. -/
theorem layer_drift_step {d : Nat} (M : DriftMetric d) (L : CompiledLayer d)
    (hc : LayerContract M L) (x' x : Vec d) (dIn : QNonNeg) (hin : qnnLe (M.dist x' x) dIn) :
    qnnLe (M.dist (L.compFwd x') (L.baseFwd x)) (qnnAdd (qnnMul L.spec.gain dIn) L.spec.err) := by
  have htri := M.dist_tri (L.compFwd x') (L.baseFwd x') (L.baseFwd x)
  have h1 : qnnLe (M.dist (L.compFwd x') (L.baseFwd x')) L.spec.err := hc.err x'
  have h2 : qnnLe (M.dist (L.baseFwd x') (L.baseFwd x)) (qnnMul L.spec.gain dIn) :=
    qnnLe_trans (hc.lip x' x) (qnnMul_le_mul (qnnLe_refl L.spec.gain) hin)
  have hsum := qnnAdd_le_add h1 h2
  exact qnnLe_trans (qnnLe_trans htri hsum) (qnnLe_of_eq (qnnAdd_comm L.spec.err (qnnMul L.spec.gain dIn)))

/-- Suffix product of Lipschitz gains `∏_{m ≥ l} K_m`. -/
def suffixGain : List LayerSpec → QNonNeg
  | [] => qnnOne
  | s :: ls => qnnMul s.gain (suffixGain ls)

/-- Recursive telescopic drift recurrence `d_{l+1} = K_l * d_l + e_l`. -/
def telescopicDrift (d0 : QNonNeg) : List LayerSpec → QNonNeg
  | [] => d0
  | s :: ls => telescopicDrift (qnnAdd (qnnMul s.gain d0) s.err) ls

/-- Closed-form functorial drift sum `(∏ K_j) * d_0 + ∑_j e_j * (∏_{m > j} K_m)`. -/
def closedDrift (d0 : QNonNeg) : List LayerSpec → QNonNeg
  | [] => d0
  | s :: ls => qnnAdd (qnnMul (suffixGain (s :: ls)) d0)
      (qnnAdd (qnnMul (suffixGain ls) s.err) (closedDrift qnnZero ls))

/-- Pure residual sum `∑_j e_j * (∏_{m > j} K_m)` with zero initial drift. -/
def residualDrift : List LayerSpec → QNonNeg
  | [] => qnnZero
  | s :: ls => qnnAdd (qnnMul (suffixGain ls) s.err) (residualDrift ls)

/-- Additive error sum `∑_j e_j`. -/
def sumErr : List LayerSpec → QNonNeg
  | [] => qnnZero
  | s :: ls => qnnAdd s.err (sumErr ls)

theorem suffixGain_nil : suffixGain [] = qnnOne := rfl

theorem suffixGain_cons (s : LayerSpec) (ls : List LayerSpec) :
    suffixGain (s :: ls) = qnnMul s.gain (suffixGain ls) := rfl

theorem suffixGain_append (ls1 ls2 : List LayerSpec) :
    qnnEq (suffixGain (ls1 ++ ls2)) (qnnMul (suffixGain ls1) (suffixGain ls2)) := by
  induction ls1 with
  | nil => exact qnnEq_symm (qnnMul_one_left (suffixGain ls2))
  | cons s ls1 ih =>
      change qnnEq (qnnMul s.gain (suffixGain (ls1 ++ ls2)))
        (qnnMul (qnnMul s.gain (suffixGain ls1)) (suffixGain ls2))
      exact qnnEq_trans
        (qnnMul_eq_congr (qnnEq_refl s.gain) ih)
        (qnnEq_symm (qnnMul_assoc s.gain (suffixGain ls1) (suffixGain ls2)))

theorem telescopicDrift_append (d0 : QNonNeg) (ls1 ls2 : List LayerSpec) :
    telescopicDrift d0 (ls1 ++ ls2) = telescopicDrift (telescopicDrift d0 ls1) ls2 := by
  induction ls1 generalizing d0 with
  | nil => rfl
  | cons s ls1 ih => exact ih (qnnAdd (qnnMul s.gain d0) s.err)

theorem telescopicDrift_eq_affine (d0 : QNonNeg) (ls : List LayerSpec) :
    qnnEq (telescopicDrift d0 ls) (qnnAdd (qnnMul (suffixGain ls) d0) (residualDrift ls)) := by
  induction ls generalizing d0 with
  | nil =>
      unfold telescopicDrift suffixGain residualDrift
      exact qnnEq_symm (qnnEq_trans (qnnAdd_zero_right (qnnMul qnnOne d0)) (qnnMul_one_left d0))
  | cons s ls ih =>
      unfold telescopicDrift suffixGain residualDrift
      have h1 := ih (qnnAdd (qnnMul s.gain d0) s.err)
      have h2 : qnnEq (qnnMul (suffixGain ls) (qnnAdd (qnnMul s.gain d0) s.err))
          (qnnAdd (qnnMul (suffixGain ls) (qnnMul s.gain d0)) (qnnMul (suffixGain ls) s.err)) :=
        qnnMul_add_left (suffixGain ls) (qnnMul s.gain d0) s.err
      have h3 : qnnEq (qnnMul (suffixGain ls) (qnnMul s.gain d0))
          (qnnMul (qnnMul s.gain (suffixGain ls)) d0) :=
        qnnEq_trans
          (qnnEq_symm (qnnMul_assoc (suffixGain ls) s.gain d0))
          (qnnMul_eq_congr (qnnMul_comm (suffixGain ls) s.gain) (qnnEq_refl d0))
      have h4 : qnnEq (qnnAdd (qnnMul (suffixGain ls) (qnnAdd (qnnMul s.gain d0) s.err)) (residualDrift ls))
          (qnnAdd (qnnMul (qnnMul s.gain (suffixGain ls)) d0)
            (qnnAdd (qnnMul (suffixGain ls) s.err) (residualDrift ls))) :=
        qnnEq_trans
          (qnnAdd_eq_congr (qnnEq_trans h2 (qnnAdd_eq_congr h3 (qnnEq_refl _))) (qnnEq_refl _))
          (qnnAdd_assoc _ _ _)
      exact qnnEq_trans h1 h4

theorem closedDrift_zero_eq_residual (ls : List LayerSpec) :
    qnnEq (closedDrift qnnZero ls) (residualDrift ls) := by
  induction ls with
  | nil => exact qnnEq_refl qnnZero
  | cons s ls ih =>
      unfold closedDrift residualDrift
      have hz : qnnEq (qnnMul (suffixGain (s :: ls)) qnnZero) qnnZero :=
        qnnMul_zero_right (suffixGain (s :: ls))
      exact qnnEq_trans
        (qnnAdd_eq_congr hz (qnnAdd_eq_congr (qnnEq_refl _) ih))
        (qnnAdd_zero_left _)

/-- Exact-Q equivalence between recursive telescopic propagation and closed-form suffix-product sum. -/
theorem telescopic_eq_closedDrift (d0 : QNonNeg) (ls : List LayerSpec) :
    qnnEq (telescopicDrift d0 ls) (closedDrift d0 ls) := by
  cases ls with
  | nil => exact qnnEq_refl d0
  | cons s ls =>
      have ht := telescopicDrift_eq_affine d0 (s :: ls)
      unfold closedDrift
      unfold residualDrift at ht
      exact qnnEq_trans ht
        (qnnAdd_eq_congr (qnnEq_refl _)
          (qnnAdd_eq_congr (qnnEq_refl _) (qnnEq_symm (closedDrift_zero_eq_residual ls))))

/-- Exact functorial drift composition law under chain concatenation `ls1 ++ ls2`. -/
theorem functorial_drift_append (d0 : QNonNeg) (ls1 ls2 : List LayerSpec) :
    qnnEq (telescopicDrift d0 (ls1 ++ ls2))
      (qnnAdd (qnnMul (suffixGain ls2) (telescopicDrift d0 ls1)) (residualDrift ls2)) := by
  rw [telescopicDrift_append]
  exact telescopicDrift_eq_affine (telescopicDrift d0 ls1) ls2

/-- Chain-level layer contract predicate. -/
def ChainContract {d : Nat} (M : DriftMetric d) : List (CompiledLayer d) → Prop
  | [] => True
  | L :: ls => LayerContract M L ∧ ChainContract M ls

def chainSpecs {d : Nat} : List (CompiledLayer d) → List LayerSpec
  | [] => []
  | L :: ls => L.spec :: chainSpecs ls

/-- End-to-end L-layer compiler functorial drift soundness theorem in exact Q! -/
theorem functorial_chain_drift_sound {d : Nat} (M : DriftMetric d)
    (ls : List (CompiledLayer d)) (hc : ChainContract M ls)
    (x' x : Vec d) (d0 : QNonNeg) (hin : qnnLe (M.dist x' x) d0) :
    qnnLe (M.dist (chainCompFwd ls x') (chainBaseFwd ls x))
      (telescopicDrift d0 (chainSpecs ls)) := by
  induction ls generalizing x' x d0 with
  | nil => exact hin
  | cons L ls ih =>
      unfold chainCompFwd chainBaseFwd chainSpecs telescopicDrift
      have hstep := layer_drift_step M L hc.1 x' x d0 hin
      exact ih hc.2 (L.compFwd x') (L.baseFwd x) (qnnAdd (qnnMul L.spec.gain d0) L.spec.err) hstep

theorem functorial_chain_closed_sound {d : Nat} (M : DriftMetric d)
    (ls : List (CompiledLayer d)) (hc : ChainContract M ls)
    (x' x : Vec d) (d0 : QNonNeg) (hin : qnnLe (M.dist x' x) d0) :
    qnnLe (M.dist (chainCompFwd ls x') (chainBaseFwd ls x))
      (closedDrift d0 (chainSpecs ls)) :=
  qnnLe_eq_right
    (functorial_chain_drift_sound M ls hc x' x d0 hin)
    (telescopic_eq_closedDrift d0 (chainSpecs ls))

theorem telescopicDrift_mono_init {d1 d2 : QNonNeg} (h : qnnLe d1 d2) (ls : List LayerSpec) :
    qnnLe (telescopicDrift d1 ls) (telescopicDrift d2 ls) := by
  induction ls generalizing d1 d2 with
  | nil => exact h
  | cons s ls ih =>
      unfold telescopicDrift
      exact ih (qnnAdd_le_add (qnnMul_le_mul (qnnLe_refl s.gain) h) (qnnLe_refl s.err))

/-- Uniform upper-bound predicates for gains and local errors across a chain. -/
def AllGainLe (K : QNonNeg) : List LayerSpec → Prop
  | [] => True
  | s :: ls => qnnLe s.gain K ∧ AllGainLe K ls

def AllErrLe (E : QNonNeg) : List LayerSpec → Prop
  | [] => True
  | s :: ls => qnnLe s.err E ∧ AllErrLe E ls

theorem suffixGain_le_pow (K : QNonNeg) (ls : List LayerSpec) (hg : AllGainLe K ls) :
    qnnLe (suffixGain ls) (qnnPow K ls.length) := by
  induction ls with
  | nil => exact qnnLe_refl qnnOne
  | cons s ls ih =>
      unfold suffixGain qnnPow
      exact qnnMul_le_mul hg.1 (ih hg.2)

theorem residualDrift_uniform_geoSum (K E : QNonNeg) (ls : List LayerSpec)
    (hg : AllGainLe K ls) (he : AllErrLe E ls) :
    qnnLe (residualDrift ls) (qnnMul (qnnGeoSum K ls.length) E) := by
  induction ls with
  | nil =>
      unfold residualDrift qnnGeoSum
      exact qnnLe_of_eq (qnnEq_symm (qnnMul_zero_left E))
  | cons s ls ih =>
      unfold residualDrift qnnGeoSum
      have hhead : qnnLe (qnnMul (suffixGain ls) s.err) (qnnMul (qnnPow K ls.length) E) :=
        qnnMul_le_mul (suffixGain_le_pow K ls hg.2) he.1
      have htail : qnnLe (residualDrift ls) (qnnMul (qnnGeoSum K ls.length) E) := ih hg.2 he.2
      have hsum := qnnAdd_le_add hhead htail
      have hdist : qnnEq (qnnAdd (qnnMul (qnnPow K ls.length) E) (qnnMul (qnnGeoSum K ls.length) E))
          (qnnMul (qnnAdd (qnnPow K ls.length) (qnnGeoSum K ls.length)) E) :=
        qnnEq_trans
          (qnnAdd_eq_congr (qnnMul_comm _ E) (qnnMul_comm _ E))
          (qnnEq_trans
            (qnnEq_symm (qnnMul_add_left E (qnnPow K ls.length) (qnnGeoSum K ls.length)))
            (qnnMul_comm E _))
      exact qnnLe_eq_right hsum hdist

theorem suffixGain_le_one (ls : List LayerSpec) (hg : AllGainLe qnnOne ls) :
    qnnLe (suffixGain ls) qnnOne := by
  induction ls with
  | nil => exact qnnLe_refl qnnOne
  | cons s ls ih =>
      unfold suffixGain
      exact qnnLe_eq_right (qnnMul_le_mul hg.1 (ih hg.2)) (qnnMul_one_left qnnOne)

/-- Contractive / orthogonal-layer bound (`K_l ≤ 1`): total drift grows at most additively! -/
theorem residualDrift_unit_gain_additive (ls : List LayerSpec) (hg : AllGainLe qnnOne ls) :
    qnnLe (residualDrift ls) (sumErr ls) := by
  induction ls with
  | nil => exact qnnLe_refl qnnZero
  | cons s ls ih =>
      unfold residualDrift sumErr
      have h1 : qnnLe (qnnMul (suffixGain ls) s.err) s.err :=
        qnnLe_eq_right (qnnMul_le_mul (suffixGain_le_one ls hg.2) (qnnLe_refl s.err)) (qnnMul_one_left s.err)
      exact qnnAdd_le_add h1 (ih hg.2)

/-- Zero-error (benign-subspace) layers yield identically zero propagated drift across ALL depths. -/
theorem residualDrift_zero_err (ls : List LayerSpec) (he : AllErrLe qnnZero ls) :
    qnnEq (residualDrift ls) qnnZero := by
  have hle : qnnLe (residualDrift ls) qnnZero := by
    induction ls with
    | nil => exact qnnLe_refl qnnZero
    | cons s ls ih =>
        unfold residualDrift
        have h1 : qnnLe (qnnMul (suffixGain ls) s.err) qnnZero :=
          qnnLe_eq_right (qnnMul_le_mul (qnnLe_refl _) he.1) (qnnMul_zero_right _)
        exact qnnLe_eq_right (qnnAdd_le_add h1 (ih he.2)) (qnnAdd_zero_left qnnZero)
  have hge0 : qnnLe qnnZero (residualDrift ls) := by
    change 0 * (residualDrift ls).den ≤ (residualDrift ls).num * 1
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  exact qnnLe_antisym_eq hle hge0

theorem nat_ble_true_le_fn {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
      cases b with
      | zero => cases h
      | succ b => exact Nat.succ_le_succ (ih h)

/-- Concrete 4-layer exact-Q drift witness:
`K = [1/2, 3/2, 2/3, 5/4]`, `e = [1/10, 1/5, 1/4, 3/10]`, `d0 = 0`.
Exact propagated drift: `(1/10)*(5/4) + (1/5)*(5/6) + (1/4)*(5/4) + (3/10)*1 = 217/240`. -/
def qMk (p q : Nat) (hq : 0 < q) : QNonNeg := { num := p, den := q, hden := hq }

def witness4Layers : List LayerSpec :=
  [ { gain := qMk 1 2 (Nat.zero_lt_succ 1), err := qMk 1 10 (Nat.zero_lt_succ 9) },
    { gain := qMk 3 2 (Nat.zero_lt_succ 1), err := qMk 1 5  (Nat.zero_lt_succ 4) },
    { gain := qMk 2 3 (Nat.zero_lt_succ 2), err := qMk 1 4  (Nat.zero_lt_succ 3) },
    { gain := qMk 5 4 (Nat.zero_lt_succ 3), err := qMk 3 10 (Nat.zero_lt_succ 9) } ]

def witness4ExactTarget : QNonNeg := qMk 217 240 (Nat.zero_lt_succ 239)

theorem witness4_telescopic_eq_exact :
    qnnEq (telescopicDrift qnnZero witness4Layers) witness4ExactTarget := rfl

theorem witness4_closed_eq_exact :
    qnnEq (closedDrift qnnZero witness4Layers) witness4ExactTarget := rfl

theorem witness4_below_one :
    qnnLe (telescopicDrift qnnZero witness4Layers) qnnOne :=
  qnnLe_eq_left witness4_telescopic_eq_exact (nat_ble_true_le_fn rfl)

/-! ## Section 4: Constructive Universal Nullspace & Obstruction Duality (`N_cal < K`) -/

/-- Pure-Init decidable zero-check on `Int` (strictly `[]` axioms, zero `LawfulBEq`). -/
def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

theorem intIsZero_true_eq {a : Int} (h : intIsZero a = true) : a = 0 := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ _ => cases h
  | negSucc _ => cases h

theorem intIsZero_false_ne {a : Int} (h : intIsZero a = false) : a ≠ 0 := by
  intro heq
  rw [heq] at h
  cases h

theorem nat_beq_true_eq_fn : (a b : Nat) → Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => False.elim (Bool.noConfusion h)
  | _ + 1, 0, h => False.elim (Bool.noConfusion h)
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_true_eq_fn a b h)

theorem nat_beq_self_fn : (a : Nat) → Nat.beq a a = true
  | 0 => rfl
  | a + 1 => nat_beq_self_fn a

/-- Constructive search for a nonzero coordinate in `v : Vec k` (zero `Classical.choice`). -/
def findNonzero : (k : Nat) → Vec k → Option (Fin k)
  | 0, _ => none
  | k + 1, v =>
      match intIsZero (v ⟨k, Nat.lt_succ_self k⟩) with
      | true =>
          match findNonzero k (fun i => v i.castSucc) with
          | none => none
          | some j => some j.castSucc
      | false =>
          some ⟨k, Nat.lt_succ_self k⟩

theorem findNonzero_some_ne_zero : (k : Nat) → (v : Vec k) → (p : Fin k) →
    findNonzero k v = some p → v p ≠ 0
  | 0, _, p, _ => Fin.elim0 p
  | k + 1, v, p, hs => by
      unfold findNonzero at hs
      cases hb : intIsZero (v ⟨k, Nat.lt_succ_self k⟩) with
      | true =>
          rw [hb] at hs
          change (match findNonzero k (fun i => v i.castSucc) with
            | none => none | some j => some j.castSucc) = some p at hs
          cases hf : findNonzero k (fun i => v i.castSucc) with
          | none =>
              rw [hf] at hs
              cases hs
          | some j =>
              rw [hf] at hs
              have hp : j.castSucc = p := Option.some.inj hs
              rw [← hp]
              exact findNonzero_some_ne_zero k (fun i => v i.castSucc) j hf
      | false =>
          rw [hb] at hs
          change some (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = some p at hs
          have hp : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = p := Option.some.inj hs
          rw [← hp]
          exact intIsZero_false_ne hb

theorem findNonzero_none_all_zero : (k : Nat) → (v : Vec k) →
    findNonzero k v = none → ∀ j : Fin k, v j = 0
  | 0, _, _, j => Fin.elim0 j
  | k + 1, v, hn, j => by
      unfold findNonzero at hn
      cases hb : intIsZero (v ⟨k, Nat.lt_succ_self k⟩) with
      | false =>
          rw [hb] at hn
          change some (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = none at hn
          cases hn
      | true =>
          rw [hb] at hn
          change (match findNonzero k (fun i => v i.castSucc) with
            | none => none | some j' => some j'.castSucc) = none at hn
          cases hf : findNonzero k (fun i => v i.castSucc) with
          | some j' =>
              rw [hf] at hn
              cases hn
          | none =>
              cases nat_lt_or_ge j.val k with
              | inl hlt =>
                  have hj : j = (⟨j.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
                  rw [hj]
                  exact findNonzero_none_all_zero k (fun i => v i.castSucc) hf ⟨j.val, hlt⟩
              | inr hge =>
                  have hj : j = ⟨k, Nat.lt_succ_self k⟩ :=
                    Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ j.isLt) hge)
                  rw [hj]
                  exact intIsZero_true_eq hb

/-- Order-preserving injection `Fin n → Fin (n + 1)` skipping pivot index `p`. -/
def skipFin {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  match natDecLtSum j.val p.val with
  | PSum.inl _ => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_succ n)⟩
  | PSum.inr _ => ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

theorem skipFin_ne_pivot {n : Nat} (p : Fin (n + 1)) (j : Fin n) : skipFin p j ≠ p := by
  unfold skipFin
  cases natDecLtSum j.val p.val with
  | inl hlt =>
      intro h
      have hv : j.val = p.val := congrArg Fin.val h
      rw [hv] at hlt
      exact Nat.not_lt_of_ge (Nat.le_refl p.val) hlt
  | inr hge =>
      intro h
      have hv : j.val + 1 = p.val := congrArg Fin.val h
      have hlt : p.val < j.val + 1 := Nat.succ_le_succ hge
      rw [hv] at hlt
      exact Nat.not_lt_of_ge (Nat.le_refl p.val) hlt

theorem skipFin_last_eq_castSucc {n : Nat} (j : Fin n) :
    skipFin ⟨n, Nat.lt_succ_self n⟩ j = j.castSucc := by
  unfold skipFin
  cases natDecLtSum j.val n with
  | inl _ => exact Fin.ext rfl
  | inr hge => exact False.elim (Nat.not_lt_of_ge hge j.isLt)

theorem skipFin_val_lt {n : Nat} (p : Fin (n + 1)) (j : Fin n) (hlt : j.val < p.val) :
    (skipFin p j).val = j.val := by
  unfold skipFin
  cases natDecLtSum j.val p.val with
  | inl _ => rfl
  | inr hge => exact False.elim (Nat.not_lt_of_ge hge hlt)

theorem skipFin_val_ge {n : Nat} (p : Fin (n + 1)) (j : Fin n) (hge : p.val ≤ j.val) :
    (skipFin p j).val = j.val + 1 := by
  unfold skipFin
  cases natDecLtSum j.val p.val with
  | inl hlt => exact False.elim (Nat.not_lt_of_ge hge hlt)
  | inr _ => rfl

theorem skipFin_castSucc_last {n : Nat} (p : Fin (n + 1)) :
    skipFin p.castSucc ⟨n, Nat.lt_succ_self n⟩ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
  Fin.ext (skipFin_val_ge p.castSucc ⟨n, Nat.lt_succ_self n⟩ (Nat.le_of_succ_le_succ p.isLt))

theorem skipFin_castSucc_castSucc {n : Nat} (p : Fin (n + 1)) (j : Fin n) :
    skipFin p.castSucc j.castSucc = (skipFin p j).castSucc := by
  cases nat_lt_or_ge j.val p.val with
  | inl hlt =>
      apply Fin.ext
      exact Eq.trans (skipFin_val_lt p.castSucc j.castSucc hlt) (skipFin_val_lt p j hlt).symm
  | inr hge =>
      apply Fin.ext
      exact Eq.trans (skipFin_val_ge p.castSucc j.castSucc hge) (skipFin_val_ge p j hge).symm

/-- Exact pivot-splitting identity for finite integer sums:
`finSum (n + 1) f = f p + finSum n (fun j => f (skipFin p j))`. -/
theorem finSum_split_pivot : (n : Nat) → (f : Fin (n + 1) → Int) → (p : Fin (n + 1)) →
    finSum (n + 1) f = f p + finSum n (fun j => f (skipFin p j))
  | 0, f, p => by
      have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ p.isLt) (Nat.zero_le _))
      rw [hp]
      change 0 + f ⟨0, Nat.zero_lt_succ 0⟩ = f ⟨0, Nat.zero_lt_succ 0⟩ + 0
      rw [zzero_add, zadd_zero]
  | n + 1, f, p => by
      cases nat_lt_or_ge p.val (n + 1) with
      | inl hlt =>
          let p' : Fin (n + 1) := ⟨p.val, hlt⟩
          have hp : p = p'.castSucc := Fin.ext rfl
          rw [hp]
          have ih := finSum_split_pivot n (fun i => f i.castSucc) p'
          change finSum (n + 1) (fun i => f i.castSucc) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
            f p'.castSucc +
              (finSum n (fun j => f (skipFin p'.castSucc j.castSucc)) +
               f (skipFin p'.castSucc ⟨n, Nat.lt_succ_self n⟩))
          rw [ih, skipFin_castSucc_last p']
          have hc : finSum n (fun j => f (skipFin p'.castSucc j.castSucc)) =
              finSum n (fun j => f (skipFin p' j).castSucc) :=
            finSum_congr _ _ (fun j => congrArg f (skipFin_castSucc_castSucc p' j))
          rw [hc, zadd_assoc]
      | inr hge =>
          have hp : p = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ p.isLt) hge)
          rw [hp]
          change finSum (n + 1) (fun i => f i.castSucc) + f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
            f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + finSum (n + 1) (fun j => f (skipFin ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j))
          have hc : finSum (n + 1) (fun j => f (skipFin ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ j)) =
              finSum (n + 1) (fun i => f i.castSucc) :=
            finSum_congr _ _ (fun j => congrArg f (skipFin_last_eq_castSucc j))
          rw [hc, zadd_comm]

/-- Fraction-free integer row elimination at pivot `p` with pivot value `a = r0 p`. -/
def elimRow {n : Nat} (r0 row : Vec (n + 1)) (p : Fin (n + 1)) : Vec n :=
  fun j => r0 p * row (skipFin p j) - row p * r0 (skipFin p j)

/-- Fraction-free integer nullspace lift from reduced `u : Vec n` back to `Vec (n + 1)`. -/
def liftNullVec {n : Nat} (r0 : Vec (n + 1)) (p : Fin (n + 1)) (u : Vec n) : Vec (n + 1) :=
  fun k =>
    match natDecLtSum k.val p.val with
    | PSum.inl hlt =>
        r0 p * u ⟨k.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_succ_le_succ p.isLt)⟩
    | PSum.inr hge =>
        match natDecLtSum p.val k.val with
        | PSum.inl hgt =>
            r0 p * u ⟨k.val - 1, nat_sub_lt_of_lt_add (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le p.val)) hgt)
              (by rw [Nat.add_comm 1 n]; exact k.isLt)⟩
        | PSum.inr _ =>
            -(vDot (fun j => r0 (skipFin p j)) u)

theorem liftNullVec_at_pivot {n : Nat} (r0 : Vec (n + 1)) (p : Fin (n + 1)) (u : Vec n) :
    liftNullVec r0 p u p = -(vDot (fun j => r0 (skipFin p j)) u) := by
  unfold liftNullVec
  cases natDecLtSum p.val p.val with
  | inl hlt => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl p.val) hlt)
  | inr _ =>
      cases natDecLtSum p.val p.val with
      | inl hgt => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl p.val) hgt)
      | inr _ => rfl

theorem liftNullVec_at_skip {n : Nat} (r0 : Vec (n + 1)) (p : Fin (n + 1)) (u : Vec n) (j : Fin n) :
    liftNullVec r0 p u (skipFin p j) = r0 p * u j := by
  unfold liftNullVec
  cases nat_lt_or_ge j.val p.val with
  | inl hlt =>
      have hv : (skipFin p j).val = j.val := skipFin_val_lt p j hlt
      cases natDecLtSum (skipFin p j).val p.val with
      | inl _ => exact congrArg (fun x => r0 p * u x) (Fin.ext hv)
      | inr hge =>
          rw [hv] at hge
          exact False.elim (Nat.not_lt_of_ge hge hlt)
  | inr hge =>
      have hv : (skipFin p j).val = j.val + 1 := skipFin_val_ge p j hge
      cases natDecLtSum (skipFin p j).val p.val with
      | inl hlt =>
          rw [hv] at hlt
          exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hge (Nat.le_succ j.val)) hlt)
      | inr _ =>
          cases natDecLtSum p.val (skipFin p j).val with
          | inl _ =>
              have hsub : (skipFin p j).val - 1 = j.val := by
                rw [hv, Nat.add_comm j.val 1]
                exact nat_add_sub_cancel_left_pt 1 j.val
              exact congrArg (fun x => r0 p * u x) (Fin.ext hsub)
          | inr hle =>
              rw [hv] at hle
              exact False.elim (Nat.not_lt_of_ge hle (Nat.succ_le_succ hge))

theorem liftNullVec_orth_head {n : Nat} (r0 : Vec (n + 1)) (p : Fin (n + 1)) (u : Vec n) :
    vDot r0 (liftNullVec r0 p u) = 0 := by
  unfold vDot
  rw [finSum_split_pivot n (fun k => r0 k * liftNullVec r0 p u k) p, liftNullVec_at_pivot]
  have hrest : finSum n (fun j => r0 (skipFin p j) * liftNullVec r0 p u (skipFin p j)) =
      r0 p * vDot (fun j => r0 (skipFin p j)) u := by
    unfold vDot
    rw [finSum_congr _ (fun j => r0 p * (r0 (skipFin p j) * u j)) (fun j => by
      rw [liftNullVec_at_skip, ← zmul_assoc, zmul_comm (r0 (skipFin p j)) (r0 p), zmul_assoc]),
      finSum_scale]
  rw [hrest, zmul_neg, zadd_comm, zadd_neg_cancel]

theorem liftNullVec_orth_row {n : Nat} (r0 row : Vec (n + 1)) (p : Fin (n + 1)) (u : Vec n)
    (hred : vDot (elimRow r0 row p) u = 0) :
    vDot row (liftNullVec r0 p u) = 0 := by
  unfold vDot
  rw [finSum_split_pivot n (fun k => row k * liftNullVec r0 p u k) p, liftNullVec_at_pivot]
  have h1 : row p * -(vDot (fun j => r0 (skipFin p j)) u) =
      -(finSum n (fun j => (row p * r0 (skipFin p j)) * u j)) := by
    unfold vDot
    rw [zmul_neg, ← finSum_scale,
        finSum_congr _ (fun j => (row p * r0 (skipFin p j)) * u j) (fun j => (zmul_assoc _ _ _).symm)]
  have h2 : finSum n (fun j => row (skipFin p j) * liftNullVec r0 p u (skipFin p j)) =
      finSum n (fun j => (r0 p * row (skipFin p j)) * u j) :=
    finSum_congr _ _ (fun j => by
      rw [liftNullVec_at_skip, ← zmul_assoc, zmul_comm (row (skipFin p j)) (r0 p)])
  rw [h1, h2, zadd_comm, ← zsub_eq, ← finSum_sub]
  have h3 : finSum n (fun j => (r0 p * row (skipFin p j)) * u j - (row p * r0 (skipFin p j)) * u j) =
      vDot (elimRow r0 row p) u := by
    unfold vDot elimRow
    exact finSum_congr _ _ (fun j => (zsub_mul _ _ _).symm)
  rw [h3, hred]

/-- UNIVERSAL CONSTRUCTIVE NULLSPACE THEOREM (Exact Fraction-Free Gaussian Elimination):
Whenever `m < n`, EVERY `m × n` integer calibration matrix `C` admits an explicit nonzero
integer nullspace vector `v ∈ Z^n` orthogonal to ALL `m` calibration rows! -/
theorem exists_nonzero_nullvec_of_rows_lt_cols :
    (m n : Nat) → m < n → (C : Fin m → Vec n) →
      ∃ v : Vec n, (∃ j : Fin n, v j ≠ 0) ∧ (∀ i : Fin m, vDot (C i) v = 0)
  | 0, 0, hlt, _ => False.elim (Nat.not_lt_zero 0 hlt)
  | 0, n + 1, _, _ =>
      ⟨fun j => if j.val == 0 then 1 else 0,
       ⟨⟨0, Nat.zero_lt_succ n⟩, fun h => Nat.noConfusion (Int.ofNat.inj h)⟩,
       fun i => Fin.elim0 i⟩
  | m + 1, 0, hlt, _ => False.elim (Nat.not_lt_zero (m + 1) hlt)
  | m + 1, n + 1, hlt, C => by
      let r0 : Vec (n + 1) := C ⟨0, Nat.zero_lt_succ m⟩
      cases hf : findNonzero (n + 1) r0 with
      | none =>
          have hall0 : ∀ j : Fin (n + 1), r0 j = 0 := findNonzero_none_all_zero (n + 1) r0 hf
          have hlt' : m < n + 1 := Nat.lt_trans (Nat.lt_succ_self m) hlt
          let Ctail : Fin m → Vec (n + 1) := fun i => C ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          cases exists_nonzero_nullvec_of_rows_lt_cols m (n + 1) hlt' Ctail with
          | intro v hv =>
              refine ⟨v, hv.1, ?_⟩
              intro i
              cases hi : i.val with
              | zero =>
                  have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
                  rw [hi0]
                  change vDot r0 v = 0
                  unfold vDot
                  rw [finSum_congr _ (fun _ => 0) (fun j => by rw [hall0 j, zzero_mul]), finSum_zero]
              | succ k =>
                  have hklt : k < m := by
                    have his := i.isLt
                    rw [hi] at his
                    exact Nat.le_of_succ_le_succ his
                  have hiseq : i = ⟨k + 1, Nat.succ_lt_succ hklt⟩ := Fin.ext hi
                  rw [hiseq]
                  exact hv.2 ⟨k, hklt⟩
      | some p =>
          have hap : r0 p ≠ 0 := findNonzero_some_ne_zero (n + 1) r0 p hf
          have hlt' : m < n := Nat.le_of_succ_le_succ hlt
          let Cred : Fin m → Vec n :=
            fun i => elimRow r0 (C ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) p
          cases exists_nonzero_nullvec_of_rows_lt_cols m n hlt' Cred with
          | intro u hu =>
              cases hu.1 with | intro j0 hj0 =>
              refine ⟨liftNullVec r0 p u, ?_, ?_⟩
              · refine ⟨skipFin p j0, ?_⟩
                rw [liftNullVec_at_skip]
                exact zmul_ne_zero hap hj0
              · intro i
                cases hi : i.val with
                | zero =>
                    have hi0 : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi
                    rw [hi0]
                    exact liftNullVec_orth_head r0 p u
                | succ k =>
                    have hklt : k < m := by
                      have his := i.isLt
                      rw [hi] at his
                      exact Nat.le_of_succ_le_succ his
                    have hiseq : i = ⟨k + 1, Nat.succ_lt_succ hklt⟩ := Fin.ext hi
                    rw [hiseq]
                    exact liftNullVec_orth_row r0 (C ⟨k + 1, Nat.succ_lt_succ hklt⟩) p u (hu.2 ⟨k, hklt⟩)

/-- Rank-1 adversarial perturbation matrix placing `s · v^T` on row `0` and `0` elsewhere. -/
def hiddenEvalDelta {M K : Nat} (s : Int) (v : Vec K) : Mat M K :=
  fun r k => if r.val == 0 then s * v k else 0

theorem hiddenEvalDelta_invisible_on_orth {M K : Nat} (s : Int) (v x : Vec K)
    (horth : vDot x v = 0) (r : Fin M) :
    matVec (hiddenEvalDelta (M := M) s v) x r = 0 := by
  unfold matVec hiddenEvalDelta
  cases hb : (r.val == 0) with
  | true =>
      change vDot (fun k => if true then s * v k else 0) x = 0
      change vDot (vScale s v) x = 0
      rw [vDot_scale_left, vDot_comm v x, horth, zmul_zero]
  | false =>
      change vDot (fun k => if false then s * v k else 0) x = 0
      change vDot (vZero K) x = 0
      rw [vDot_zero_left]

/-- OBSTRUCTION DUALITY THEOREM — PART A (`PC-WSC-Seq` `OVERFIT_OBSTRUCTION`):
Whenever `N_cal < K` (and `M ≥ 1`), for EVERY calibration set `C : Fin N_cal → Vec K` and
EVERY target eval-drift threshold `B ≥ 0`, there exists a weight perturbation `ΔW : Mat M K`
and a held-out eval input `x_eval : Vec K` such that:
(1) `ΔW` is IDENTICALLY invisible on every calibration sample (`matVec ΔW (C i) = 0`), AND
(2) held-out eval output squared norm strictly exceeds `B` (`B + 1 ≤ vNormSq (matVec ΔW x_eval)`)! -/
theorem overfit_obstruction_duality_underdetermined {Ncal K M : Nat}
    (hlt : Ncal < K) (hM : 0 < M) (C : Fin Ncal → Vec K) (B : Int) (hB : 0 ≤ B) :
    ∃ (ΔW : Mat M K) (xEval : Vec K),
      (∀ (i : Fin Ncal) (r : Fin M), matVec ΔW (C i) r = 0) ∧
      (B + 1 ≤ vNormSq (matVec ΔW xEval)) := by
  cases exists_nonzero_nullvec_of_rows_lt_cols Ncal K hlt C with
  | intro v hv =>
      cases hv.1 with | intro j0 hj0 =>
      refine ⟨hiddenEvalDelta (M := M) (B + 1) v, v, ?_, ?_⟩
      · intro i r
        exact hiddenEvalDelta_invisible_on_orth (B + 1) v (C i) (hv.2 i) r
      · have hvnorm : 1 ≤ vNormSq v := vNormSq_pos_of_ne_zero v j0 hj0
        have hrow0 : matVec (hiddenEvalDelta (M := M) (B + 1) v) v ⟨0, hM⟩ = (B + 1) * vNormSq v := by
          unfold matVec hiddenEvalDelta vNormSq
          change vDot (vScale (B + 1) v) v = (B + 1) * vDot v v
          exact vDot_scale_left (B + 1) v v
        have hB1 : 1 ≤ B + 1 := by
          have h := zle_add_right 1 hB
          rw [zzero_add] at h
          exact h
        have h0B1 : 0 ≤ B + 1 := zle_trans (Int.NonNeg.mk 1) hB1
        have hge : B + 1 ≤ (B + 1) * vNormSq v := by
          have m := zmul_le_mul_of_nonneg_left h0B1 hvnorm
          rw [zmul_one] at m
          exact m
        have hsq : B + 1 ≤ ((B + 1) * vNormSq v) * ((B + 1) * vNormSq v) := by
          have h0y : 0 ≤ (B + 1) * vNormSq v := zle_trans h0B1 hge
          have h1y : 1 ≤ (B + 1) * vNormSq v := zle_trans hB1 hge
          have m := zmul_le_mul_of_nonneg_left h0y h1y
          rw [zmul_one] at m
          exact zle_trans hge m
        have hterm : (matVec (hiddenEvalDelta (M := M) (B + 1) v) v ⟨0, hM⟩) *
            (matVec (hiddenEvalDelta (M := M) (B + 1) v) v ⟨0, hM⟩) ≤
            vNormSq (matVec (hiddenEvalDelta (M := M) (B + 1) v) v) := by
          unfold vNormSq vDot
          exact finSum_ge_term
            (fun r => matVec (hiddenEvalDelta (M := M) (B + 1) v) v r *
              matVec (hiddenEvalDelta (M := M) (B + 1) v) v r)
            (fun r => zsq_nonneg _) ⟨0, hM⟩
        rw [hrow0] at hterm
        exact zle_trans hsq hterm

/-- Exact integer full-rank calibration certificate: `R · C = s · I_K` with `s ≠ 0`. -/
structure FullRankCalCert {Ncal K : Nat} (C : Fin Ncal → Vec K) where
  R   : Fin K → Vec Ncal
  s   : Int
  hs  : s ≠ 0
  inv : ∀ (k j : Fin K), vDot (R k) (fun i => C i j) = if Nat.beq k.val j.val then s else 0

theorem finSum_swap_comm : (m n : Nat) → (f : Fin m → Fin n → Int) →
    finSum m (fun i => finSum n (fun j => f i j)) =
      finSum n (fun j => finSum m (fun i => f i j))
  | 0, n, _ => by
      change 0 = finSum n (fun _ => 0)
      rw [finSum_zero]
  | m + 1, n, f => by
      change finSum m (fun i => finSum n (fun j => f i.castSucc j)) +
        finSum n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j) =
        finSum n (fun j => finSum m (fun i => f i.castSucc j) + f ⟨m, Nat.lt_succ_self m⟩ j)
      rw [finSum_swap_comm m n (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_kronecker_delta : (K : Nat) → (w : Vec K) → (s : Int) → (k : Fin K) →
    finSum K (fun j => w j * (if Nat.beq k.val j.val then s else 0)) = w k * s
  | 0, _, _, k => Fin.elim0 k
  | K + 1, w, s, k => by
      unfold finSum
      cases nat_lt_or_ge k.val K with
      | inl hlt =>
          have hne : Nat.beq k.val K = false := by
            cases hb : Nat.beq k.val K with
            | false => rfl
            | true =>
                have heq : k.val = K := nat_beq_true_eq_fn k.val K hb
                rw [heq] at hlt
                exact False.elim (Nat.not_lt_of_ge (Nat.le_refl K) hlt)
          change finSum K (fun j => w j.castSucc * (if Nat.beq k.val j.val then s else 0)) +
            w ⟨K, Nat.lt_succ_self K⟩ * (if Nat.beq k.val K then s else 0) = w k * s
          rw [hne]
          change finSum K (fun j => w j.castSucc * (if Nat.beq k.val j.val then s else 0)) +
            w ⟨K, Nat.lt_succ_self K⟩ * 0 = w k * s
          rw [zmul_zero, zadd_zero]
          have hrec := finSum_kronecker_delta K (fun j => w j.castSucc) s ⟨k.val, hlt⟩
          have hk : (⟨k.val, hlt⟩ : Fin K).castSucc = k := Fin.ext rfl
          rw [hk] at hrec
          exact hrec
      | inr hge =>
          have hk : k = ⟨K, Nat.lt_succ_self K⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ k.isLt) hge)
          rw [hk]
          have hzero : finSum K (fun j => w j.castSucc * (if Nat.beq K j.val then s else 0)) = 0 := by
            rw [finSum_congr _ (fun _ => 0) (fun j => by
              have hne : Nat.beq K j.val = false := by
                cases hb : Nat.beq K j.val with
                | false => rfl
                | true =>
                    have heq : K = j.val := nat_beq_true_eq_fn K j.val hb
                    have hltK : K < K := Eq.rec (motive := fun x _ => x < K) j.isLt heq.symm
                    exact False.elim (Nat.not_lt_of_ge (Nat.le_refl K) hltK)
              rw [hne]
              exact zmul_zero _), finSum_zero]
          have heqK : Nat.beq K K = true := nat_beq_self_fn K
          change finSum K (fun j => w j.castSucc * (if Nat.beq K j.val then s else 0)) +
            w ⟨K, Nat.lt_succ_self K⟩ * (if Nat.beq K K then s else 0) = w ⟨K, Nat.lt_succ_self K⟩ * s
          rw [hzero, zzero_add, heqK]
          rfl

theorem zmul_eq_zero_elim {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | ofNat m =>
      cases m with
      | zero => exact Or.inl rfl
      | succ m =>
          cases b with
          | ofNat n =>
              cases n with
              | zero => exact Or.inr rfl
              | succ n =>
                  have hm := Int.ofNat.inj h
                  rw [Nat.mul_succ, Nat.add_succ] at hm
                  exact False.elim (Nat.noConfusion hm)
          | negSucc n =>
              have hm : Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 := h
              rw [Nat.mul_succ, Nat.add_succ] at hm
              exact False.elim (Int.noConfusion hm)
  | negSucc m =>
      cases b with
      | ofNat n =>
          cases n with
          | zero => exact Or.inr rfl
          | succ n =>
              have hm : Int.negOfNat ((m + 1) * (n + 1)) = Int.ofNat 0 := h
              rw [Nat.mul_succ, Nat.add_succ] at hm
              exact False.elim (Int.noConfusion hm)
      | negSucc n =>
          have hm := Int.ofNat.inj h
          rw [Nat.mul_succ, Nat.add_succ] at hm
          exact False.elim (Nat.noConfusion hm)

/-- OBSTRUCTION DUALITY THEOREM — PART B (Full-Rank Certification Blocks Hidden Drift):
When `C` carries a `FullRankCalCert`, ANY perturbation `ΔW` invisible on `cal`
MUST vanish identically (`ΔW = 0`), forcing zero eval drift on EVERY held-out input `xEval`! -/
theorem overfit_obstruction_duality_fullrank {Ncal K M : Nat}
    (C : Fin Ncal → Vec K) (cert : FullRankCalCert C) (ΔW : Mat M K)
    (hcal : ∀ (i : Fin Ncal) (r : Fin M), matVec ΔW (C i) r = 0) :
    (∀ (r : Fin M) (k : Fin K), ΔW r k = 0) ∧
    (∀ (xEval : Vec K) (r : Fin M), matVec ΔW xEval r = 0) := by
  have hzero : ∀ (r : Fin M) (k : Fin K), ΔW r k = 0 := by
    intro r k
    have hsum0 : finSum Ncal (fun i => cert.R k i * vDot (ΔW r) (C i)) = 0 := by
      rw [finSum_congr _ (fun _ => 0) (fun i => by
        rw [show vDot (ΔW r) (C i) = 0 from hcal i r, zmul_zero]), finSum_zero]
    have hswap : finSum Ncal (fun i => cert.R k i * vDot (ΔW r) (C i)) =
        finSum K (fun j => ΔW r j * vDot (cert.R k) (fun i => C i j)) := by
      unfold vDot
      have hL : finSum Ncal (fun i => cert.R k i * finSum K (fun j => ΔW r j * C i j)) =
          finSum Ncal (fun i => finSum K (fun j => cert.R k i * (ΔW r j * C i j))) :=
        finSum_congr _ _ (fun i => (finSum_scale (cert.R k i) _).symm)
      have hR : finSum K (fun j => ΔW r j * finSum Ncal (fun i => cert.R k i * C i j)) =
          finSum K (fun j => finSum Ncal (fun i => cert.R k i * (ΔW r j * C i j))) :=
        finSum_congr _ _ (fun j => by
          rw [← finSum_scale]
          exact finSum_congr _ _ (fun i => by
            rw [← zmul_assoc, zmul_comm (ΔW r j) (cert.R k i), zmul_assoc]))
      rw [hL, hR, finSum_swap_comm]
    rw [hswap] at hsum0
    have hkr : finSum K (fun j => ΔW r j * vDot (cert.R k) (fun i => C i j)) = ΔW r k * cert.s := by
      rw [finSum_congr _ (fun j => ΔW r j * (if Nat.beq k.val j.val then cert.s else 0))
        (fun j => congrArg (fun z => ΔW r j * z) (cert.inv k j))]
      exact finSum_kronecker_delta K (ΔW r) cert.s k
    rw [hkr] at hsum0
    cases zmul_eq_zero_elim hsum0 with
    | inl hw => exact hw
    | inr hs0 => exact False.elim (cert.hs hs0)
  refine ⟨hzero, ?_⟩
  intro xEval r
  unfold matVec vDot
  rw [finSum_congr _ (fun _ => 0) (fun k => by rw [hzero r k, zzero_mul]), finSum_zero]

/-- Concrete under-determined calibration witness (`N_cal = 2 < K = 3`):
`C_0 = [1, 1, 0]`, `C_1 = [0, 1, 1]`, null vector `v = [1, -1, 1]`. -/
def calMat2x3 : Fin 2 → Vec 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 1 | 0, _ => 0
  | _, 0 => 0 | _, 1 => 1 | _, _ => 1

def nullVec3 : Vec 3 := fun j => match j.val with | 0 => 1 | 1 => -1 | _ => 1

theorem concrete_2x3_cal_nullvec_invisible :
    vDot (calMat2x3 ⟨0, Nat.zero_lt_succ 1⟩) nullVec3 = 0 ∧
    vDot (calMat2x3 ⟨1, Nat.lt_succ_self 1⟩) nullVec3 = 0 ∧
    nullVec3 ⟨0, Nat.zero_lt_succ 2⟩ ≠ 0 :=
  ⟨rfl, rfl, fun h => Nat.noConfusion (Int.ofNat.inj h)⟩

theorem concrete_2x3_eval_blowup_witness :
    (∀ (i : Fin 2) (r : Fin 2), matVec (hiddenEvalDelta (M := 2) 101 nullVec3) (calMat2x3 i) r = 0) ∧
    vNormSq (matVec (hiddenEvalDelta (M := 2) 101 nullVec3) nullVec3) = 91809 ∧
    101 ≤ vNormSq (matVec (hiddenEvalDelta (M := 2) 101 nullVec3) nullVec3) := by
  refine ⟨?_, rfl, Int.NonNeg.mk 91708⟩
  intro i r
  have horth : vDot (calMat2x3 i) nullVec3 = 0 := by
    cases hi : i.val with
    | zero =>
        have hi0 : i = ⟨0, Nat.zero_lt_succ 1⟩ := Fin.ext hi
        rw [hi0]; rfl
    | succ k =>
        have his : k + 1 < 2 := by rw [← hi]; exact i.isLt
        have hk : k = 0 := Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ his)) (Nat.zero_le k)
        have hi1 : i = ⟨1, Nat.lt_succ_self 1⟩ := Fin.ext (Eq.trans hi (congrArg Nat.succ hk))
        rw [hi1]; rfl
  exact hiddenEvalDelta_invisible_on_orth 101 nullVec3 (calMat2x3 i) horth r

/-- Concrete full-rank calibration witness (`N_cal = 3 = K = 3`, identity basis `I_3`):
proves every `cal`-invisible perturbation vanishes identically on ALL held-out eval inputs. -/
def calMat3x3Id : Fin 3 → Vec 3 := fun i j => if i.val == j.val then 1 else 0

def cert3x3Id : FullRankCalCert calMat3x3Id where
  R   := calMat3x3Id
  s   := 1
  hs  := fun h => Nat.noConfusion (Int.ofNat.inj h)
  inv := by
    intro k j
    have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by
      cases h0 : k.val with
      | zero => exact Or.inl rfl
      | succ k1 =>
          cases h1 : k1 with
          | zero => exact Or.inr (Or.inl rfl)
          | succ k2 =>
              have hkis : k2 + 1 + 1 < 3 := by rw [← h1, ← h0]; exact k.isLt
              have hk2 : k2 = 0 := Nat.le_antisymm
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hkis))) (Nat.zero_le k2)
              rw [hk2]
              exact Or.inr (Or.inr rfl)
    have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      cases h0 : j.val with
      | zero => exact Or.inl rfl
      | succ j1 =>
          cases h1 : j1 with
          | zero => exact Or.inr (Or.inl rfl)
          | succ j2 =>
              have hjis : j2 + 1 + 1 < 3 := by rw [← h1, ← h0]; exact j.isLt
              have hj2 : j2 = 0 := Nat.le_antisymm
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hjis))) (Nat.zero_le j2)
              rw [hj2]
              exact Or.inr (Or.inr rfl)
    cases hk with
    | inl hk0 =>
        have hkeq : k = ⟨0, Nat.zero_lt_succ 2⟩ := Fin.ext hk0
        rw [hkeq]
        cases hj with
        | inl hj0 => have hjeq : j = ⟨0, Nat.zero_lt_succ 2⟩ := Fin.ext hj0; rw [hjeq]; rfl
        | inr hj12 =>
            cases hj12 with
            | inl hj1 => have hjeq : j = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := Fin.ext hj1; rw [hjeq]; rfl
            | inr hj2 => have hjeq : j = ⟨2, Nat.lt_succ_self 2⟩ := Fin.ext hj2; rw [hjeq]; rfl
    | inr hk12 =>
        cases hk12 with
        | inl hk1 =>
            have hkeq : k = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := Fin.ext hk1
            rw [hkeq]
            cases hj with
            | inl hj0 => have hjeq : j = ⟨0, Nat.zero_lt_succ 2⟩ := Fin.ext hj0; rw [hjeq]; rfl
            | inr hj12 =>
                cases hj12 with
                | inl hj1 => have hjeq : j = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := Fin.ext hj1; rw [hjeq]; rfl
                | inr hj2 => have hjeq : j = ⟨2, Nat.lt_succ_self 2⟩ := Fin.ext hj2; rw [hjeq]; rfl
        | inr hk2 =>
            have hkeq : k = ⟨2, Nat.lt_succ_self 2⟩ := Fin.ext hk2
            rw [hkeq]
            cases hj with
            | inl hj0 => have hjeq : j = ⟨0, Nat.zero_lt_succ 2⟩ := Fin.ext hj0; rw [hjeq]; rfl
            | inr hj12 =>
                cases hj12 with
                | inl hj1 => have hjeq : j = ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := Fin.ext hj1; rw [hjeq]; rfl
                | inr hj2 => have hjeq : j = ⟨2, Nat.lt_succ_self 2⟩ := Fin.ext hj2; rw [hjeq]; rfl

theorem concrete_3x3_fullrank_blocks_drift (ΔW : Mat 2 3)
    (hcal : ∀ (i : Fin 3) (r : Fin 2), matVec ΔW (calMat3x3Id i) r = 0)
    (xEval : Vec 3) (r : Fin 2) :
    matVec ΔW xEval r = 0 :=
  (overfit_obstruction_duality_fullrank calMat3x3Id cert3x3Id ΔW hcal).2 xEval r

end Ground0PCWSCFunctor
