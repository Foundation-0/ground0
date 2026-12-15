/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.Defs
public import BarbaDyadic.BarbaFrame.Results
public import BarbaDyadic.BarbaFrame.Equality
public import BarbaDyadic.BarbaFrame.Boundary
public import BarbaDyadic.BarbaFrame.Uniqueness

@[expose] public section

/-!
# Zero-Axiom Bridge between `BarbaDyadic` Public Definitions and `BarbaFrame`

Establishes constructive (`[]` axioms) equivalences between the `Nat`-indexed integer definitions
in `BarbaDyadic.Defs` and the list-enumerated operators in `BarbaDyadic.BarbaFrame`, and proves
all seventeen headline theorems exported by `Solution.lean`.
-/

namespace BarbaDyadicBridge

open BarbaDyadic CoreInit

/-! ### Part 1: Canonical `rangeList` and Exact Operator Identities -/

/-- Canonical duplicate-free enumeration `[n - 1, …, 0]` of `{0, …, n - 1}`. -/
def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeList n

private theorem rangeList_length : ∀ n : Nat, (rangeList n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (rangeList_length n)

private theorem nat_lt_succ_self (n : Nat) : n < n + 1 :=
  Nat.le_refl (n + 1)

private theorem nat_lt_succ_of_lt {a b : Nat} (h : a < b) : a < b + 1 :=
  Nat.le_succ_of_le h

private theorem nat_lt_of_lt_succ_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  match nat_lt_or_ge_af a b with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (hne (Nat.le_antisymm (Nat.le_of_succ_le_succ h) hge))

private theorem mem_rangeList_of_lt : ∀ {n i : Nat}, i < n → i ∈ rangeList n
  | 0, i, h => False.elim (Nat.not_lt_zero i h)
  | n + 1, i, h =>
    match Nat.decEq i n with
    | isTrue he => he ▸ List.Mem.head _
    | isFalse hne => List.Mem.tail _ (mem_rangeList_of_lt (nat_lt_of_lt_succ_ne h hne))

private theorem lt_of_mem_rangeList : ∀ {n i : Nat}, i ∈ rangeList n → i < n
  | 0, _, h => nomatch h
  | n + 1, i, h => by
    cases h with
    | head => exact nat_lt_succ_self n
    | tail _ ht => exact nat_lt_succ_of_lt (lt_of_mem_rangeList ht)

private theorem simple_rangeList : ∀ n : Nat, BarbaFrame.Simple (rangeList n)
  | 0 => True.intro
  | n + 1 => ⟨fun h => Nat.lt_irrefl n (lt_of_mem_rangeList h), simple_rangeList n⟩

private theorem sum_rangeList (n : Nat) (f : Nat → Int) :
    BarbaFrame.sum (rangeList n) f = sumRange n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f n + BarbaFrame.sum (rangeList n) f = sumRange n f + f n
    rw [ih, zadd_comm]

private theorem dot_rangeList (n : Nat) (f g : Nat → Int) :
    BarbaFrame.dot (rangeList n) f g = dotRange n f g :=
  sum_rangeList n (fun j => f j * g j)

private theorem parity_rangeList (n : Nat) (f : Nat → Int) :
    BarbaFrame.parity (rangeList n) f = prodRange n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f n * BarbaFrame.parity (rangeList n) f = prodRange n f * f n
    rw [ih, zmul_comm]

private theorem orientation_eq : ∀ z : Int, BarbaFrame.orientation z = orientation z
  | .ofNat _ => rfl
  | .negSucc _ => rfl

private theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ j, j < n → f j = g j) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg2 (· + ·) (ih (fun j hj => h j (nat_lt_succ_of_lt hj)))
      (h n (nat_lt_succ_self n))

private theorem sumRange_succ_shift (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun j => f (j + 1)) := by
  induction n with
  | zero =>
    change (0 : Int) + f 0 = f 0 + 0
    rw [zzero_add, zadd_zero]
  | succ n ih =>
    change sumRange (n + 1) f + f (n + 1) =
      f 0 + (sumRange n (fun j => f (j + 1)) + f (n + 1))
    rw [ih, zadd_assoc]

/-! ### Part 2: Indexing Arbitrary Simple Lists into `{0, …, m - 1}` -/

private def nthOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthOpt xs k

private theorem nthOpt_lt {α : Type} :
    ∀ (xs : List α) {i : Nat}, i < xs.length → ∃ x, nthOpt xs i = some x ∧ x ∈ xs
  | [], i, h => False.elim (Nat.not_lt_zero i h)
  | x :: _, 0, _ => ⟨x, rfl, .head _⟩
  | _ :: xs, _ + 1, h =>
    match nthOpt_lt xs (Nat.le_of_succ_le_succ h) with
    | ⟨y, hy, hmem⟩ => ⟨y, hy, .tail _ hmem⟩

private theorem nthOpt_mem {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α}, nthOpt xs i = some x → x ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => Option.some.inj h ▸ .head _
  | _ :: xs, i + 1, x, h => .tail _ (nthOpt_mem (xs := xs) (i := i) (x := x) h)

private theorem nthOpt_inj {α : Type} :
    ∀ {xs : List α}, BarbaFrame.Simple xs →
      ∀ {i k : Nat} {x y : α}, nthOpt xs i = some x → nthOpt xs k = some y → i ≠ k → x ≠ y
  | [], _, _, _, _, _, hi, _, _ => nomatch hi
  | _ :: xs, hs, i, k, _, _, hi, hk, hne =>
    match i with
    | 0 =>
      match k with
      | 0 => False.elim (hne rfl)
      | _ + 1 => fun he => hs.left ((Option.some.inj hi).trans he ▸ nthOpt_mem hk)
    | _ + 1 =>
      match k with
      | 0 => fun he => hs.left (((Option.some.inj hk).trans he.symm) ▸ nthOpt_mem hi)
      | _ + 1 => nthOpt_inj (xs := xs) hs.right hi hk (fun he => hne (congrArg Nat.succ he))

private def optLookup {α β : Type} (X : α → β → Int) (oa : Option α) (ob : Option β) : Int :=
  match oa with
  | some a =>
    match ob with
    | some b => X a b
    | none => 1
  | none => 1

private theorem sumRange_nthOpt {α : Type} (xs : List α) (f : α → Int) (g : Nat → Int)
    (h : ∀ i, i < xs.length → ∀ x, nthOpt xs i = some x → g i = f x) :
    sumRange xs.length g = BarbaFrame.sum xs f := by
  induction xs generalizing g with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons, sumRange_succ_shift, h 0 (Nat.succ_pos _) a rfl, BarbaFrame.sum]
    exact congrArg (f a + ·)
      (ih (fun j => g (j + 1)) (fun j hj x hx => h (j + 1) (Nat.succ_lt_succ hj) x hx))

/-! ### Part 3: Constructive Equivalence of `Realizes`, `Sharp`, and `HasBarba` -/

private theorem realizes_to_barbaFrame {n m : Nat} (h : Realizes n m) :
    BarbaFrame.Realizes n m := by
  obtain ⟨X, hs, hp⟩ := h
  refine ⟨Nat, Nat, rangeList m, rangeList n, X, inferInstance, inferInstance,
    rangeList_length n, rangeList_length m, simple_rangeList m, simple_rangeList n, ?_, ?_⟩
  · intro i hi j hj
    exact hs i (lt_of_mem_rangeList hi) j (lt_of_mem_rangeList hj)
  · intro i hi k hk hne
    rw [dot_rangeList]
    exact hp i (lt_of_mem_rangeList hi) k (lt_of_mem_rangeList hk) hne

private theorem realizes_of_barbaFrame {n m : Nat} (h : BarbaFrame.Realizes n m) :
    Realizes n m := by
  obtain ⟨α, β, rs, cs, X, _, _, hc, hr, sr, sc, hs, hp⟩ := h
  let X' : Nat → Nat → Int := fun i j => optLookup X (nthOpt rs i) (nthOpt cs j)
  refine ⟨X', ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨r, hrn, hrm⟩ := nthOpt_lt rs (hr.symm ▸ hi)
    obtain ⟨c, hcn, hcm⟩ := nthOpt_lt cs (hc.symm ▸ hj)
    change Sign (optLookup X (nthOpt rs i) (nthOpt cs j))
    rw [hrn, hcn]
    exact hs r hrm c hcm
  · intro i hi k hk hne
    obtain ⟨ri, hrin, hrim⟩ := nthOpt_lt rs (hr.symm ▸ hi)
    obtain ⟨rk, hrkn, hrkm⟩ := nthOpt_lt rs (hr.symm ▸ hk)
    have hneq : ri ≠ rk := nthOpt_inj sr hrin hrkn hne
    have hdot : dotRange n (X' i) (X' k) = BarbaFrame.dot cs (X ri) (X rk) := by
      rw [← hc]
      exact sumRange_nthOpt cs (fun c => X ri c * X rk c) (fun j => X' i j * X' k j)
        (fun j _ c hcn => by
          change optLookup X (nthOpt rs i) (nthOpt cs j) *
            optLookup X (nthOpt rs k) (nthOpt cs j) = _
          rw [hrin, hrkn, hcn]; rfl)
    rw [hdot]
    exact hp ri hrim rk hrkm hneq

theorem realizes_iff {n m : Nat} : Realizes n m ↔ BarbaFrame.Realizes n m :=
  ⟨realizes_to_barbaFrame, realizes_of_barbaFrame⟩

theorem sharp_iff {n m : Nat} : Sharp n m ↔ BarbaFrame.Sharp n m :=
  ⟨fun ⟨hr, hmax⟩ => ⟨realizes_to_barbaFrame hr, fun _ hl => hmax _ (realizes_of_barbaFrame hl)⟩,
   fun ⟨hr, hmax⟩ => ⟨realizes_of_barbaFrame hr, fun _ hl => hmax _ (realizes_to_barbaFrame hl)⟩⟩

private theorem hasBarba_to_barbaFrame {n : Nat} (h : HasBarba n) :
    BarbaFrame.HasBarba n := by
  obtain ⟨Y, e, hs, he, hdot⟩ := h
  refine ⟨Nat, Nat, rangeList (n + 1), rangeList n, Y, e, inferInstance, inferInstance,
    rangeList_length n, rangeList_length (n + 1), simple_rangeList (n + 1), simple_rangeList n,
    ?_, ?_, ?_⟩
  · intro i hi j hj
    exact hs i (lt_of_mem_rangeList hi) j (lt_of_mem_rangeList hj)
  · intro i hi
    exact he i (lt_of_mem_rangeList hi)
  · intro i hi k hk hne
    rw [dot_rangeList]
    exact hdot i (lt_of_mem_rangeList hi) k (lt_of_mem_rangeList hk) hne

private theorem hasBarba_of_barbaFrame {n : Nat} (h : BarbaFrame.HasBarba n) :
    HasBarba n := by
  obtain ⟨α, β, rs, cs, Y, e, _, _, hc, hr, sr, sc, hs, he, hdot⟩ := h
  let Y' : Nat → Nat → Int := fun i j => optLookup Y (nthOpt rs i) (nthOpt cs j)
  let e' : Nat → Int := fun i =>
    match nthOpt rs i with
    | some r => e r
    | none => 1
  refine ⟨Y', e', ?_, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨r, hrn, hrm⟩ := nthOpt_lt rs (hr.symm ▸ hi)
    obtain ⟨c, hcn, hcm⟩ := nthOpt_lt cs (hc.symm ▸ hj)
    change Sign (optLookup Y (nthOpt rs i) (nthOpt cs j))
    rw [hrn, hcn]
    exact hs r hrm c hcm
  · intro i hi
    obtain ⟨r, hrn, hrm⟩ := nthOpt_lt rs (hr.symm ▸ hi)
    change Sign (match nthOpt rs i with | some r => e r | none => 1)
    rw [hrn]
    exact he r hrm
  · intro i hi k hk hne
    obtain ⟨ri, hrin, hrim⟩ := nthOpt_lt rs (hr.symm ▸ hi)
    obtain ⟨rk, hrkn, hrkm⟩ := nthOpt_lt rs (hr.symm ▸ hk)
    have hneq : ri ≠ rk := nthOpt_inj sr hrin hrkn hne
    have hdotEq : dotRange n (Y' i) (Y' k) = BarbaFrame.dot cs (Y ri) (Y rk) := by
      rw [← hc]
      exact sumRange_nthOpt cs (fun c => Y ri c * Y rk c) (fun j => Y' i j * Y' k j)
        (fun j _ c hcn => by
          change optLookup Y (nthOpt rs i) (nthOpt cs j) *
            optLookup Y (nthOpt rs k) (nthOpt cs j) = _
          rw [hrin, hrkn, hcn]; rfl)
    have heEq : e' i * e' k = e ri * e rk := by
      change (match nthOpt rs i with | some r => e r | none => 1) *
        (match nthOpt rs k with | some r => e r | none => 1) = _
      rw [hrin, hrkn]
    rw [hdotEq, heEq]
    exact hdot ri hrim rk hrkm hneq

theorem hasBarba_iff {n : Nat} : HasBarba n ↔ BarbaFrame.HasBarba n :=
  ⟨hasBarba_to_barbaFrame, hasBarba_of_barbaFrame⟩

/-! ### Part 4: Lifting `BarbaFrame.Frame` Invariants to `BarbaDyadic` -/

private def mkFrame {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) : BarbaFrame.Frame Nat Nat :=
  { rs := rangeList (n + 1)
    cs := rangeList n
    X := X
    hr := simple_rangeList (n + 1)
    hc := simple_rangeList n
    sign := fun i hi j hj => hX.1 i (lt_of_mem_rangeList hi) j (lt_of_mem_rangeList hj)
    pack := fun i hi k hk hne => by
      rw [dot_rangeList]
      exact hX.2 i (lt_of_mem_rangeList hi) k (lt_of_mem_rangeList hk) hne
    div4 :=
      match hd with
      | ⟨q, hq⟩ => ⟨Int.ofNat q, by
          change Int.ofNat (rangeList n).length = 4 * Int.ofNat q
          rw [rangeList_length, hq]
          rfl⟩
    large := by
      change (8 : Int) ≤ Int.ofNat (rangeList n).length
      rw [rangeList_length]
      obtain ⟨t, ht⟩ := nat_exists_eq_add_of_le hn
      rw [ht]
      exact zle_add_left (znonneg_ofNat t) 8 }

private theorem mkFrame_n {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    (mkFrame hn hd hX).n = Int.ofNat n := by
  change Int.ofNat (rangeList n).length = Int.ofNat n
  rw [rangeList_length]

private theorem mkFrame_m {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    (mkFrame hn hd hX).m = (mkFrame hn hd hX).n + 1 := by
  change Int.ofNat (rangeList (n + 1)).length = Int.ofNat (rangeList n).length + 1
  rw [rangeList_length, rangeList_length]
  rfl

private theorem mkFrame_p {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) (i : Nat) :
    (mkFrame hn hd hX).p i = rowParity n X i :=
  parity_rangeList n (X i)

private theorem mkFrame_v {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) (j : Nat) :
    (mkFrame hn hd hX).v j = colParity (n + 1) X j :=
  parity_rangeList (n + 1) (fun i => X i j)

private theorem mkFrame_r {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    (mkFrame hn hd hX).r = rowParitySum (n + 1) n X := by
  change BarbaFrame.sum (rangeList (n + 1)) (mkFrame hn hd hX).p = sumRange (n + 1) (rowParity n X)
  rw [sum_rangeList]
  exact sumRange_congr (fun i _ => mkFrame_p hn hd hX i)

private theorem mkFrame_score {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) (i : Nat) :
    (mkFrame hn hd hX).score i = rowScore (n + 1) n X i := by
  change BarbaFrame.dot (rangeList n) (mkFrame hn hd hX).v (X i) =
    dotRange n (colParity (n + 1) X) (X i)
  rw [dot_rangeList]
  exact sumRange_congr (fun j _ => congrArg (· * X i j) (mkFrame_v hn hd hX j))

private theorem mkFrame_sigma {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) (i : Nat) :
    (mkFrame hn hd hX).σ i = rowSwitch (n + 1) n X i := by
  change BarbaFrame.orientation ((mkFrame hn hd hX).score i) =
    orientation (rowScore (n + 1) n X i)
  rw [orientation_eq, mkFrame_score]

/-! ### Part 5: Core Theorems (Theorems 1–9) -/

theorem upper_proof {n m : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    (h : Realizes n m) : m ≤ n + 1 :=
  BarbaFrame.upper hn hd (realizes_to_barbaFrame h)

theorem completion_proof {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    IsBarbaMatrix n (fun i j => rowSwitch (n + 1) n X i * X i j) (rowParity n X) := by
  let F := mkFrame hn hd hX
  have hb := F.barba (mkFrame_m hn hd hX)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj
    have h1 : BarbaFrame.Sign (F.σ i * F.X i j) :=
      hb.1 i (mem_rangeList_of_lt hi) j (mem_rangeList_of_lt hj)
    rw [mkFrame_sigma] at h1
    exact h1
  · intro i hi
    have h1 := hb.2.1 i (mem_rangeList_of_lt hi)
    rw [mkFrame_p] at h1
    exact h1
  · intro i hi k hk hne
    have h1 : BarbaFrame.dot (rangeList n) (fun j => F.σ i * X i j) (fun j => F.σ k * X k j) +
        F.p i * F.p k = 1 :=
      hb.2.2 i (mem_rangeList_of_lt hi) k (mem_rangeList_of_lt hk) hne
    rw [dot_rangeList] at h1
    have hdot : dotRange n (fun j => F.σ i * X i j) (fun j => F.σ k * X k j) =
        dotRange n (fun j => rowSwitch (n + 1) n X i * X i j)
          (fun j => rowSwitch (n + 1) n X k * X k j) :=
      sumRange_congr (fun j _ => by rw [mkFrame_sigma, mkFrame_sigma])
    rw [hdot, mkFrame_p, mkFrame_p] at h1
    exact h1

theorem rigidity_proof {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    rowParitySum (n + 1) n X * rowParitySum (n + 1) n X = 2 * Int.ofNat n + 1 ∧
    (∀ j, j < n → ∀ l, l < n →
      dotRange (n + 1) (fun i => X i j) (fun i => X i l) =
        (if j = l then Int.ofNat n else 0) +
          colParity (n + 1) X j * colParity (n + 1) X l) ∧
    (∀ i, i < n + 1 →
      rowScore (n + 1) n X i * rowScore (n + 1) n X i =
        2 * (Int.ofNat n + 1) - 2 * (rowParity n X i * rowParitySum (n + 1) n X)) := by
  let F := mkFrame hn hd hX
  have hm := mkFrame_m hn hd hX
  have hfn := mkFrame_n hn hd hX
  refine ⟨?_, ?_, ?_⟩
  · have hr := F.rigidity hm
    rw [mkFrame_r, hfn] at hr
    exact hr
  · intro j hj l hl
    have hc := F.column_rigidity hm j (mem_rangeList_of_lt hj) l (mem_rangeList_of_lt hl)
    rw [mkFrame_v, mkFrame_v] at hc
    cases Nat.decEq j l with
    | isTrue he =>
      have h1 : F.C j l = BarbaFrame.dot (rangeList (n + 1)) (BarbaFrame.tr X j) (BarbaFrame.tr X l) - F.n := by
        change (if j = l then _ - F.n else _) = _
        exact ite_eq_left he
      rw [h1, dot_rangeList, hfn] at hc
      rw [ite_eq_left he]
      have h2 := congrArg (Int.ofNat n + ·) hc
      rw [zadd_comm (Int.ofNat n) (_ - _), zsub_eq_add_neg, zadd_assoc, zneg_add_self, zadd_zero] at h2
      exact h2
    | isFalse hne =>
      have h1 : F.C j l = BarbaFrame.dot (rangeList (n + 1)) (BarbaFrame.tr X j) (BarbaFrame.tr X l) := by
        change (if j = l then _ - F.n else _) = _
        exact ite_eq_right hne
      rw [h1, dot_rangeList] at hc
      rw [ite_eq_right hne, zzero_add]
      exact hc
  · intro i hi
    have hs := F.score_square hm i (mem_rangeList_of_lt hi)
    rw [mkFrame_score, hm, hfn, mkFrame_p, mkFrame_r] at hs
    rw [hs, zmul_comm (Int.ofNat n + 1) 2, zneg_mul, zsub_eq_add_neg]

private theorem dotRange_switched (n : Nat) (X : Nat → Nat → Int) (u : Nat → Int) (i k : Nat) :
    dotRange n (fun j => u i * X i j) (fun j => u k * X k j) =
      (u i * u k) * dotRange n (X i) (X k) := by
  rw [← dot_rangeList, ← dot_rangeList]
  exact BarbaFrame.switched_dot (rangeList n) X u i k

private theorem sign_prodRange {n : Nat} {f : Nat → Int} (hf : ∀ j, j < n → Sign (f j)) :
    Sign (prodRange n f) := by
  rw [← parity_rangeList]
  exact BarbaFrame.parity_sign (rangeList n) f (fun j hj => hf j (lt_of_mem_rangeList hj))

theorem unique_completion_proof {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X)
    (u e : Nat → Int) (hu : ∀ i, i < n + 1 → Sign (u i)) :
    IsBarbaMatrix n (fun i j => u i * X i j) e ↔
      ∃ s₁ s₂ : Int, Sign s₁ ∧ Sign s₂ ∧
        (∀ i, i < n + 1 → u i = s₁ * rowSwitch (n + 1) n X i) ∧
        (∀ i, i < n + 1 → e i = s₂ * rowParity n X i) := by
  let F := mkFrame hn hd hX
  have hm := mkFrame_m hn hd hX
  have hcomp := completion_proof hn hd hX
  constructor
  · intro hb
    have hfb : BarbaFrame.Barba F.rs F.cs (fun i j => u i * F.X i j) e := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j hj
        exact hb.1 i (lt_of_mem_rangeList hi) j (lt_of_mem_rangeList hj)
      · intro i hi
        exact hb.2.1 i (lt_of_mem_rangeList hi)
      · intro i hi k hk hne
        change BarbaFrame.dot (rangeList n) _ _ + e i * e k = 1
        rw [dot_rangeList]
        exact hb.2.2 i (lt_of_mem_rangeList hi) k (lt_of_mem_rangeList hk) hne
    have h0 : 0 < n + 1 := Nat.succ_pos n
    have h0m : 0 ∈ F.rs := mem_rangeList_of_lt h0
    have hsu0 : Sign (u 0) := hu 0 h0
    have hse0 : Sign (e 0) := hb.2.1 0 h0
    have hss0 : Sign (rowSwitch (n + 1) n X 0) := by
      rw [← mkFrame_sigma hn hd hX 0]
      exact BarbaFrame.unit_orientation _
    have hsp0 : Sign (rowParity n X 0) := sign_prodRange (fun j hj => hX.1 0 h0 j hj)
    refine ⟨u 0 * rowSwitch (n + 1) n X 0, e 0 * rowParity n X 0,
      BarbaFrame.sign_mul hsu0 hss0, BarbaFrame.sign_mul hse0 hsp0, ?_, ?_⟩
    · intro i hi
      have hpair := (F.unique_completion hm u e
        (fun j hj => hu j (lt_of_mem_rangeList hj)) hfb 0 h0m i (mem_rangeList_of_lt hi)).1
      rw [mkFrame_sigma, mkFrame_sigma] at hpair
      have hsq : u 0 * u 0 = 1 := BarbaFrame.sign_sq hsu0
      calc
        u i = 1 * u i := (zone_mul _).symm
        _ = (u 0 * u 0) * u i := congrArg (· * u i) hsq.symm
        _ = u 0 * (u 0 * u i) := zmul_assoc _ _ _
        _ = u 0 * (rowSwitch (n + 1) n X 0 * rowSwitch (n + 1) n X i) := congrArg (u 0 * ·) hpair
        _ = (u 0 * rowSwitch (n + 1) n X 0) * rowSwitch (n + 1) n X i := (zmul_assoc _ _ _).symm
    · intro i hi
      have hpair := (F.unique_completion hm u e
        (fun j hj => hu j (lt_of_mem_rangeList hj)) hfb 0 h0m i (mem_rangeList_of_lt hi)).2
      rw [mkFrame_p, mkFrame_p] at hpair
      have hsq : e 0 * e 0 = 1 := BarbaFrame.sign_sq hse0
      calc
        e i = 1 * e i := (zone_mul _).symm
        _ = (e 0 * e 0) * e i := congrArg (· * e i) hsq.symm
        _ = e 0 * (e 0 * e i) := zmul_assoc _ _ _
        _ = e 0 * (rowParity n X 0 * rowParity n X i) := congrArg (e 0 * ·) hpair
        _ = (e 0 * rowParity n X 0) * rowParity n X i := (zmul_assoc _ _ _).symm
  · rintro ⟨s₁, s₂, hs₁, hs₂, huEq, heEq⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj
      exact BarbaFrame.sign_mul (hu i hi) (hX.1 i hi j hj)
    · intro i hi
      rw [heEq i hi]
      exact BarbaFrame.sign_mul hs₂ (sign_prodRange (fun j hj => hX.1 i hi j hj))
    · intro i hi k hk hne
      rw [dotRange_switched, huEq i hi, huEq k hk, heEq i hi, heEq k hk,
        zmul_swap_pair s₁, BarbaFrame.sign_sq hs₁, zone_mul,
        zmul_swap_pair s₂, BarbaFrame.sign_sq hs₂, zone_mul,
        ← dotRange_switched]
      exact hcomp.2.2 i hi k hk hne

private theorem split_two_nat : ∀ a : Nat, ∃ u : Nat, a = 2 * u ∨ a = 2 * u + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | a + 1 =>
    match split_two_nat a with
    | ⟨u, Or.inl h⟩ => ⟨u, Or.inr (congrArg Nat.succ h)⟩
    | ⟨u, Or.inr h⟩ => ⟨u + 1, Or.inl (congrArg Nat.succ h)⟩

private theorem even_ne_odd (x y : Nat) : 2 * x ≠ 2 * y + 1 := by
  intro h
  induction x generalizing y with
  | zero => exact Nat.noConfusion h
  | succ x ih =>
    cases y with
    | zero => exact Nat.noConfusion (Nat.succ.inj h)
    | succ y => exact ih y (Nat.succ.inj (Nat.succ.inj h))

private theorem nat_odd_sq (q : Nat) : (2 * q + 1) * (2 * q + 1) = 2 * (2 * q * (q + 1)) + 1 := by
  calc
    (2 * q + 1) * (2 * q + 1)
        = (2 * q) * (2 * q + 1) + 1 * (2 * q + 1) := nat_add_mul_af (2 * q) 1 (2 * q + 1)
    _   = (2 * q * (2 * q) + 2 * q * 1) + (2 * q + 1) := by
            rw [nat_mul_add (2 * q) (2 * q) 1, nat_one_mul]
    _   = (2 * q * (2 * q) + 2 * q) + 2 * q + 1 := by
            rw [nat_mul_one, ← nat_add_assoc]
    _   = (2 * q * (2 * q) + (2 * q + 2 * q)) + 1 := by
            rw [nat_add_assoc (2 * q * (2 * q)) (2 * q) (2 * q)]
    _   = (2 * q * (2 * q) + 2 * q * 2) + 1 := by
            rw [← nat_two_mul_af (2 * q), nat_mul_comm 2 (2 * q)]
    _   = 2 * q * (2 * q + 2) + 1 := by
            rw [← nat_mul_add (2 * q) (2 * q) 2]
    _   = 2 * q * (2 * (q + 1)) + 1 := by
            rw [nat_mul_add 2 q 1, nat_mul_one]
    _   = 2 * (2 * q * (q + 1)) + 1 := by
            rw [← nat_mul_assoc_af (2 * q) 2 (q + 1), nat_mul_comm (2 * q) 2,
              nat_mul_assoc_af 2 (2 * q) (q + 1)]

private theorem natAbs_sq_eq {r : Int} {n : Nat} (h : r * r = 2 * Int.ofNat n + 1) :
    r.natAbs * r.natAbs = 2 * n + 1 := by
  cases r with
  | ofNat a => exact congrArg Int.natAbs h
  | negSucc a => exact congrArg Int.natAbs h

theorem necessary_square_proof {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    (h : Realizes n (n + 1)) :
    (∃ r : Int, r * r = 2 * Int.ofNat n + 1) ∧ (∃ q : Nat, n = 2 * q * (q + 1)) := by
  have hsq := BarbaFrame.necessary_square hn hd (realizes_to_barbaFrame h)
  refine ⟨hsq, ?_⟩
  obtain ⟨r, hr⟩ := hsq
  have hna := natAbs_sq_eq hr
  obtain ⟨q, hq | hq⟩ := split_two_nat r.natAbs
  · rw [hq, nat_mul_assoc_af] at hna
    exact False.elim (even_ne_odd (q * (2 * q)) n hna)
  · rw [hq, nat_odd_sq] at hna
    have h2 : 2 * (2 * q * (q + 1)) = 2 * n := Nat.succ.inj hna
    have h3 : (2 * q * (q + 1)) * 2 = n * 2 :=
      (nat_mul_comm _ 2).trans (h2.trans (nat_mul_comm 2 n))
    exact ⟨q, (nat_mul_right_cancel_pos_af (Nat.succ_pos 1) h3).symm⟩

theorem sharp_iff_barba_proof {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k) :
    Sharp n (n + 1) ↔ HasBarba n :=
  Iff.trans sharp_iff (Iff.trans (BarbaFrame.sharp_iff_barba hn hd) hasBarba_iff.symm)

theorem nonsquare_upper_proof {n m : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    (hns : ∀ r : Int, r * r ≠ 2 * Int.ofNat n + 1) (h : Realizes n m) : m ≤ n :=
  BarbaFrame.nonsquare_upper hn hd hns (realizes_to_barbaFrame h)

theorem dyadic_nonsquare_proof {t : Nat} (ht : 3 ≤ t) (r : Int) :
    r * r ≠ 2 * Int.ofNat (2 ^ t) + 1 := by
  obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le ht
  rw [hk, nat_add_comm 3 k]
  exact BarbaFrame.dyadic_nonsquare k r

theorem sharp_dyadic_proof {t : Nat} (ht : 3 ≤ t) : Sharp (2 ^ t) (2 ^ t) := by
  obtain ⟨k, hk⟩ := nat_exists_eq_add_of_le ht
  rw [hk, nat_add_comm 3 k]
  exact sharp_iff.mpr (BarbaFrame.sharp_dyadic k)

/-! ### Part 6: Sharpness at `n = 4` (`Sharp 4 8` and `boundary_obstruction`) -/

private def bitSign (b : Bool) : Int := if b then -1 else 1

private def fourOctant (i j : Nat) : Int :=
  match j with
  | 0 => bitSign ((i % 2) == 1)
  | 1 => bitSign (((i / 2) % 2) == 1)
  | 2 => bitSign (((i / 4) % 2) == 1)
  | _ => 1

private theorem lt_four_cases {j : Nat} (hj : j < 4) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    cases j with
    | zero => exact Or.inr (Or.inl rfl)
    | succ j =>
      cases j with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ j =>
        cases j with
        | zero => exact Or.inr (Or.inr (Or.inr rfl))
        | succ j =>
          exact False.elim (Nat.not_lt_zero j
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
              (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj)))))

private theorem lt_five_cases {i : Nat} (hi : i < 5) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    rcases lt_four_cases (Nat.le_of_succ_le_succ hi) with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem lt_eight_cases {i : Nat} (hi : i < 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
    cases i with
    | zero => exact Or.inr (Or.inl rfl)
    | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inr (Or.inl rfl))
      | succ i =>
        rcases lt_five_cases (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
            (Nat.le_of_succ_le_succ hi))) with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem sign_bitSign (b : Bool) : Sign (bitSign b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem realizes_four_eight : Realizes 4 8 := by
  refine ⟨fourOctant, ?_, ?_⟩
  · intro i _ j hj
    rcases lt_four_cases hj with rfl | rfl | rfl | rfl
    · exact sign_bitSign _
    · exact sign_bitSign _
    · exact sign_bitSign _
    · exact Or.inl rfl
  · intro i hi k hk hne
    rcases lt_eight_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals rcases lt_eight_cases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (hne rfl) | exact zle_refl 4 | exact znonneg_ofNat 4

private theorem find_eq_in_range :
    ∀ (m : Nat) (f : Nat → Nat) (v : Nat),
      (∃ i, i < m ∧ f i = v) ∨ (∀ i, i < m → f i ≠ v)
  | 0, _, _ => Or.inr (fun i hi => False.elim (Nat.not_lt_zero i hi))
  | m + 1, f, v =>
    match Nat.decEq (f m) v with
    | isTrue he => Or.inl ⟨m, nat_lt_succ_self m, he⟩
    | isFalse hne =>
      match find_eq_in_range m f v with
      | Or.inl ⟨i, hi, hei⟩ => Or.inl ⟨i, nat_lt_succ_of_lt hi, hei⟩
      | Or.inr hall =>
        Or.inr (fun i hi =>
          match Nat.decEq i m with
          | isTrue he => he ▸ hne
          | isFalse hnim => hall i (nat_lt_of_lt_succ_ne hi hnim))

private theorem find_other_eq :
    ∀ (m : Nat) (f : Nat → Nat) (a v : Nat),
      (∃ i, i < m ∧ i ≠ a ∧ f i = v) ∨ (∀ i, i < m → i ≠ a → f i ≠ v)
  | 0, _, _, _ => Or.inr (fun i hi _ => False.elim (Nat.not_lt_zero i hi))
  | m + 1, f, a, v =>
    match Nat.decEq m a with
    | isTrue hma =>
      match find_other_eq m f a v with
      | Or.inl ⟨i, hi, hne, hei⟩ => Or.inl ⟨i, nat_lt_succ_of_lt hi, hne, hei⟩
      | Or.inr hall =>
        Or.inr (fun i hi hia =>
          match Nat.decEq i m with
          | isTrue him => False.elim (hia (him.trans hma))
          | isFalse hnim => hall i (nat_lt_of_lt_succ_ne hi hnim) hia)
    | isFalse hma =>
      match Nat.decEq (f m) v with
      | isTrue he => Or.inl ⟨m, nat_lt_succ_self m, hma, he⟩
      | isFalse hne =>
        match find_other_eq m f a v with
        | Or.inl ⟨i, hi, hne', hei⟩ => Or.inl ⟨i, nat_lt_succ_of_lt hi, hne', hei⟩
        | Or.inr hall =>
          Or.inr (fun i hi hia =>
            match Nat.decEq i m with
            | isTrue him => him ▸ hne
            | isFalse hnim => hall i (nat_lt_of_lt_succ_ne hi hnim) hia)

private theorem pigeonhole :
    ∀ (n : Nat) (f : Nat → Nat), (∀ i, i < n + 1 → f i < n) →
      ∃ i, i < n + 1 ∧ ∃ k, k < n + 1 ∧ i ≠ k ∧ f i = f k
  | 0, f, hf => False.elim (Nat.not_lt_zero (f 0) (hf 0 (Nat.succ_pos 0)))
  | n + 1, f, hf =>
    match find_eq_in_range (n + 2) f n with
    | Or.inr hnone =>
      match pigeonhole n f (fun i hi =>
        nat_lt_of_lt_succ_ne (hf i (nat_lt_succ_of_lt hi)) (hnone i (nat_lt_succ_of_lt hi))) with
      | ⟨i, hi, k, hk, hne, heq⟩ =>
        ⟨i, nat_lt_succ_of_lt hi, k, nat_lt_succ_of_lt hk, hne, heq⟩
    | Or.inl ⟨a, ha, hfa⟩ =>
      match find_other_eq (n + 2) f a n with
      | Or.inl ⟨b, hb, hba, hfb⟩ => ⟨b, hb, a, ha, hba, hfb.trans hfa.symm⟩
      | Or.inr huniq =>
        let skip : Nat → Nat := fun i => if i < a then i else i + 1
        have hskip_lt : ∀ i, i < n + 1 → skip i < n + 2 := fun i hi => by
          change (if i < a then i else i + 1) < n + 2
          cases Nat.decLt i a with
          | isTrue hlt =>
            rw [ite_eq_left hlt]
            exact nat_lt_succ_of_lt hi
          | isFalse hge =>
            rw [ite_eq_right hge]
            exact Nat.succ_lt_succ hi
        have hskip_ne : ∀ i, skip i ≠ a := fun i => by
          change (if i < a then i else i + 1) ≠ a
          cases Nat.decLt i a with
          | isTrue hlt =>
            rw [ite_eq_left hlt]
            intro he
            exact Nat.lt_irrefl a (he ▸ hlt)
          | isFalse hge =>
            rw [ite_eq_right hge]
            intro he
            have hle : a ≤ i := match nat_lt_or_ge_af i a with
              | Or.inl hlt => False.elim (hge hlt)
              | Or.inr h => h
            exact Nat.lt_irrefl a (Nat.lt_of_le_of_lt hle (he ▸ nat_lt_succ_self i))
        have hskip_inj : ∀ i k, i ≠ k → skip i ≠ skip k := fun i k hne he => by
          change (if i < a then i else i + 1) = (if k < a then k else k + 1) at he
          cases Nat.decLt i a with
          | isTrue hi =>
            rw [ite_eq_left hi] at he
            cases Nat.decLt k a with
            | isTrue hk =>
              rw [ite_eq_left hk] at he
              exact hne he
            | isFalse hk =>
              rw [ite_eq_right hk] at he
              have hle : a ≤ k := match nat_lt_or_ge_af k a with
                | Or.inl h => False.elim (hk h)
                | Or.inr h => h
              exact Nat.lt_irrefl a (Nat.lt_of_le_of_lt hle (Nat.lt_trans (nat_lt_succ_self k) (he ▸ hi)))
          | isFalse hi =>
            rw [ite_eq_right hi] at he
            cases Nat.decLt k a with
            | isTrue hk =>
              rw [ite_eq_left hk] at he
              have hle : a ≤ i := match nat_lt_or_ge_af i a with
                | Or.inl h => False.elim (hi h)
                | Or.inr h => h
              exact Nat.lt_irrefl a (Nat.lt_of_le_of_lt hle (Nat.lt_trans (nat_lt_succ_self i) (he.symm ▸ hk)))
            | isFalse hk =>
              rw [ite_eq_right hk] at he
              exact hne (Nat.succ.inj he)
        let g : Nat → Nat := fun i => f (skip i)
        have hg : ∀ i, i < n + 1 → g i < n := fun i hi =>
          nat_lt_of_lt_succ_ne (hf (skip i) (hskip_lt i hi))
            (huniq (skip i) (hskip_lt i hi) (hskip_ne i))
        match pigeonhole n g hg with
        | ⟨i, hi, k, hk, hne, heq⟩ =>
          ⟨skip i, hskip_lt i hi, skip k, hskip_lt k hk, hskip_inj i k hne, heq⟩

private def signBit (z : Int) : Nat := if z = 1 then 0 else 1

private theorem signBit_lt_two (z : Int) : signBit z < 2 := by
  unfold signBit
  cases (inferInstance : Decidable (z = 1)) with
  | isTrue h => rw [ite_eq_left h]; exact Nat.succ_pos 1
  | isFalse h => rw [ite_eq_right h]; exact nat_lt_succ_self 1

private theorem sign_eq_of_signBit_eq {a b : Int} (ha : Sign a) (hb : Sign b)
    (he : signBit a = signBit b) : a = b := by
  cases ha with
  | inl ha1 =>
    cases hb with
    | inl hb1 => exact ha1.trans hb1.symm
    | inr hb2 =>
      rw [ha1, hb2] at he
      exact False.elim (Nat.noConfusion he)
  | inr ha2 =>
    cases hb with
    | inl hb1 =>
      rw [ha2, hb1] at he
      exact False.elim (Nat.noConfusion he)
    | inr hb2 => exact ha2.trans hb2.symm

private def fourBucket (X : Nat → Nat → Int) (i : Nat) : Nat :=
  signBit (X i 0 * X i 3) +
  2 * signBit (X i 1 * X i 3) +
  4 * signBit (X i 2 * X i 3)

private theorem fourBucket_lt_eight (X : Nat → Nat → Int) (i : Nat) : fourBucket X i < 8 := by
  unfold fourBucket
  have h0 : signBit (X i 0 * X i 3) = 0 ∨ signBit (X i 0 * X i 3) = 1 := by
    unfold signBit
    cases (inferInstance : Decidable (X i 0 * X i 3 = 1)) with
    | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
    | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl
  have h1 : signBit (X i 1 * X i 3) = 0 ∨ signBit (X i 1 * X i 3) = 1 := by
    unfold signBit
    cases (inferInstance : Decidable (X i 1 * X i 3 = 1)) with
    | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
    | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl
  have h2 : signBit (X i 2 * X i 3) = 0 ∨ signBit (X i 2 * X i 3) = 1 := by
    unfold signBit
    cases (inferInstance : Decidable (X i 2 * X i 3 = 1)) with
    | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
    | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl
  rcases h0 with e0 | e0 <;> rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
  all_goals rw [e0, e1, e2]; exact of_decide_eq_true rfl

private def natEqBool : Nat → Nat → Bool
  | 0 => fun b =>
      match b with
      | 0 => true
      | _ + 1 => false
  | a + 1 => fun b =>
      match b with
      | 0 => false
      | b + 1 => natEqBool a b

private theorem natEqBool_refl : ∀ n : Nat, natEqBool n n = true
  | 0 => rfl
  | n + 1 => natEqBool_refl n

private theorem nat_ne_of_eq_false {a b : Nat} (h : a = b) (hf : natEqBool a b = false) : False := by
  subst h
  rw [natEqBool_refl] at hf
  exact Bool.noConfusion hf

private theorem fourBucket_bits_eq {a0 a1 a2 b0 b1 b2 : Nat}
    (ha0 : a0 = 0 ∨ a0 = 1) (ha1 : a1 = 0 ∨ a1 = 1) (ha2 : a2 = 0 ∨ a2 = 1)
    (hb0 : b0 = 0 ∨ b0 = 1) (hb1 : b1 = 0 ∨ b1 = 1) (hb2 : b2 = 0 ∨ b2 = 1)
    (he : a0 + 2 * a1 + 4 * a2 = b0 + 2 * b1 + 4 * b2) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  rcases ha0 with rfl | rfl <;> rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
  all_goals rcases hb0 with rfl | rfl <;> rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl
  all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact False.elim (nat_ne_of_eq_false he rfl)

private theorem signBit_zero_or_one (z : Int) : signBit z = 0 ∨ signBit z = 1 := by
  unfold signBit
  cases (inferInstance : Decidable (z = 1)) with
  | isTrue h => rw [ite_eq_left h]; exact Or.inl rfl
  | isFalse h => rw [ite_eq_right h]; exact Or.inr rfl

private theorem four_upper {l : Nat} (h : Realizes 4 l) : l ≤ 8 := by
  cases nat_lt_or_ge_af 8 l with
  | inr hle => exact hle
  | inl hlt =>
    obtain ⟨X, hs, hp⟩ := h
    obtain ⟨i, hi, k, hk, hne, hbeq⟩ := pigeonhole 8 (fourBucket X) (fun m _ => fourBucket_lt_eight X m)
    have hil : i < l := Nat.lt_of_lt_of_le hi hlt
    have hkl : k < l := Nat.lt_of_lt_of_le hk hlt
    have ⟨e0, e1, e2⟩ := fourBucket_bits_eq
      (signBit_zero_or_one _) (signBit_zero_or_one _) (signBit_zero_or_one _)
      (signBit_zero_or_one _) (signBit_zero_or_one _) (signBit_zero_or_one _) hbeq
    have coord : ∀ j, j < 3 → X i j * X k j = X i 3 * X k 3 := by
      intro j hj
      have hb : signBit (X i j * X i 3) = signBit (X k j * X k 3) := by
        cases j with
        | zero => exact e0
        | succ j =>
          cases j with
          | zero => exact e1
          | succ j =>
            cases j with
            | zero => exact e2
            | succ j =>
              exact False.elim (Nat.not_lt_zero j
                (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hj))))
      have hj4 : j < 4 := nat_lt_succ_of_lt hj
      have h34 : 3 < 4 := nat_lt_succ_self 3
      have hmul := sign_eq_of_signBit_eq
        (BarbaFrame.sign_mul (hs i hil j hj4) (hs i hil 3 h34))
        (BarbaFrame.sign_mul (hs k hkl j hj4) (hs k hkl 3 h34)) hb
      have hsqi : X i 3 * X i 3 = 1 := BarbaFrame.sign_sq (hs i hil 3 h34)
      have hsqk : X k j * X k j = 1 := BarbaFrame.sign_sq (hs k hkl j hj4)
      have eq1 := congrArg (fun z => z * (X k j * X i 3)) hmul
      change (X i j * X i 3) * (X k j * X i 3) = (X k j * X k 3) * (X k j * X i 3) at eq1
      rw [zmul_swap_pair (X i j), hsqi, zmul_one, zmul_swap_pair (X k j), hsqk, zone_mul,
        zmul_comm (X k 3)] at eq1
      exact eq1
    have hdot : dotRange 4 (X i) (X k) = 4 * (X i 3 * X k 3) := by
      change (((0 : Int) + X i 0 * X k 0) + X i 1 * X k 1) + X i 2 * X k 2 + X i 3 * X k 3 = _
      rw [zzero_add, coord 0 (Nat.succ_pos 2), coord 1 (of_decide_eq_true rfl),
        coord 2 (nat_lt_succ_self 2)]
      let s := X i 3 * X k 3
      exact zring_eq (env := fun _ => s)
        (e₁ := .add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 0))
        (e₂ := .mul (.const 4) (.var 0)) rfl
    have hsq3 : (X i 3 * X k 3) * (X i 3 * X k 3) = 1 :=
      BarbaFrame.sign_sq (BarbaFrame.sign_mul (hs i hil 3 (nat_lt_succ_self 3))
        (hs k hkl 3 (nat_lt_succ_self 3)))
    have hpack := hp i hil k hkl hne
    rw [hdot, zmul_swap_pair 4, hsq3, zmul_one] at hpack
    exact False.elim (znot_le_of_lt (show (4 : Int) < 16 from zlt_intro (k := 11) rfl) hpack)

theorem sharp_four_proof : Sharp 4 8 :=
  ⟨realizes_four_eight, fun _ h => four_upper h⟩

private theorem boundaryMatrix_eq : ∀ i j : Nat, boundaryMatrix i j = BarbaFrame.Boundary.X i j
  | 1, 2 => rfl
  | 1, 3 => rfl
  | 2, 3 => rfl
  | 3, 1 => rfl
  | 4, 1 => rfl
  | 4, 3 => rfl
  | 0, _ => rfl
  | 1, 0 => rfl
  | 1, 1 => rfl
  | 1, _ + 4 => rfl
  | 2, 0 => rfl
  | 2, 1 => rfl
  | 2, 2 => rfl
  | 2, _ + 4 => rfl
  | 3, 0 => rfl
  | 3, 2 => rfl
  | 3, 3 => rfl
  | 3, _ + 4 => rfl
  | 4, 0 => rfl
  | 4, 2 => rfl
  | 4, _ + 4 => rfl
  | _ + 5, _ => rfl

private theorem dotRange4_eq_cols (f g : Nat → Int) :
    dotRange 4 f g = BarbaFrame.dot BarbaFrame.Boundary.cols f g := by
  change (((0 : Int) + f 0 * g 0) + f 1 * g 1) + f 2 * g 2 + f 3 * g 3 =
    f 0 * g 0 + (f 1 * g 1 + (f 2 * g 2 + (f 3 * g 3 + 0)))
  rw [zzero_add, zadd_zero, zadd_assoc, zadd_assoc]

private theorem mem_boundary_rows {i : Nat} (hi : i < 5) : i ∈ BarbaFrame.Boundary.rows := by
  rcases lt_five_cases hi with rfl | rfl | rfl | rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))
  · exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

private theorem mem_boundary_cols {j : Nat} (hj : j < 4) : j ∈ BarbaFrame.Boundary.cols := by
  rcases lt_four_cases hj with rfl | rfl | rfl | rfl
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

private theorem lt_of_mem_boundary_rows {i : Nat} (hi : i ∈ BarbaFrame.Boundary.rows) : i < 5 := by
  cases hi with
  | head => exact of_decide_eq_true rfl
  | tail _ h =>
    cases h with
    | head => exact of_decide_eq_true rfl
    | tail _ h =>
      cases h with
      | head => exact of_decide_eq_true rfl
      | tail _ h =>
        cases h with
        | head => exact of_decide_eq_true rfl
        | tail _ h =>
          cases h with
          | head => exact of_decide_eq_true rfl
          | tail _ h => cases h

private theorem lt_of_mem_boundary_cols {j : Nat} (hj : j ∈ BarbaFrame.Boundary.cols) : j < 4 := by
  cases hj with
  | head => exact of_decide_eq_true rfl
  | tail _ h =>
    cases h with
    | head => exact of_decide_eq_true rfl
    | tail _ h =>
      cases h with
      | head => exact of_decide_eq_true rfl
      | tail _ h =>
        cases h with
        | head => exact of_decide_eq_true rfl
        | tail _ h => cases h

private def barba5Y (i j : Nat) : Int := if i = j then -1 else 1
private def barba5e (i : Nat) : Int := if i = 4 then -1 else 1

private theorem hasBarba_four : HasBarba 4 := by
  refine ⟨barba5Y, barba5e, ?_, ?_, ?_⟩
  · intro i _ j _
    unfold barba5Y
    cases Nat.decEq i j with
    | isTrue h => rw [ite_eq_left h]; exact Or.inr rfl
    | isFalse h => rw [ite_eq_right h]; exact Or.inl rfl
  · intro i _
    unfold barba5e
    cases Nat.decEq i 4 with
    | isTrue h => rw [ite_eq_left h]; exact Or.inr rfl
    | isFalse h => rw [ite_eq_right h]; exact Or.inl rfl
  · intro i hi k hk hne
    rcases lt_five_cases hi with rfl | rfl | rfl | rfl | rfl
    all_goals rcases lt_five_cases hk with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (hne rfl) | rfl

theorem boundary_obstruction_proof :
    IsPackedFrame 5 4 boundaryMatrix ∧
    (∀ s e : Nat → Int, (∀ i, i < 5 → Sign (s i)) →
      ¬ IsBarbaMatrix 4 (fun i j => s i * boundaryMatrix i j) e) ∧
    HasBarba 4 := by
  have ⟨_, _, hsign, hpack, hno⟩ := BarbaFrame.Boundary.obstruction
  refine ⟨⟨?_, ?_⟩, ?_, hasBarba_four⟩
  · intro i hi j hj
    rw [boundaryMatrix_eq]
    exact hsign i (mem_boundary_rows hi) j (mem_boundary_cols hj)
  · intro i hi k hk hne
    rw [dotRange4_eq_cols]
    have hdot : BarbaFrame.dot BarbaFrame.Boundary.cols (boundaryMatrix i) (boundaryMatrix k) =
        BarbaFrame.dot BarbaFrame.Boundary.cols (BarbaFrame.Boundary.X i) (BarbaFrame.Boundary.X k) :=
      BarbaFrame.sum_congr _ (fun j _ => by rw [boundaryMatrix_eq, boundaryMatrix_eq])
    rw [hdot]
    exact hpack i (mem_boundary_rows hi) k (mem_boundary_rows hk) hne
  · intro s e hs hb
    refine hno s e (fun i hi => hs i (lt_of_mem_boundary_rows hi)) ⟨?_, ?_, ?_⟩
    · intro i hi j hj
      have h1 : Sign (s i * boundaryMatrix i j) :=
        hb.1 i (lt_of_mem_boundary_rows hi) j (lt_of_mem_boundary_cols hj)
      rw [boundaryMatrix_eq] at h1
      exact h1
    · intro i hi
      exact hb.2.1 i (lt_of_mem_boundary_rows hi)
    · intro i hi k hk hne
      have h1 := hb.2.2 i (lt_of_mem_boundary_rows hi) k (lt_of_mem_boundary_rows hk) hne
      rw [dotRange4_eq_cols] at h1
      have hdot : BarbaFrame.dot BarbaFrame.Boundary.cols
          (fun j => s i * boundaryMatrix i j) (fun j => s k * boundaryMatrix k j) =
          BarbaFrame.dot BarbaFrame.Boundary.cols
            (fun j => s i * BarbaFrame.Boundary.X i j) (fun j => s k * BarbaFrame.Boundary.X k j) :=
        BarbaFrame.sum_congr _ (fun j _ => by dsimp only; rw [boundaryMatrix_eq, boundaryMatrix_eq])
      rw [hdot] at h1
      exact h1

/-! ### Part 7: Conference-Matrix / Affine-Plane Design Family & Certified Witnesses -/

private theorem design_dim_bounds {q : Nat} (hq : 2 ≤ q) :
    8 ≤ 2 * q * (q + 1) ∧ ∃ k : Nat, 2 * q * (q + 1) = 4 * k := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ := nat_exists_eq_add_of_le hq
    rw [ht]
    have h1 : 2 ≤ 2 + t := Nat.le.intro (k := t) rfl
    have h2 : 3 ≤ (2 + t) + 1 := Nat.succ_le_succ h1
    have h3 : 4 ≤ 2 * (2 + t) := by
      rw [nat_mul_add 2 2 t]
      exact Nat.le.intro (k := 2 * t) rfl
    have h4 : 4 * 3 ≤ 2 * (2 + t) * ((2 + t) + 1) :=
      Nat.le_trans (nat_mul_le_mul_left_af 4 h2) (nat_mul_le_mul_right_af ((2 + t) + 1) h3)
    exact Nat.le_trans (Nat.le.intro (k := 4) rfl) h4
  · obtain ⟨u, hu | hu⟩ := split_two_nat q
    · refine ⟨u * (q + 1), ?_⟩
      rw [hu, ← nat_mul_assoc_af 2 2 u, nat_mul_assoc_af 4 u (2 * u + 1)]
    · refine ⟨q * (u + 1), ?_⟩
      have hq1 : q + 1 = 2 * (u + 1) := by
        rw [hu, nat_mul_add 2 u 1]
      calc
        2 * q * (q + 1) = 2 * q * (2 * (u + 1)) := by rw [hq1]
        _ = 2 * (q * (2 * (u + 1))) := nat_mul_assoc_af 2 q (2 * (u + 1))
        _ = 2 * (2 * (u + 1) * q) := by rw [nat_mul_comm q (2 * (u + 1))]
        _ = 2 * (2 * ((u + 1) * q)) := by rw [nat_mul_assoc_af 2 (u + 1) q]
        _ = (2 * 2) * ((u + 1) * q) := (nat_mul_assoc_af 2 2 ((u + 1) * q)).symm
        _ = 4 * (q * (u + 1)) := by rw [nat_mul_comm (u + 1) q]

theorem design_realizes_proof (q : Nat) (C W : Nat → Nat → Int) (L : Nat → Nat → Nat → Nat)
    (hc_sign : ∀ h, h < q + 1 → ∀ k, k < q + 1 → h ≠ k → Sign (C h k))
    (hc_diag : ∀ h, h < q + 1 → C h h = 0)
    (hc_orth : ∀ h, h < q + 1 → ∀ k, k < q + 1 → h ≠ k → dotRange (q + 1) (C h) (C k) = 0)
    (hw_sign : IsSignedMatrix (q + 1) q W)
    (hw_gram : ∀ r, r < q + 1 → ∀ s, s < q + 1 → r ≠ s → dotRange q (W r) (W s) = -1)
    (hw_sum : ∀ i, i < q → sumRange q (W i) = 1)
    (hl_val : ∀ x, x < q → ∀ y, y < q → ∀ j, j < q + 1 → L x y j < q)
    (hl_one : ∀ x₁, x₁ < q → ∀ y₁, y₁ < q → ∀ x₂, x₂ < q → ∀ y₂, y₂ < q →
      (x₁ ≠ x₂ ∨ y₁ ≠ y₂) →
      ∃ j, j < q + 1 ∧ L x₁ y₁ j = L x₂ y₂ j ∧
        ∀ k, k < q + 1 → j ≠ k → L x₁ y₁ k ≠ L x₂ y₂ k) :
    Realizes (2 * q * (q + 1)) (2 * q * (q + 1) + 1) ∧
      (2 ≤ q → Sharp (2 * q * (q + 1)) (2 * q * (q + 1) + 1)) := by
  let I := rangeList q
  let D := rangeList (q + 1)
  have hreal : Realizes (2 * q * (q + 1)) (2 * q * (q + 1) + 1) := by
    apply realizes_of_barbaFrame
    refine BarbaFrame.design_realizes q I D C W (fun p j => L p.1 p.2 j)
      (rangeList_length q) (rangeList_length (q + 1))
      (simple_rangeList q) (simple_rangeList (q + 1))
      (fun _ hi => .tail _ hi)
      (fun h hh k hk hne => hc_sign h (lt_of_mem_rangeList hh) k (lt_of_mem_rangeList hk) hne)
      (fun h hh => hc_diag h (lt_of_mem_rangeList hh))
      (fun h hh k hk hne => by
        rw [dot_rangeList]
        exact hc_orth h (lt_of_mem_rangeList hh) k (lt_of_mem_rangeList hk) hne)
      (fun r hr i hi => hw_sign r (lt_of_mem_rangeList hr) i (lt_of_mem_rangeList hi))
      (fun r hr s hs hne => by
        rw [dot_rangeList]
        exact hw_gram r (lt_of_mem_rangeList hr) s (lt_of_mem_rangeList hs) hne)
      (fun i hi => by
        rw [sum_rangeList]
        exact hw_sum i (lt_of_mem_rangeList hi))
      (fun p hp j hj => by
        have ⟨h1, h2⟩ := BarbaFrame.memGrid hp
        exact mem_rangeList_of_lt (hl_val p.1 (lt_of_mem_rangeList h1) p.2 (lt_of_mem_rangeList h2)
          j (lt_of_mem_rangeList hj)))
      (fun p hp t ht hne => by
        have ⟨hp1, hp2⟩ := BarbaFrame.memGrid hp
        have ⟨ht1, ht2⟩ := BarbaFrame.memGrid ht
        have hdiff : p.1 ≠ t.1 ∨ p.2 ≠ t.2 :=
          match Nat.decEq p.1 t.1 with
          | isFalse h1 => Or.inl h1
          | isTrue h1 =>
            match Nat.decEq p.2 t.2 with
            | isFalse h2 => Or.inr h2
            | isTrue h2 => False.elim (hne (congrArg2 Prod.mk h1 h2))
        obtain ⟨j, hj, heq, hrest⟩ := hl_one
          p.1 (lt_of_mem_rangeList hp1) p.2 (lt_of_mem_rangeList hp2)
          t.1 (lt_of_mem_rangeList ht1) t.2 (lt_of_mem_rangeList ht2) hdiff
        exact ⟨j, mem_rangeList_of_lt hj, heq,
          fun k hk hjk => hrest k (lt_of_mem_rangeList hk) hjk⟩)
  refine ⟨hreal, fun hq => ?_⟩
  obtain ⟨h8, h4⟩ := design_dim_bounds hq
  exact ⟨hreal, fun _ hr => upper_proof h8 h4 hr⟩

theorem sharp_12_proof : Sharp 12 13 := sharp_iff.mpr BarbaFrame.sharp12
theorem sharp_24_proof : Sharp 24 25 := sharp_iff.mpr BarbaFrame.sharp24
theorem sharp_112_proof : Sharp 112 113 := sharp_iff.mpr BarbaFrame.sharp112
theorem sharp_264_proof : Sharp 264 265 := sharp_iff.mpr BarbaFrame.sharp264
theorem sharp_760_proof : Sharp 760 761 := sharp_iff.mpr BarbaFrame.sharp760

end BarbaDyadicBridge

end
