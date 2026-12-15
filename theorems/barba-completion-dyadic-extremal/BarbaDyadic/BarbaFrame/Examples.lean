/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Design

@[expose] public section

/- Concrete certificates. The kernel checks only the low-dimensional
   ingredients of the construction, never a full frame of order q². -/
namespace BarbaFrame
namespace Witness

private def every {α : Type} : List α → (α → Bool) → Bool
  | [], _ => true
  | i :: is, p => p i && every is p

private theorem both {p q : Bool} (h : (p && q) = true) : p = true ∧ q = true := by
  cases p with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem either {p q : Bool} (h : (p || q) = true) : p = true ∨ q = true := by
  cases p with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

private theorem atMem {α : Type} {xs : List α} {p : α → Bool} (h : every xs p = true)
    {i : α} (hi : i ∈ xs) : p i = true := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    have ht := both h
    cases hi with
    | head => exact ht.left
    | tail _ hj => exact ih ht.right hj

private theorem off {α : Type} [DecidableEq α] {i j : α} {p : Bool}
    (h : (decide (i = j) || p) = true) (hne : i ≠ j) : p = true :=
  (either h).elim (fun h' => False.elim (hne (of_decide_eq_true h'))) id

private def inside (i : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => decide (i = x) || inside i xs

private theorem inside_mem {i : Nat} {xs : List Nat} (h : inside i xs = true) : i ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases either h with
    | inl he =>
      have hx : i = x := of_decide_eq_true he
      cases hx
      exact .head _
    | inr ht => exact .tail _ (ih ht)

private def distinct : List Nat → Bool
  | [] => true
  | i :: is => every is (fun j => decide (i ≠ j)) && distinct is

private theorem distinct_simple {xs : List Nat} (h : distinct xs = true) : Simple xs := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have ht := both h
    exact ⟨fun hx => (of_decide_eq_true (atMem ht.left hx)) rfl, ih ht.right⟩

/-- Detect a unique direction of agreement by scanning up to the first
    match and ruling out all later matches. -/
private def unique (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | i :: is => if p i then every is (fun j => !(p j)) else unique p is

private theorem unique_spec {p : Nat → Bool} {xs : List Nat} (h : unique p xs = true) :
    ∃ i, i ∈ xs ∧ p i = true ∧ ∀ j, j ∈ xs → i ≠ j → p j ≠ true := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [unique] at h
    cases hx : p x with
    | false =>
      rw [hx] at h
      obtain ⟨i, hi, ha, hb⟩ := ih h
      refine ⟨i, .tail _ hi, ha, ?_⟩
      intro j hj hne
      cases hj with
      | head => intro he; cases hx.symm.trans he
      | tail _ ht => exact hb j ht hne
    | true =>
      rw [hx] at h
      refine ⟨x, .head _, hx, ?_⟩
      intro j hj hne he
      cases hj with
      | head => exact hne rfl
      | tail _ ht =>
        have hn : (!(p j)) = true := atMem h ht
        rw [he] at hn
        cases hn

private def interval : Nat → List Nat
  | 0 => []
  | n+1 => n :: interval n

private theorem interval_length (n : Nat) : (interval n).length = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

private def plus (q a b : Nat) := (a+b)%q
private def minus (q a b : Nat) := (a+q-b)%q
private def times (q a b : Nat) := (a*b)%q

private def label (q : Nat) (p : Nat × Nat) (j : Nat) : Nat :=
  if j = q then p.2 else plus q p.1 (times q j p.2)

/- A cubic test suffices. For each nonzero slope difference d it checks
   that j ↦ jd takes each value exactly once. Translation and distributivity
   then reduce every pair of affine points to this single difference. -/
private def arithmetic (q : Nat) : Bool :=
  let I := interval q
  let A := plus q
  let S := minus q
  let M := times q
  every I fun a => every I fun b =>
    inside (A a b) I && (inside (S a b) I && (inside (M a b) I &&
    (decide (a = b ∨ S a b ≠ 0) &&
    (decide (S (A a b) b = a) && (decide (S (A a b) a = b) &&
    (decide (A (S a b) b = a) && (decide (A a (S b a) = b) &&
    ((decide (a = 0) || unique (fun j => decide (M j a = b)) I) &&
    every I fun c => decide (S (A a b) c = A a (S b c)) &&
      decide (S (M a b) (M a c) = M a (S b c))))))))))

private theorem affine_ok (q : Nat) (h : arithmetic q = true) (hs : Simple (interval (q+1))) :
    let I := interval q
    let D := interval (q+1)
    let L := label q
    (∀ p, p ∈ grid I I → ∀ j, j ∈ D → L p j ∈ I) ∧
    ∀ p, p ∈ grid I I → ∀ t, t ∈ grid I I → p ≠ t →
      ∃ j, j ∈ D ∧ L p j = L t j ∧ ∀ k, k ∈ D → j ≠ k → L p k ≠ L t k := by
  let I := interval q
  let A := plus q
  let S := minus q
  let M := times q
  have laws := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (atMem (atMem h ha) hb)
  have inA := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) =>
    inside_mem (laws ha hb).left
  have lawS := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (laws ha hb).right
  have inS := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) =>
    inside_mem (lawS ha hb).left
  have lawM := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (lawS ha hb).right
  have inM := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) =>
    inside_mem (lawM ha hb).left
  have diff := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (lawM ha hb).right
  have subR := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (diff ha hb).right
  have subL := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (subR ha hb).right
  have addR := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (subL ha hb).right
  have addL := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (addR ha hb).right
  have bij := fun {a b : Nat} (ha : a ∈ I) (hb : b ∈ I) => both (addL ha hb).right
  have triple := fun {a b c : Nat} (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) =>
    both (atMem (bij ha hb).right hc)
  have cancel : ∀ {x y u v : Nat}, x ∈ I → y ∈ I → u ∈ I → v ∈ I →
      (A x u = A y v ↔ S u v = S y x) := by
    intro x y u v hx hy hu hv
    have e : S (A x u) v = A x (S u v) := of_decide_eq_true (triple hx hu hv).left
    constructor
    · intro he
      have ey : S (A y v) v = y := of_decide_eq_true (subR hy hv).left
      have es : S (A x (S u v)) x = S u v := of_decide_eq_true (subL hx (inS hu hv)).left
      rw [← es, ← e, he, ey]
    · intro he
      have ey : A x (S y x) = y := of_decide_eq_true (addL hx hy).left
      have es : A (S (A x u) v) v = A x u := of_decide_eq_true (addR (inA hx hu) hv).left
      rw [← es, e, he, ey]
  have finite : ∀ {j : Nat}, j ∈ I → ∀ p, label q p j = A p.1 (M j p.2) := by
    intro j hj p
    have hne : j ≠ q := fun he => hs.left (Eq.mp (congrArg (fun k => k ∈ I) he) hj)
    exact ite_eq_right hne
  have infinity : ∀ p, label q p q = p.2 := fun _ => ite_eq_left rfl
  constructor
  · intro p hp j hj
    obtain ⟨hx, hy⟩ := memGrid hp
    cases hj with
    | head => exact (infinity p).symm ▸ hy
    | tail _ ht => exact (finite ht p).symm ▸ inA hx (inM ht hy)
  · intro p hp t ht hne
    obtain ⟨hx, hy⟩ := memGrid hp
    obtain ⟨hu, hv⟩ := memGrid ht
    have eqn : ∀ j, j ∈ I →
        (label q p j = label q t j ↔ M j (S p.2 t.2) = S t.1 p.1) := by
      intro j hj
      have hd : S (M j p.2) (M j t.2) = M j (S p.2 t.2) :=
        of_decide_eq_true (triple hj hy hv).right
      rw [finite hj p, finite hj t, ← hd]
      exact cancel hx hu (inM hj hy) (inM hj hv)
    by_cases he : p.2 = t.2
    · refine ⟨q, .head _, (infinity p).trans (he.trans (infinity t).symm), ?_⟩
      intro k hk hnk hke
      cases hk with
      | head => exact hnk rfl
      | tail _ hj =>
        change label q p k = label q t k at hke
        rw [finite hj p, finite hj t, he] at hke
        have eu : S (A t.1 (M k t.2)) (M k t.2) = t.1 :=
          of_decide_eq_true (subR hu (inM hj hv)).left
        have ep : S (A p.1 (M k t.2)) (M k t.2) = p.1 :=
          of_decide_eq_true (subR hx (inM hj hv)).left
        have hfst := ep.symm.trans ((congrArg (fun a => S a (M k t.2)) hke).trans eu)
        exact hne (CoreInit.congrArg2 Prod.mk hfst he)
    · have hn : S p.2 t.2 ≠ 0 := (of_decide_eq_true (diff hy hv).left).resolve_left he
      obtain ⟨j, hj, hje, hjo⟩ := unique_spec (off (bij (inS hy hv) (inS hu hx)).left hn)
      refine ⟨j, .tail _ hj, (eqn j hj).mpr (of_decide_eq_true hje), ?_⟩
      intro k hk hnk hke
      cases hk with
      | head => exact he ((infinity p).symm.trans (hke.trans (infinity t)))
      | tail _ hl => exact hjo k hl hnk (decide_eq_true ((eqn k hl).mp hke))

/- The last index q denotes infinity. The residue lists below supply
   candidate signs. Their exact correlations are checked independently
   of primality and of any character-sum theorem. -/
private def conf (q : Nat) (residues : List Nat) (h j : Nat) : Int :=
  if h = j then 0 else if h = q then -1 else if j = q then 1
  else if inside (minus q j h) residues then 1 else -1

private def core (q : Nat) (residues : List Nat) (h i : Nat) : Int :=
  if h = i then 1 else conf q residues h i

private def signTest (z : Int) : Bool := decide (z = 1 ∨ z = -1)

private theorem sign_checked {z : Int} (h : signTest z = true) : Sign z := by
  change z = 1 ∨ z = -1
  exact of_decide_eq_true h

private def matrixCheck (q : Nat) (residues : List Nat) : Bool :=
  let I := interval q
  let D := interval (q+1)
  let C := conf q residues
  let W := core q residues
  distinct D && ((every I fun i => decide (sum I (W i) = 1)) &&
  every D fun h => decide (C h h = 0) &&
  ((every I fun i => signTest (W h i)) &&
   every D fun k => decide (h = k) ||
   (signTest (C h k) && (decide (dot D (C h) (C k) = 0) &&
    decide (dot I (W h) (W k) = -1)))))

private theorem certify (q : Nat) (residues : List Nat)
    (ha : arithmetic q = true) (hm : matrixCheck q residues = true) :
    Realizes (2*q*(q+1)) (2*q*(q+1)+1) := by
  let I := interval q
  let D := interval (q+1)
  let C := conf q residues
  let W := core q residues
  have sd : Simple D := distinct_simple (both hm).left
  have tests := both (both hm).right
  have row := fun {i : Nat} (hi : i ∈ D) => both (atMem tests.right hi)
  have pairs := fun {i j : Nat} (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j) =>
    both (off (atMem (both (row hi).right).right hj) hne)
  obtain ⟨valid, uniqueDir⟩ := affine_ok q ha sd
  exact design_realizes q I D C W (label q) (interval_length q) (interval_length (q+1))
    sd.right sd (fun _ hi => .tail _ hi)
    (fun _ hi _ hj hne => sign_checked (pairs hi hj hne).left)
    (fun _ hi => of_decide_eq_true (row hi).left)
    (fun _ hi _ hj hne => of_decide_eq_true (both (pairs hi hj hne).right).left)
    (fun _ hi _ hj => sign_checked (atMem (both (row hi).right).left hj))
    (fun _ hi _ hj hne => of_decide_eq_true (both (pairs hi hj hne).right).right)
    (fun _ hi => of_decide_eq_true (atMem tests.left hi)) valid uniqueDir

end Witness

open Witness

/- Delete one coordinate from the cyclic projective plane of order 3.
    The translates of {0,1,3,9} are the minus sets in length 13. -/
private def plane (i j : Nat) : Int :=
  if inside ((j + 13 - i) % 13) [0,1,3,9] then -1 else 1

set_option maxHeartbeats 600000 in
theorem frame12 : Realizes 12 13 := by
  let rs := interval 13
  let cs := interval 12
  have hd : distinct rs = true := rfl
  have he : (every rs fun i => every rs fun k =>
      decide (i = k) || decide (dot cs (plane i) (plane k) = 0 ∨
        dot cs (plane i) (plane k) = 2)) = true := rfl
  have hs := distinct_simple hd
  refine ⟨Nat, Nat, rs, cs, plane, inferInstance, inferInstance,
    interval_length _, interval_length _, hs, hs.right, ?_, ?_⟩
  · intro i _ j _
    unfold plane
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i hi k hk hne
    have e : dot cs (plane i) (plane k) = 0 ∨ dot cs (plane i) (plane k) = 2 :=
      of_decide_eq_true (off (atMem (atMem he hi) hk) hne)
    cases e with
    | inl hz => rw [hz]; exact CoreInit.znonneg_ofNat 4
    | inr ht => rw [ht]; exact CoreInit.zle_refl 4

theorem frame24 : Realizes 24 25 := certify 3 [1] rfl rfl

set_option maxHeartbeats 500000 in
theorem frame112 : Realizes 112 113 := certify 7 [1, 2, 4] rfl rfl

set_option maxHeartbeats 800000 in
theorem frame264 : Realizes 264 265 := certify 11 [1, 3, 4, 5, 9] rfl rfl

set_option maxHeartbeats 1800000 in
theorem frame760 : Realizes 760 761 :=
  certify 19 [1, 4, 5, 6, 7, 9, 11, 16, 17] rfl rfl

end BarbaFrame

end
