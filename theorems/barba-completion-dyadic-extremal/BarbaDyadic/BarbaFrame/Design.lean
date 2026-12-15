/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.BarbaFrame.Finite

@[expose] public section

namespace BarbaFrame
open CoreInit

/-- Cartesian product in the order of the input enumerations. -/
def grid {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | x :: xs, ys => ys.map (Prod.mk x) ++ grid xs ys

variable {α β : Type}

private theorem memJoin {xs ys : List α} {z : α} (hz : z ∈ xs ++ ys) :
    z ∈ xs ∨ z ∈ ys := by
  induction xs with
  | nil => exact Or.inr hz
  | cons x xs ih =>
    cases hz with
    | head => exact Or.inl (.head _)
    | tail _ h =>
      cases ih h with
      | inl h' => exact Or.inl (.tail _ h')
      | inr h' => exact Or.inr h'

private theorem memTransform {xs : List α} {f : α → β} {z : β} (hz : z ∈ xs.map f) :
    ∃ x, x ∈ xs ∧ z = f x := by
  induction xs with
  | nil => cases hz
  | cons x xs ih =>
    cases hz with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨y, hy, he⟩ := ih h
      exact ⟨y, .tail _ hy, he⟩

private theorem simpleJoin {xs ys : List α} (hx : Simple xs) (hy : Simple ys)
    (sep : ∀ z, z ∈ xs → z ∉ ys) : Simple (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    refine ⟨fun h => ?_, ih hx.right (fun z hz => sep z (.tail _ hz))⟩
    cases memJoin h with
    | inl h' => exact hx.left h'
    | inr h' => exact sep x (.head _) h'

private theorem simpleTransform {xs : List α} (hx : Simple xs) (f : α → β)
    (inj : ∀ x y, f x = f y → x = y) : Simple (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    refine ⟨fun h => ?_, ih hx.right⟩
    obtain ⟨y, hy, he⟩ := memTransform h
    exact hx.left ((inj _ _ he).symm ▸ hy)

theorem memGrid {xs : List α} {ys : List β} {z : α × β} (h : z ∈ grid xs ys) :
    z.1 ∈ xs ∧ z.2 ∈ ys := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [grid] at h
    cases memJoin h with
    | inl h' =>
      obtain ⟨y, hy, he⟩ := memTransform h'
      subst z
      exact ⟨.head _, hy⟩
    | inr h' => exact ⟨.tail _ (ih h').left, (ih h').right⟩

private theorem simpleGrid {xs : List α} {ys : List β} (hx : Simple xs) (hy : Simple ys) :
    Simple (grid xs ys) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [grid]
    refine simpleJoin (simpleTransform hy _ (fun _ _ e => congrArg Prod.snd e))
      (ih hx.right) ?_
    intro z hz ht
    obtain ⟨y, _, he⟩ := memTransform hz
    subst z
    exact hx.left (memGrid ht).left

private theorem lenJoin (xs ys : List α) : (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (nat_zero_add _).symm
  | cons x xs ih =>
    change (xs ++ ys).length + 1 = (xs.length + 1) + ys.length
    rw [ih, nat_succ_add]

private theorem lenTransform (xs : List α) (f : α → β) : (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

private theorem lenGrid (xs : List α) (ys : List β) :
    (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => exact (nat_zero_mul _).symm
  | cons x xs ih =>
    rw [grid, lenJoin, lenTransform, ih, List.length_cons,
      nat_succ_mul, nat_add_comm]

private theorem sumJoin (xs ys : List α) (f : α → Int) :
    sum (xs ++ ys) f = sum xs f + sum ys f := by
  induction xs with
  | nil => exact (zzero_add _).symm
  | cons x xs ih =>
    change f x + sum (xs ++ ys) f = (f x + sum xs f) + sum ys f
    rw [ih, zadd_assoc]

private theorem sumTransform (xs : List α) (g : α → β) (f : β → Int) :
    sum (xs.map g) f = sum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f (g x) + ·) ih

theorem sum_grid (xs : List α) (ys : List β) (f : α × β → Int) :
    sum (grid xs ys) f = sum xs (fun x => sum ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [grid, sumJoin, sumTransform, ih]
    rfl


/- In a cell (j,i) two adjacent columns carry the two signs.
   The two row families are indexed by points and by pairs of directions. -/
private abbrev Column := Nat × Nat × Bool
private abbrev Point := Nat × Nat
private abbrev Mat := Nat → Nat → Int

private def leftRow (W : Mat) (L : Point → Nat → Nat) (p : Point) (z : Column) : Int :=
  W (L p z.1) z.2.1

private def rightRow (C W : Mat) (u : Point) (z : Column) : Int :=
  if u.1 = z.1 then 1 else
    let t := C u.1 z.1 * W u.2 z.2.1
    if z.2.2 then t else -t

private def block (I : List Nat) (f g : Column → Int) (j : Nat) : Int :=
  sum I (fun i => f (j,i,true) * g (j,i,true) + f (j,i,false) * g (j,i,false))

private theorem expandDot (D I : List Nat) (f g : Column → Int) :
    dot (grid D (grid I [true,false])) f g = sum D (block I f g) := by
  unfold dot
  rw [sum_grid]
  apply sum_congr
  intro j _
  rw [sum_grid]
  apply sum_congr
  intro i _
  change f (j,i,true) * g (j,i,true) + (f (j,i,false) * g (j,i,false) + 0) = _
  rw [zadd_zero]

private theorem cancelBlocks (D I : List Nat) (sd : Simple D)
    (size : card D = card I + 1) (f : Nat → Int)
    (j : Nat) (hj : j ∈ D) (big : f j = 2 * card I)
    (rest : ∀ k, k ∈ D → j ≠ k → f k = -2) : sum D f = 0 := by
  have plus : f j = -2 + card D * 2 := by
    rw [big, size, zadd_mul, zone_mul, zadd_comm (-2), zadd_assoc, zadd_neg_self,
      zadd_zero, zmul_comm]
  rw [sum_diag D sd j hj f (fun _ => -2) (card D * 2) plus rest,
    sum_const, zmul_neg, zneg_add_self]

private theorem leftBlock (I : List Nat) (W : Mat) (L : Point → Nat → Nat)
    (p t : Point) (j : Nat) :
    block I (leftRow W L p) (leftRow W L t) j = 2 * dot I (W (L p j)) (W (L t j)) := by
  unfold block leftRow dot
  rw [← mul_sum]
  exact sum_congr I (fun _ _ => (ztwo_mul _).symm)

private theorem rightAt (C W : Mat) (u : Point) (i : Nat) (b : Bool) :
    rightRow C W u (u.1,i,b) = 1 := by
  unfold rightRow
  exact ite_eq_left rfl

private theorem crossBlock (I : List Nat) (C W : Mat) (L : Point → Nat → Nat)
    (p u : Point) :
    block I (leftRow W L p) (rightRow C W u) u.1 = 2 * sum I (W (L p u.1)) := by
  unfold block
  rw [← mul_sum]
  apply sum_congr
  intro i _
  rw [rightAt, rightAt, zmul_one, zmul_one, ztwo_mul]
  rfl

private theorem rightOff (C W : Mat) (u : Point) (j i : Nat) (hj : u.1 ≠ j) :
    rightRow C W u (j,i,true) = C u.1 j * W u.2 i ∧
    rightRow C W u (j,i,false) = -(C u.1 j * W u.2 i) := by
  unfold rightRow
  exact ⟨ite_eq_right hj, ite_eq_right hj⟩

private theorem crossZero (I : List Nat) (C W : Mat) (L : Point → Nat → Nat)
    (p u : Point) (j : Nat) (hj : u.1 ≠ j) :
    block I (leftRow W L p) (rightRow C W u) j = 0 := by
  refine (sum_congr I (g := fun _ => 0) ?_).trans ((sum_const I 0).trans (zmul_zero _))
  intro i _
  rw [(rightOff C W u j i hj).left, (rightOff C W u j i hj).right, zmul_neg]
  exact zadd_neg_self _

private theorem rightBoth (I : List Nat) (C W : Mat) (u v : Point) (j : Nat)
    (hu : u.1 ≠ j) (hv : v.1 ≠ j) :
    block I (rightRow C W u) (rightRow C W v) j =
      (C u.1 j * C v.1 j) * (2 * dot I (W u.2) (W v.2)) := by
  unfold block dot
  rw [← mul_sum, ← mul_sum]
  apply sum_congr
  intro i _
  rw [(rightOff C W u j i hu).left, (rightOff C W u j i hu).right,
      (rightOff C W v j i hv).left, (rightOff C W v j i hv).right,
      zneg_mul_neg, zmul_swap_pair, ztwo_mul, zmul_add]

private theorem rightOne (I : List Nat) (C W : Mat) (u v : Point) (huv : u.1 ≠ v.1) :
    block I (rightRow C W u) (rightRow C W v) u.1 = 0 := by
  refine (sum_congr I (g := fun _ => 0) ?_).trans ((sum_const I 0).trans (zmul_zero _))
  intro i _
  have off := rightOff C W v u.1 i (fun h => huv h.symm)
  rw [rightAt, rightAt, off.left, off.right, zone_mul, zone_mul, zadd_neg_self]

private theorem blockSym (I : List Nat) (f g : Column → Int) (j : Nat) :
    block I f g j = block I g f j :=
  sum_congr I (fun _ _ => CoreInit.congrArg2 (· + ·) (zmul_comm _ _) (zmul_comm _ _))


private theorem rightApart (I D : List Nat) (C W : Mat)
    (zc : ∀ h, h ∈ D → C h h = 0)
    (cc : ∀ h, h ∈ D → ∀ k, k ∈ D → h ≠ k → dot D (C h) (C k) = 0)
    (u v : Point) (hu : u.1 ∈ D) (hv : v.1 ∈ D) (huv : u.1 ≠ v.1) :
    sum D (block I (rightRow C W u) (rightRow C W v)) = 0 := by
  have hh : sum D (fun j => (C u.1 j * C v.1 j) * (2 * dot I (W u.2) (W v.2))) = 0 := by
    rw [sum_mul]
    exact (congrArg (· * (2 * dot I (W u.2) (W v.2))) (cc _ hu _ hv huv)).trans (zzero_mul _)
  refine Eq.trans (sum_congr D ?_) hh
  intro j _
  cases decEq u.1 j with
  | isTrue he =>
    subst j
    rw [rightOne I C W u v huv, zc _ hu, zzero_mul, zzero_mul]
  | isFalse ne =>
    cases decEq v.1 j with
    | isTrue he =>
      subst j
      rw [blockSym, rightOne I C W v u (fun h => huv h.symm), zc _ hv, zmul_zero, zzero_mul]
    | isFalse nf => exact rightBoth I C W u v j ne nf

private theorem rightSame (I D : List Nat) (C W : Mat)
    (sd : Simple D) (size : card D = card I + 1)
    (sc : ∀ h, h ∈ D → ∀ j, j ∈ D → h ≠ j → Sign (C h j))
    (ww : ∀ r, r ∈ D → ∀ s, s ∈ D → r ≠ s → dot I (W r) (W s) = -1)
    (h r s : Nat) (hh : h ∈ D) (hr : r ∈ D) (hs : s ∈ D) (hrs : r ≠ s) :
    sum D (block I (rightRow C W (h,r)) (rightRow C W (h,s))) = 0 := by
  refine cancelBlocks D I sd size _ h hh ?_ ?_
  · have aux : sum I (fun _ => (2 : Int)) = 2 * card I :=
      (sum_const I 2).trans (zmul_comm _ _)
    refine Eq.trans (sum_congr I ?_) aux
    intro i _
    rw [rightAt, rightAt, rightAt, rightAt]
    rfl
  · intro k hk ne
    rw [rightBoth I C W (h,r) (h,s) k ne ne]
    change (C h k * C h k) * (2 * dot I (W r) (W s)) = -2
    rw [sign_sq (sc h hh k hk ne), ww r hr s hs hrs]
    rfl

private theorem rowCount (q : Nat) :
    q*q + (q+1)*(q+1) = 2*q*(q+1)+1 := by
  rw [nat_succ_mul q (q+1), nat_add_succ _ q, nat_add_succ _ (_+q), ← nat_add_assoc,
    nat_add_comm (q*q) (q*(q+1)), nat_add_assoc (q*(q+1)) (q*q) q,
    ← nat_mul_succ q q, nat_two_mul_af, nat_add_mul_af]

private theorem colCount (q : Nat) : (q+1) * (q*2) = 2*q*(q+1) := by
  rw [nat_mul_comm (q+1), nat_mul_comm q 2]

private abbrev Row := Sum Point Point

private def rowList (I D : List Nat) : List Row :=
  (grid I I).map Sum.inl ++ (grid D D).map Sum.inr

private theorem simpleRows (I D : List Nat) (si : Simple I) (sd : Simple D) :
    Simple (rowList I D) := by
  refine simpleJoin (simpleTransform (simpleGrid si si) _ ?_)
    (simpleTransform (simpleGrid sd sd) _ ?_) ?_
  · intro x y e
    cases e
    rfl
  · intro x y e
    cases e
    rfl
  · intro z hz ht
    obtain ⟨x, _, ex⟩ := memTransform hz
    obtain ⟨y, _, ey⟩ := memTransform ht
    cases ex.symm.trans ey

private theorem rowCases {I D : List Nat} {z : Row} (hz : z ∈ rowList I D) :
    (∃ p, p ∈ grid I I ∧ z = Sum.inl p) ∨ (∃ u, u ∈ grid D D ∧ z = Sum.inr u) := by
  cases memJoin hz with
  | inl h => exact Or.inl (memTransform h)
  | inr h => exact Or.inr (memTransform h)

private theorem simpleBits : Simple [true,false] := by
  refine ⟨?_, (fun h => nomatch h), True.intro⟩
  intro h
  cases h with
  | tail _ ht => cases ht

private theorem rightSign (C W : Mat) (u : Point) (j i : Nat) (b : Bool)
    (sc : u.1 ≠ j → Sign (C u.1 j)) (sw : Sign (W u.2 i)) :
    Sign (rightRow C W u (j,i,b)) := by
  cases decEq u.1 j with
  | isTrue e =>
    subst j
    exact Or.inl (rightAt C W u i b)
  | isFalse ne =>
    have pos := sign_mul (sc ne) sw
    cases b with
    | true =>
      rw [(rightOff C W u j i ne).left]
      exact pos
    | false =>
      rw [(rightOff C W u j i ne).right]
      cases pos with
      | inl h => exact Or.inr (congrArg Neg.neg h)
      | inr h => exact Or.inl ((congrArg Neg.neg h).trans (zneg_neg 1))

/-- Doubled projective coordinates and a conference array give an extra
    sign line in dimension 2q(q+1). The proof uses pairwise coincidences
    of labels only, so the finite-field inputs can be checked separately. -/
theorem design_realizes (q : Nat) (I D : List Nat) (C W : Nat → Nat → Int)
    (L : Nat × Nat → Nat → Nat) (lenI : I.length = q) (lenD : D.length = q+1)
    (si : Simple I) (sd : Simple D) (sub : ∀ i, i ∈ I → i ∈ D)
    (sc : ∀ h, h ∈ D → ∀ j, j ∈ D → h ≠ j → Sign (C h j))
    (zc : ∀ h, h ∈ D → C h h = 0)
    (cc : ∀ h, h ∈ D → ∀ k, k ∈ D → h ≠ k → dot D (C h) (C k) = 0)
    (sw : Signed D I W)
    (ww : ∀ r, r ∈ D → ∀ s, s ∈ D → r ≠ s → dot I (W r) (W s) = -1)
    (kw : ∀ i, i ∈ I → sum I (W i) = 1)
    (valid : ∀ p, p ∈ grid I I → ∀ j, j ∈ D → L p j ∈ I)
    (one : ∀ p, p ∈ grid I I → ∀ t, t ∈ grid I I → p ≠ t →
      ∃ j, j ∈ D ∧ L p j = L t j ∧ ∀ k, k ∈ D → j ≠ k → L p k ≠ L t k) :
    Realizes (2*q*(q+1)) (2*q*(q+1)+1) := by
  let cols := grid D (grid I [true,false])
  let X : Row → Column → Int := Sum.elim (leftRow W L) (rightRow C W)
  have size : card D = card I + 1 := by
    unfold card
    rw [lenD, lenI]
    rfl
  have cross (p u : Point) (hp : p ∈ grid I I) (hu : u ∈ grid D D) :
      dot cols (X (.inl p)) (X (.inr u)) = 2 := by
    have hh := (memGrid hu).left
    change dot (grid D (grid I [true,false])) (leftRow W L p) (rightRow C W u) = 2
    rw [expandDot, single D sd u.1 hh _ (fun j _ hj => crossZero I C W L p u j hj),
      crossBlock, kw _ (valid p hp _ hh)]
    rfl
  have left (p t : Point) (hp : p ∈ grid I I) (ht : t ∈ grid I I) (ne : p ≠ t) :
      dot cols (X (.inl p)) (X (.inl t)) = 0 := by
    obtain ⟨j, hj, eq, rest⟩ := one p hp t ht ne
    change dot (grid D (grid I [true,false])) (leftRow W L p) (leftRow W L t) = 0
    rw [expandDot]
    refine cancelBlocks D I sd size _ j hj ?_ ?_
    · rw [leftBlock, eq, dot_self I _ (sw _ (sub _ (valid t ht j hj)))]
    · intro k hk nk
      rw [leftBlock, ww _ (sub _ (valid p hp k hk)) _ (sub _ (valid t ht k hk)) (rest k hk nk)]
      rfl
  have right (u v : Point) (hu : u ∈ grid D D) (hv : v ∈ grid D D) (ne : u ≠ v) :
      dot cols (X (.inr u)) (X (.inr v)) = 0 := by
    change dot (grid D (grid I [true,false])) (rightRow C W u) (rightRow C W v) = 0
    rw [expandDot]
    obtain ⟨h,r⟩ := u
    obtain ⟨k,s⟩ := v
    have uh : h ∈ D := (memGrid hu).left
    have vk : k ∈ D := (memGrid hv).left
    cases decEq h k with
    | isFalse hn => exact rightApart I D C W zc cc _ _ uh vk hn
    | isTrue he =>
      subst k
      exact rightSame I D C W sd size sc ww h r s uh (memGrid hu).right
        (memGrid hv).right (fun e => ne (congrArg (Prod.mk h) e))
  refine ⟨Row, Column, rowList I D, cols, X, inferInstance, inferInstance, ?_, ?_,
    simpleRows I D si sd, simpleGrid sd (simpleGrid si simpleBits), ?_, ?_⟩
  · unfold cols
    rw [lenGrid, lenGrid, lenI, lenD]
    exact colCount q
  · unfold rowList
    rw [lenJoin, lenTransform, lenTransform, lenGrid, lenGrid, lenI, lenD]
    exact rowCount q
  · intro z hz c hc
    obtain ⟨j,i,b⟩ := c
    have hj : j ∈ D := (memGrid hc).left
    have hi : i ∈ I := (memGrid (memGrid hc).right).left
    cases rowCases hz with
    | inl h =>
      obtain ⟨p, hp, e⟩ := h
      subst z
      exact sw _ (sub _ (valid p hp j hj)) i hi
    | inr h =>
      obtain ⟨u, hu, e⟩ := h
      subst z
      exact rightSign C W u j i b (sc _ (memGrid hu).left _ hj) (sw _ (memGrid hu).right i hi)
  · intro z hz w hw ne
    cases rowCases hz with
    | inl h =>
      obtain ⟨p, hp, e⟩ := h
      subst z
      cases rowCases hw with
      | inl g =>
        obtain ⟨t, ht, f⟩ := g
        subst w
        rw [left p t hp ht (fun e' => ne (congrArg Sum.inl e'))]
        exact znonneg_ofNat 4
      | inr g =>
        obtain ⟨u, hu, f⟩ := g
        subst w
        rw [cross p u hp hu]
        exact zle_refl 4
    | inr h =>
      obtain ⟨u, hu, e⟩ := h
      subst z
      cases rowCases hw with
      | inl g =>
        obtain ⟨p, hp, f⟩ := g
        subst w
        rw [dot_sym, cross p u hp hu]
        exact zle_refl 4
      | inr g =>
        obtain ⟨v, hv, f⟩ := g
        subst w
        rw [right u v hu hv (fun e' => ne (congrArg Sum.inr e'))]
        exact znonneg_ofNat 4

end BarbaFrame

end
