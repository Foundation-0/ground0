/-
SPDX-License-Identifier: Apache-2.0
Ground0PolyTr: Clean-room Pure-Init Lean 4.36.0 formalization of finite
polynomial functors (Poly), finite-horizon polynomial trees (PolyTr_U),
constructive non-existence of trace-preserving finite products (Remark 7.20 /
3.15 obstruction), all-depth symmetric monoidal closure (Theorem 8.21), and
closure of finite-state traced dynamical coalitions (OrgTr) under sequential,
parallel, and feedback composition.

Mathematical attribution: David I. Spivak, "Interactions that reshape the
interfaces of the interacting parties", arXiv:2602.17917v1 (CC-BY-4.0).
Formalized clean-room in Pure-Init Lean 4.36.0 (zero external deps, [] axioms).
-/

namespace Ground0PolyTr

/-! ## Section 1: Pure-Init Finite Sum & Product Bijections (Zero Div/Mod Axioms) -/

/-- Constructive `PSum` decision for `k < m` vs `m ≤ k` without `Classical.choice`. -/
def natDecLtSum : (k m : Nat) → PSum (k < m) (m ≤ k)
  | 0, 0 => PSum.inr (Nat.le_refl 0)
  | 0, m + 1 => PSum.inl (Nat.zero_lt_succ m)
  | k + 1, 0 => PSum.inr (Nat.zero_le (k + 1))
  | k + 1, m + 1 =>
      match natDecLtSum k m with
      | PSum.inl h => PSum.inl (Nat.succ_lt_succ h)
      | PSum.inr h => PSum.inr (Nat.succ_le_succ h)

theorem nat_sub_lt_of_lt_add {m n k : Nat} (hle : m ≤ k) (hlt : k < m + n) : k - m < n := by
  induction m generalizing k with
  | zero =>
      rw [Nat.sub_zero]
      rw [Nat.zero_add] at hlt
      exact hlt
  | succ m ih =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero m hle)
      | succ k =>
          rw [Nat.succ_sub_succ_eq_sub]
          rw [Nat.succ_add] at hlt
          exact ih (Nat.le_of_succ_le_succ hle) (Nat.le_of_succ_le_succ hlt)

theorem nat_add_sub_cancel_left_pt (m a : Nat) : m + a - m = a := by
  induction m with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ m ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

theorem nat_add_sub_of_le_pt {m k : Nat} (h : m ≤ k) : m + (k - m) = k := by
  induction m generalizing k with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ m ih =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero m h)
      | succ k =>
          rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
          exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

/-- Value-preserving `Fin` cast along an index equality `a = b`. -/
def finCast {a b : Nat} (h : a = b) (x : Fin a) : Fin b :=
  ⟨x.val, by rw [← h]; exact x.isLt⟩

theorem finCast_val {a b : Nat} (h : a = b) (x : Fin a) : (finCast h x).val = x.val := rfl

def finSumEncode {m n : Nat} : Sum (Fin m) (Fin n) → Fin (m + n)
  | Sum.inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩
  | Sum.inr j => ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

def finSumDecode (m n : Nat) (k : Fin (m + n)) : Sum (Fin m) (Fin n) :=
  match natDecLtSum k.val m with
  | PSum.inl hlt => Sum.inl ⟨k.val, hlt⟩
  | PSum.inr hge => Sum.inr ⟨k.val - m, nat_sub_lt_of_lt_add hge k.isLt⟩

theorem finSum_encode_decode (m n : Nat) (k : Fin (m + n)) :
    finSumEncode (finSumDecode m n k) = k := by
  unfold finSumDecode
  cases natDecLtSum k.val m with
  | inl _ => exact Fin.ext rfl
  | inr hge => exact Fin.ext (nat_add_sub_of_le_pt hge)

theorem finSum_decode_encode_inl {m n : Nat} (i : Fin m) :
    finSumDecode m n (finSumEncode (Sum.inl i)) = Sum.inl i := by
  unfold finSumDecode finSumEncode
  cases natDecLtSum i.val m with
  | inl _ => exact congrArg Sum.inl (Fin.ext rfl)
  | inr hge => exact False.elim (Nat.not_lt_of_ge hge i.isLt)

theorem finSum_decode_encode_inr {m n : Nat} (j : Fin n) :
    finSumDecode m n (finSumEncode (Sum.inr j)) = Sum.inr j := by
  unfold finSumDecode finSumEncode
  cases natDecLtSum (m + j.val) m with
  | inl hlt => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_right m j.val) hlt)
  | inr _ => exact congrArg Sum.inr (Fin.ext (nat_add_sub_cancel_left_pt m j.val))

theorem finSum_decode_encode {m n : Nat} (x : Sum (Fin m) (Fin n)) :
    finSumDecode m n (finSumEncode x) = x := by
  cases x with
  | inl i => exact finSum_decode_encode_inl i
  | inr j => exact finSum_decode_encode_inr j

/-- Constructive bijection `Fin m × Fin n ≃ Fin (m * n)` by recursion on `n`
(`m * (n + 1) = m * n + m` is definitional in Lean 4). -/
def finProdEncode : {m n : Nat} → Fin m → Fin n → Fin (m * n)
  | _, 0, _, j => Fin.elim0 j
  | _, n + 1, i, j =>
      match natDecLtSum j.val n with
      | PSum.inl hlt => finSumEncode (Sum.inl (finProdEncode i ⟨j.val, hlt⟩))
      | PSum.inr _   => finSumEncode (Sum.inr i)

def finProdDecode : (m n : Nat) → Fin (m * n) → Fin m × Fin n
  | _, 0, k => Fin.elim0 k
  | m, n + 1, k =>
      match finSumDecode (m * n) m k with
      | Sum.inl k' =>
          let p := finProdDecode m n k'
          (p.1, ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (Nat.le_succ n)⟩)
      | Sum.inr i => (i, ⟨n, Nat.lt_succ_self n⟩)

theorem finProd_encode_decode (m n : Nat) (k : Fin (m * n)) :
    finProdEncode (finProdDecode m n k).1 (finProdDecode m n k).2 = k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
      unfold finProdDecode
      cases hdec : finSumDecode (m * n) m k with
      | inl k' =>
          change finProdEncode (finProdDecode m n k').1
              ⟨(finProdDecode m n k').2.val,
                Nat.lt_of_lt_of_le (finProdDecode m n k').2.isLt (Nat.le_succ n)⟩ = k
          unfold finProdEncode
          cases natDecLtSum (finProdDecode m n k').2.val n with
          | inl hlt =>
              change finSumEncode (Sum.inl (finProdEncode (finProdDecode m n k').1 ⟨(finProdDecode m n k').2.val, hlt⟩)) = k
              have hfin : (⟨(finProdDecode m n k').2.val, hlt⟩ : Fin n) = (finProdDecode m n k').2 :=
                Fin.ext rfl
              rw [hfin, ih k']
              have hed := finSum_encode_decode (m * n) m k
              rw [hdec] at hed
              exact hed
          | inr hge =>
              exact False.elim (Nat.not_lt_of_ge hge (finProdDecode m n k').2.isLt)
      | inr i =>
          change finProdEncode i ⟨n, Nat.lt_succ_self n⟩ = k
          unfold finProdEncode
          cases natDecLtSum n n with
          | inl hlt => exact False.elim (Nat.not_lt_of_ge (Nat.le_refl n) hlt)
          | inr _ =>
              have hed := finSum_encode_decode (m * n) m k
              rw [hdec] at hed
              exact hed

theorem finProd_decode_encode {m n : Nat} (i : Fin m) (j : Fin n) :
    finProdDecode m n (finProdEncode i j) = (i, j) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
      unfold finProdEncode
      cases natDecLtSum j.val n with
      | inl hlt =>
          unfold finProdDecode
          rw [finSum_decode_encode_inl]
          change ((finProdDecode m n (finProdEncode i ⟨j.val, hlt⟩)).1,
            ⟨(finProdDecode m n (finProdEncode i ⟨j.val, hlt⟩)).2.val, _⟩) = (i, j)
          have hrec := ih ⟨j.val, hlt⟩
          have h1 : (finProdDecode m n (finProdEncode i ⟨j.val, hlt⟩)).1 = i := congrArg Prod.fst hrec
          have h2 : (finProdDecode m n (finProdEncode i ⟨j.val, hlt⟩)).2.val = j.val :=
            congrArg (fun p => p.2.val) hrec
          rw [h1]
          exact congrArg (Prod.mk i) (Fin.ext h2)
      | inr hge =>
          unfold finProdDecode
          rw [finSum_decode_encode_inr]
          have hj : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = j :=
            Fin.ext (Nat.le_antisymm hge (Nat.le_of_succ_le_succ j.isLt))
          rw [hj]

/-! ## Section 2: Concrete Finite Polynomial Functors `FinPoly` & Dependent Lenses `PolyHom` -/

/-- A concrete finite polynomial functor `p = Σ_{i : Fin nPos} y^{dir i}`. -/
structure FinPoly where
  nPos : Nat
  dir : Fin nPos → Nat

/-- A dependent lens (morphism of polynomial functors) `p → q`. -/
structure PolyHom (p q : FinPoly) where
  onPos : Fin p.nPos → Fin q.nPos
  onDir : (i : Fin p.nPos) → Fin (q.dir (onPos i)) → Fin (p.dir i)

/-- Pointwise extensional equivalence of `PolyHom`s (requires zero `funext` / `propext`). -/
def PolyHom.Equiv {p q : FinPoly} (f g : PolyHom p q) : Prop :=
  (∀ i : Fin p.nPos, f.onPos i = g.onPos i) ∧
  (∀ (i : Fin p.nPos) (d1 : Fin (q.dir (f.onPos i))) (d2 : Fin (q.dir (g.onPos i))),
    d1.val = d2.val → f.onDir i d1 = g.onDir i d2)

def PolyHom.id (p : FinPoly) : PolyHom p p where
  onPos := fun i => i
  onDir := fun _ d => d

def PolyHom.comp {p q r : FinPoly} (f : PolyHom p q) (g : PolyHom q r) : PolyHom p r where
  onPos := fun i => g.onPos (f.onPos i)
  onDir := fun i d => f.onDir i (g.onDir (f.onPos i) d)

theorem polyHom_equiv_refl {p q : FinPoly} (f : PolyHom p q) : PolyHom.Equiv f f :=
  ⟨fun _ => rfl, fun i _ _ h => congrArg (f.onDir i) (Fin.ext h)⟩

theorem polyHom_equiv_symm {p q : FinPoly} {f g : PolyHom p q} (h : PolyHom.Equiv f g) :
    PolyHom.Equiv g f :=
  ⟨fun i => (h.1 i).symm, fun i d1 d2 hv => (h.2 i d2 d1 hv.symm).symm⟩

theorem polyHom_equiv_trans {p q : FinPoly} {f g h : PolyHom p q}
    (h1 : PolyHom.Equiv f g) (h2 : PolyHom.Equiv g h) : PolyHom.Equiv f h := by
  refine ⟨fun i => Eq.trans (h1.1 i) (h2.1 i), ?_⟩
  intro i d1 d3 hv
  have hlt : d1.val < q.dir (g.onPos i) := by
    rw [← h1.1 i]
    exact d1.isLt
  exact Eq.trans (h1.2 i d1 ⟨d1.val, hlt⟩ rfl) (h2.2 i ⟨d1.val, hlt⟩ d3 hv)

theorem polyHom_comp_id_left {p q : FinPoly} (f : PolyHom p q) :
    PolyHom.Equiv (PolyHom.comp (PolyHom.id p) f) f :=
  polyHom_equiv_refl f

theorem polyHom_comp_id_right {p q : FinPoly} (f : PolyHom p q) :
    PolyHom.Equiv (PolyHom.comp f (PolyHom.id q)) f :=
  polyHom_equiv_refl f

theorem polyHom_comp_assoc {p q r s : FinPoly}
    (f : PolyHom p q) (g : PolyHom q r) (h : PolyHom r s) :
    PolyHom.Equiv (PolyHom.comp (PolyHom.comp f g) h) (PolyHom.comp f (PolyHom.comp g h)) :=
  polyHom_equiv_refl (PolyHom.comp (PolyHom.comp f g) h)

/-- Canonical building-block polynomials: `0`, `1 = y^0`, `y = y^1`, and `y^k`. -/
def zeroPoly : FinPoly := { nPos := 0, dir := fun i => Fin.elim0 i }
def onePoly : FinPoly := { nPos := 1, dir := fun _ => 0 }
def yPoly : FinPoly := { nPos := 1, dir := fun _ => 1 }
def corollaPoly (k : Nat) : FinPoly := { nPos := 1, dir := fun _ => k }

/-- Finite coproduct `p + q` in `FinPoly`. -/
def coprodDir (p q : FinPoly) (k : Fin (p.nPos + q.nPos)) : Nat :=
  match finSumDecode p.nPos q.nPos k with
  | Sum.inl i => p.dir i
  | Sum.inr j => q.dir j

theorem coprodDir_inl (p q : FinPoly) (i : Fin p.nPos) :
    coprodDir p q (finSumEncode (Sum.inl i)) = p.dir i := by
  unfold coprodDir
  rw [finSum_decode_encode_inl]

theorem coprodDir_inr (p q : FinPoly) (j : Fin q.nPos) :
    coprodDir p q (finSumEncode (Sum.inr j)) = q.dir j := by
  unfold coprodDir
  rw [finSum_decode_encode_inr]

def FinPoly.coprod (p q : FinPoly) : FinPoly where
  nPos := p.nPos + q.nPos
  dir := coprodDir p q

def FinPoly.inl (p q : FinPoly) : PolyHom p (FinPoly.coprod p q) where
  onPos := fun i => finSumEncode (Sum.inl i)
  onDir := fun i d => finCast (coprodDir_inl p q i) d

def FinPoly.inr (p q : FinPoly) : PolyHom q (FinPoly.coprod p q) where
  onPos := fun j => finSumEncode (Sum.inr j)
  onDir := fun j d => finCast (coprodDir_inr p q j) d

def coprodElimPos {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (k : Fin (p.nPos + q.nPos)) : Fin r.nPos :=
  match finSumDecode p.nPos q.nPos k with
  | Sum.inl i => f.onPos i
  | Sum.inr j => g.onPos j

theorem coprodElimPos_inl {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r) (i : Fin p.nPos) :
    coprodElimPos f g (finSumEncode (Sum.inl i)) = f.onPos i := by
  unfold coprodElimPos
  rw [finSum_decode_encode_inl]

theorem coprodElimPos_inr {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r) (j : Fin q.nPos) :
    coprodElimPos f g (finSumEncode (Sum.inr j)) = g.onPos j := by
  unfold coprodElimPos
  rw [finSum_decode_encode_inr]

def coprodElimDirAux {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (k : Fin (p.nPos + q.nPos)) (s : Sum (Fin p.nPos) (Fin q.nPos))
    (hs : finSumDecode p.nPos q.nPos k = s) (d : Fin (r.dir (coprodElimPos f g k))) :
    Fin (coprodDir p q k) :=
  match s, hs with
  | Sum.inl i, hs =>
      have hpos : coprodElimPos f g k = f.onPos i := by unfold coprodElimPos; rw [hs]
      have hdir : p.dir i = coprodDir p q k := by unfold coprodDir; rw [hs]
      finCast hdir (f.onDir i (finCast (congrArg r.dir hpos) d))
  | Sum.inr j, hs =>
      have hpos : coprodElimPos f g k = g.onPos j := by unfold coprodElimPos; rw [hs]
      have hdir : q.dir j = coprodDir p q k := by unfold coprodDir; rw [hs]
      finCast hdir (g.onDir j (finCast (congrArg r.dir hpos) d))

def coprodElimDir {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (k : Fin (p.nPos + q.nPos)) (d : Fin (r.dir (coprodElimPos f g k))) :
    Fin (coprodDir p q k) :=
  coprodElimDirAux f g k (finSumDecode p.nPos q.nPos k) rfl d

def FinPoly.coprodElim {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r) :
    PolyHom (FinPoly.coprod p q) r where
  onPos := coprodElimPos f g
  onDir := coprodElimDir f g

theorem coprodElimDirAux_val_inl {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (k : Fin (p.nPos + q.nPos)) (i : Fin p.nPos) (hs : finSumDecode p.nPos q.nPos k = Sum.inl i)
    (d1 : Fin (r.dir (coprodElimPos f g k))) (d2 : Fin (r.dir (f.onPos i))) (hv : d1.val = d2.val) :
    (coprodElimDirAux f g k (finSumDecode p.nPos q.nPos k) rfl d1).val = (f.onDir i d2).val := by
  have haux : ∀ (s : Sum (Fin p.nPos) (Fin q.nPos)) (he : finSumDecode p.nPos q.nPos k = s),
      s = Sum.inl i → (coprodElimDirAux f g k s he d1).val = (f.onDir i d2).val := by
    intro s he hsi
    subst hsi
    change (f.onDir i (finCast _ d1)).val = (f.onDir i d2).val
    exact congrArg Fin.val (congrArg (f.onDir i) (Fin.ext hv))
  exact haux (finSumDecode p.nPos q.nPos k) rfl hs

theorem coprodElimDirAux_val_inr {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (k : Fin (p.nPos + q.nPos)) (j : Fin q.nPos) (hs : finSumDecode p.nPos q.nPos k = Sum.inr j)
    (d1 : Fin (r.dir (coprodElimPos f g k))) (d2 : Fin (r.dir (g.onPos j))) (hv : d1.val = d2.val) :
    (coprodElimDirAux f g k (finSumDecode p.nPos q.nPos k) rfl d1).val = (g.onDir j d2).val := by
  have haux : ∀ (s : Sum (Fin p.nPos) (Fin q.nPos)) (he : finSumDecode p.nPos q.nPos k = s),
      s = Sum.inr j → (coprodElimDirAux f g k s he d1).val = (g.onDir j d2).val := by
    intro s he hsj
    subst hsj
    change (g.onDir j (finCast _ d1)).val = (g.onDir j d2).val
    exact congrArg Fin.val (congrArg (g.onDir j) (Fin.ext hv))
  exact haux (finSumDecode p.nPos q.nPos k) rfl hs

theorem coprodElimDir_val_inl {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (i : Fin p.nPos) (d1 : Fin (r.dir (coprodElimPos f g (finSumEncode (Sum.inl i)))))
    (d2 : Fin (r.dir (f.onPos i))) (hv : d1.val = d2.val) :
    (coprodElimDir f g (finSumEncode (Sum.inl i)) d1).val = (f.onDir i d2).val :=
  coprodElimDirAux_val_inl f g (finSumEncode (Sum.inl i)) i (finSum_decode_encode_inl i) d1 d2 hv

theorem coprodElimDir_val_inr {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (j : Fin q.nPos) (d1 : Fin (r.dir (coprodElimPos f g (finSumEncode (Sum.inr j)))))
    (d2 : Fin (r.dir (g.onPos j))) (hv : d1.val = d2.val) :
    (coprodElimDir f g (finSumEncode (Sum.inr j)) d1).val = (g.onDir j d2).val :=
  coprodElimDirAux_val_inr f g (finSumEncode (Sum.inr j)) j (finSum_decode_encode_inr j) d1 d2 hv

theorem poly_coprod_inl {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r) :
    PolyHom.Equiv (PolyHom.comp (FinPoly.inl p q) (FinPoly.coprodElim f g)) f :=
  ⟨fun i => coprodElimPos_inl f g i,
   fun i d1 d2 hv => Fin.ext (coprodElimDir_val_inl f g i d1 d2 hv)⟩

theorem poly_coprod_inr {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r) :
    PolyHom.Equiv (PolyHom.comp (FinPoly.inr p q) (FinPoly.coprodElim f g)) g :=
  ⟨fun j => coprodElimPos_inr f g j,
   fun j d1 d2 hv => Fin.ext (coprodElimDir_val_inr f g j d1 d2 hv)⟩

theorem poly_coprod_unique {p q r : FinPoly} (f : PolyHom p r) (g : PolyHom q r)
    (h : PolyHom (FinPoly.coprod p q) r)
    (hl : PolyHom.Equiv (PolyHom.comp (FinPoly.inl p q) h) f)
    (hr : PolyHom.Equiv (PolyHom.comp (FinPoly.inr p q) h) g) :
    PolyHom.Equiv h (FinPoly.coprodElim f g) := by
  refine ⟨?_, ?_⟩
  · intro k
    have hed := finSum_encode_decode p.nPos q.nPos k
    cases hdec : finSumDecode p.nPos q.nPos k with
    | inl i =>
        rw [hdec] at hed
        rw [← hed]
        exact Eq.trans (hl.1 i) (coprodElimPos_inl f g i).symm
    | inr j =>
        rw [hdec] at hed
        rw [← hed]
        exact Eq.trans (hr.1 j) (coprodElimPos_inr f g j).symm
  · intro k d1 d2 hv
    have hed := finSum_encode_decode p.nPos q.nPos k
    cases hdec : finSumDecode p.nPos q.nPos k with
    | inl i =>
        rw [hdec] at hed
        subst hed
        have hd2 : d2.val < r.dir (f.onPos i) := by
          rw [← coprodElimPos_inl f g i]
          exact d2.isLt
        have hstep := hl.2 i d1 ⟨d2.val, hd2⟩ hv
        have hval := coprodElimDir_val_inl f g i d2 ⟨d2.val, hd2⟩ rfl
        have hlval : (h.onDir (finSumEncode (Sum.inl i)) d1).val =
            ((PolyHom.comp (FinPoly.inl p q) h).onDir i d1).val := rfl
        apply Fin.ext
        exact Eq.trans hlval (Eq.trans (congrArg Fin.val hstep) hval.symm)
    | inr j =>
        rw [hdec] at hed
        subst hed
        have hd2 : d2.val < r.dir (g.onPos j) := by
          rw [← coprodElimPos_inr f g j]
          exact d2.isLt
        have hstep := hr.2 j d1 ⟨d2.val, hd2⟩ hv
        have hval := coprodElimDir_val_inr f g j d2 ⟨d2.val, hd2⟩ rfl
        have hrval : (h.onDir (finSumEncode (Sum.inr j)) d1).val =
            ((PolyHom.comp (FinPoly.inr p q) h).onDir j d1).val := rfl
        apply Fin.ext
        exact Eq.trans hrval (Eq.trans (congrArg Fin.val hstep) hval.symm)

/-- Finite categorical product `p × q` in `FinPoly` (positions `p*q`, directions `p.dir i + q.dir j`). -/
def prodDir (p q : FinPoly) (k : Fin (p.nPos * q.nPos)) : Nat :=
  let ij := finProdDecode p.nPos q.nPos k
  p.dir ij.1 + q.dir ij.2

theorem prodDir_encode (p q : FinPoly) (i : Fin p.nPos) (j : Fin q.nPos) :
    prodDir p q (finProdEncode i j) = p.dir i + q.dir j := by
  unfold prodDir
  rw [finProd_decode_encode]

def FinPoly.prod (p q : FinPoly) : FinPoly where
  nPos := p.nPos * q.nPos
  dir := prodDir p q

def FinPoly.fst (p q : FinPoly) : PolyHom (FinPoly.prod p q) p where
  onPos := fun k => (finProdDecode p.nPos q.nPos k).1
  onDir := fun _ d => finSumEncode (Sum.inl d)

def FinPoly.snd (p q : FinPoly) : PolyHom (FinPoly.prod p q) q where
  onPos := fun k => (finProdDecode p.nPos q.nPos k).2
  onDir := fun _ d => finSumEncode (Sum.inr d)

def FinPoly.prodPair {r p q : FinPoly} (f : PolyHom r p) (g : PolyHom r q) :
    PolyHom r (FinPoly.prod p q) where
  onPos := fun x => finProdEncode (f.onPos x) (g.onPos x)
  onDir := fun x d =>
    match finSumDecode (p.dir (f.onPos x)) (q.dir (g.onPos x))
      (finCast (prodDir_encode p q (f.onPos x) (g.onPos x)) d) with
    | Sum.inl d1 => f.onDir x d1
    | Sum.inr d2 => g.onDir x d2

theorem poly_prod_fst {r p q : FinPoly} (f : PolyHom r p) (g : PolyHom r q) :
    PolyHom.Equiv (PolyHom.comp (FinPoly.prodPair f g) (FinPoly.fst p q)) f := by
  refine ⟨?_, ?_⟩
  · intro x
    change (finProdDecode p.nPos q.nPos (finProdEncode (f.onPos x) (g.onPos x))).1 = f.onPos x
    rw [finProd_decode_encode]
  · intro x d1 d2 hv
    change (match finSumDecode (p.dir (f.onPos x)) (q.dir (g.onPos x))
      (finCast (prodDir_encode p q (f.onPos x) (g.onPos x)) (finSumEncode (Sum.inl d1))) with
      | Sum.inl a => f.onDir x a | Sum.inr b => g.onDir x b) = f.onDir x d2
    have hcast : finCast (prodDir_encode p q (f.onPos x) (g.onPos x)) (finSumEncode (Sum.inl d1)) =
        finSumEncode (Sum.inl d2) := Fin.ext hv
    rw [hcast, finSum_decode_encode_inl]

theorem poly_prod_snd {r p q : FinPoly} (f : PolyHom r p) (g : PolyHom r q) :
    PolyHom.Equiv (PolyHom.comp (FinPoly.prodPair f g) (FinPoly.snd p q)) g := by
  refine ⟨?_, ?_⟩
  · intro x
    change (finProdDecode p.nPos q.nPos (finProdEncode (f.onPos x) (g.onPos x))).2 = g.onPos x
    rw [finProd_decode_encode]
  · intro x d1 d2 hv
    change (match finSumDecode (p.dir (f.onPos x)) (q.dir (g.onPos x))
      (finCast (prodDir_encode p q (f.onPos x) (g.onPos x)) (finSumEncode (Sum.inr d1))) with
      | Sum.inl a => f.onDir x a | Sum.inr b => g.onDir x b) = g.onDir x d2
    have hcast : finCast (prodDir_encode p q (f.onPos x) (g.onPos x)) (finSumEncode (Sum.inr d1)) =
        finSumEncode (Sum.inr d2) := by
      apply Fin.ext
      change p.dir (finProdDecode p.nPos q.nPos (finProdEncode (f.onPos x) (g.onPos x))).1 + d1.val =
        p.dir (f.onPos x) + d2.val
      rw [finProd_decode_encode, hv]
    rw [hcast, finSum_decode_encode_inr]

theorem poly_prod_unique {r p q : FinPoly} (f : PolyHom r p) (g : PolyHom r q)
    (h : PolyHom r (FinPoly.prod p q))
    (h1 : PolyHom.Equiv (PolyHom.comp h (FinPoly.fst p q)) f)
    (h2 : PolyHom.Equiv (PolyHom.comp h (FinPoly.snd p q)) g) :
    PolyHom.Equiv h (FinPoly.prodPair f g) := by
  refine ⟨?_, ?_⟩
  · intro x
    have hed := finProd_encode_decode p.nPos q.nPos (h.onPos x)
    have hf : (finProdDecode p.nPos q.nPos (h.onPos x)).1 = f.onPos x := h1.1 x
    have hg : (finProdDecode p.nPos q.nPos (h.onPos x)).2 = g.onPos x := h2.1 x
    rw [hf, hg] at hed
    exact hed.symm
  · intro x d1 d2 hv
    let d2c := finCast (prodDir_encode p q (f.onPos x) (g.onPos x)) d2
    change h.onDir x d1 =
      match finSumDecode (p.dir (f.onPos x)) (q.dir (g.onPos x)) d2c with
      | Sum.inl a => f.onDir x a
      | Sum.inr b => g.onDir x b
    have hed := finSum_encode_decode (p.dir (f.onPos x)) (q.dir (g.onPos x)) d2c
    cases hdec : finSumDecode (p.dir (f.onPos x)) (q.dir (g.onPos x)) d2c with
    | inl a =>
        rw [hdec] at hed
        have ha : a.val = d2.val := congrArg Fin.val hed
        have hf : (finProdDecode p.nPos q.nPos (h.onPos x)).1 = f.onPos x := h1.1 x
        have hlt1 : a.val < p.dir ((finProdDecode p.nPos q.nPos (h.onPos x)).1) := by
          rw [hf]
          exact a.isLt
        have hstep := h1.2 x ⟨a.val, hlt1⟩ a rfl
        have hd1eq : d1 = finSumEncode (Sum.inl ⟨a.val, hlt1⟩) :=
          Fin.ext (Eq.trans hv ha.symm)
        rw [hd1eq]
        exact hstep
    | inr b =>
        rw [hdec] at hed
        have hb : p.dir (f.onPos x) + b.val = d2.val := congrArg Fin.val hed
        have hf : (finProdDecode p.nPos q.nPos (h.onPos x)).1 = f.onPos x := h1.1 x
        have hg : (finProdDecode p.nPos q.nPos (h.onPos x)).2 = g.onPos x := h2.1 x
        have hlt2 : b.val < q.dir ((finProdDecode p.nPos q.nPos (h.onPos x)).2) := by
          rw [hg]
          exact b.isLt
        have hstep := h2.2 x ⟨b.val, hlt2⟩ b rfl
        have hd1eq : d1 = finSumEncode (Sum.inr ⟨b.val, hlt2⟩) := by
          apply Fin.ext
          change d1.val = p.dir ((finProdDecode p.nPos q.nPos (h.onPos x)).1) + b.val
          rw [hf, hb, hv]
        rw [hd1eq]
        exact hstep

/-- Dirichlet tensor product `p ⊗ q` in `FinPoly` (`positions = p*q`, `directions = p.dir i * q.dir j`). -/
def tensorDir (p q : FinPoly) (k : Fin (p.nPos * q.nPos)) : Nat :=
  let ij := finProdDecode p.nPos q.nPos k
  p.dir ij.1 * q.dir ij.2

theorem tensorDir_encode (p q : FinPoly) (i : Fin p.nPos) (j : Fin q.nPos) :
    tensorDir p q (finProdEncode i j) = p.dir i * q.dir j := by
  unfold tensorDir
  rw [finProd_decode_encode]

def FinPoly.tensor (p q : FinPoly) : FinPoly where
  nPos := p.nPos * q.nPos
  dir := tensorDir p q

def FinPoly.tensorHom {p1 q1 p2 q2 : FinPoly}
    (f : PolyHom p1 q1) (g : PolyHom p2 q2) :
    PolyHom (FinPoly.tensor p1 p2) (FinPoly.tensor q1 q2) where
  onPos := fun k =>
    let ij := finProdDecode p1.nPos p2.nPos k
    finProdEncode (f.onPos ij.1) (g.onPos ij.2)
  onDir := fun k d =>
    let ij := finProdDecode p1.nPos p2.nPos k
    let ab := finProdDecode (q1.dir (f.onPos ij.1)) (q2.dir (g.onPos ij.2))
      (finCast (tensorDir_encode q1 q2 (f.onPos ij.1) (g.onPos ij.2)) d)
    finProdEncode (f.onDir ij.1 ab.1) (g.onDir ij.2 ab.2)

theorem poly_tensor_id (p q : FinPoly) :
    PolyHom.Equiv (FinPoly.tensorHom (PolyHom.id p) (PolyHom.id q))
      (PolyHom.id (FinPoly.tensor p q)) := by
  refine ⟨fun k => finProd_encode_decode p.nPos q.nPos k, ?_⟩
  intro k d1 d2 hv
  change finProdEncode
    (finProdDecode (p.dir (finProdDecode p.nPos q.nPos k).1) (q.dir (finProdDecode p.nPos q.nPos k).2)
      (finCast (tensorDir_encode p q (finProdDecode p.nPos q.nPos k).1 (finProdDecode p.nPos q.nPos k).2) d1)).1
    (finProdDecode (p.dir (finProdDecode p.nPos q.nPos k).1) (q.dir (finProdDecode p.nPos q.nPos k).2)
      (finCast (tensorDir_encode p q (finProdDecode p.nPos q.nPos k).1 (finProdDecode p.nPos q.nPos k).2) d1)).2 = d2
  rw [finProd_encode_decode]
  exact Fin.ext hv

theorem tensorHom_onDir_val_encode {p1 q1 p2 q2 : FinPoly}
    (g1 : PolyHom p1 q1) (g2 : PolyHom p2 q2)
    (a : Fin p1.nPos) (b : Fin p2.nPos)
    (d1 : Fin ((FinPoly.tensor q1 q2).dir ((FinPoly.tensorHom g1 g2).onPos (finProdEncode a b))))
    (d2 : Fin (q1.dir (g1.onPos a) * q2.dir (g2.onPos b))) (hv : d1.val = d2.val) :
    ((FinPoly.tensorHom g1 g2).onDir (finProdEncode a b) d1).val =
      (finProdEncode
        (g1.onDir a (finProdDecode (q1.dir (g1.onPos a)) (q2.dir (g2.onPos b)) d2).1)
        (g2.onDir b (finProdDecode (q1.dir (g1.onPos a)) (q2.dir (g2.onPos b)) d2).2)).val := by
  have hgen : ∀ (ij : Fin p1.nPos × Fin p2.nPos) (h : ij = (a, b))
      (x : Fin (q1.dir (g1.onPos ij.1) * q2.dir (g2.onPos ij.2))),
      x.val = d2.val →
      (finProdEncode
        (g1.onDir ij.1 (finProdDecode (q1.dir (g1.onPos ij.1)) (q2.dir (g2.onPos ij.2)) x).1)
        (g2.onDir ij.2 (finProdDecode (q1.dir (g1.onPos ij.1)) (q2.dir (g2.onPos ij.2)) x).2)).val =
      (finProdEncode
        (g1.onDir a (finProdDecode (q1.dir (g1.onPos a)) (q2.dir (g2.onPos b)) d2).1)
        (g2.onDir b (finProdDecode (q1.dir (g1.onPos a)) (q2.dir (g2.onPos b)) d2).2)).val := by
    intro ij h x hxv
    subst h
    have hx : x = d2 := Fin.ext hxv
    rw [hx]
  exact hgen (finProdDecode p1.nPos p2.nPos (finProdEncode a b)) (finProd_decode_encode a b)
    (finCast (tensorDir_encode q1 q2 _ _) d1) hv

theorem poly_tensor_comp {p1 q1 r1 p2 q2 r2 : FinPoly}
    (f1 : PolyHom p1 q1) (g1 : PolyHom q1 r1)
    (f2 : PolyHom p2 q2) (g2 : PolyHom q2 r2) :
    PolyHom.Equiv
      (PolyHom.comp (FinPoly.tensorHom f1 f2) (FinPoly.tensorHom g1 g2))
      (FinPoly.tensorHom (PolyHom.comp f1 g1) (PolyHom.comp f2 g2)) := by
  refine ⟨?_, ?_⟩
  · intro k
    change finProdEncode
      (g1.onPos (finProdDecode q1.nPos q2.nPos (finProdEncode (f1.onPos (finProdDecode p1.nPos p2.nPos k).1)
        (f2.onPos (finProdDecode p1.nPos p2.nPos k).2))).1)
      (g2.onPos (finProdDecode q1.nPos q2.nPos (finProdEncode (f1.onPos (finProdDecode p1.nPos p2.nPos k).1)
        (f2.onPos (finProdDecode p1.nPos p2.nPos k).2))).2) =
      finProdEncode (g1.onPos (f1.onPos (finProdDecode p1.nPos p2.nPos k).1))
        (g2.onPos (f2.onPos (finProdDecode p1.nPos p2.nPos k).2))
    rw [finProd_decode_encode]
  · intro k d1 d2 hv
    let i := (finProdDecode p1.nPos p2.nPos k).1
    let j := (finProdDecode p1.nPos p2.nPos k).2
    let d2c := finCast (tensorDir_encode r1 r2 (g1.onPos (f1.onPos i)) (g2.onPos (f2.onPos j))) d2
    let ab2 := finProdDecode (r1.dir (g1.onPos (f1.onPos i))) (r2.dir (g2.onPos (f2.onPos j))) d2c
    have hstep1 :
        finCast (tensorDir_encode q1 q2 (f1.onPos i) (f2.onPos j))
          ((FinPoly.tensorHom g1 g2).onDir (finProdEncode (f1.onPos i) (f2.onPos j)) d1) =
        finProdEncode (g1.onDir (f1.onPos i) ab2.1) (g2.onDir (f2.onPos j) ab2.2) :=
      Fin.ext (tensorHom_onDir_val_encode g1 g2 (f1.onPos i) (f2.onPos j) d1 d2c hv)
    change finProdEncode
      (f1.onDir i (finProdDecode (q1.dir (f1.onPos i)) (q2.dir (f2.onPos j))
        (finCast (tensorDir_encode q1 q2 (f1.onPos i) (f2.onPos j))
          ((FinPoly.tensorHom g1 g2).onDir (finProdEncode (f1.onPos i) (f2.onPos j)) d1))).1)
      (f2.onDir j (finProdDecode (q1.dir (f1.onPos i)) (q2.dir (f2.onPos j))
        (finCast (tensorDir_encode q1 q2 (f1.onPos i) (f2.onPos j))
          ((FinPoly.tensorHom g1 g2).onDir (finProdEncode (f1.onPos i) (f2.onPos j)) d1))).2) =
      finProdEncode (f1.onDir i (g1.onDir (f1.onPos i) ab2.1)) (f2.onDir j (g2.onDir (f2.onPos j) ab2.2))
    rw [hstep1, finProd_decode_encode]

/-! ## Section 3: Finite-Horizon Polynomial Trees `FinPolyTree k` & Inverse-Limit Tower -/

/-- Depth-`k` finite polynomial tree (truncation of the terminal `(u ◁ u)`-coalgebra),
defined recursively via `Sigma`/`Unit` so all elimination stays strictly axiom-free (`[]`). -/
def FinPolyTree : Nat → Type
  | 0 => Unit
  | k + 1 => (iface : FinPoly) × ((i : Fin iface.nPos) → Fin (iface.dir i) → FinPolyTree k)

/-- Morphism in the finite-horizon inverse-limit tower `PolyTr^(k)(p, q)`. -/
def FinPolyTrHom : (k : Nat) → FinPolyTree k → FinPolyTree k → Type
  | 0, _, _ => Unit
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      (root : PolyHom p q) ×
      ((i : Fin p.nPos) → (d : Fin (q.dir (root.onPos i))) →
        FinPolyTrHom k (nextP i (root.onDir i d)) (nextQ (root.onPos i) d))

def FinPolyTrHom.id : (k : Nat) → (p : FinPolyTree k) → FinPolyTrHom k p p
  | 0, _ => ()
  | k + 1, ⟨p, nextP⟩ => ⟨PolyHom.id p, fun i d => FinPolyTrHom.id k (nextP i d)⟩

def FinPolyTrHom.comp : (k : Nat) → {p q r : FinPolyTree k} →
    FinPolyTrHom k p q → FinPolyTrHom k q r → FinPolyTrHom k p r
  | 0, _, _, _, _, _ => ()
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, contF⟩, ⟨g, contG⟩ =>
      ⟨PolyHom.comp f g,
       fun i d => FinPolyTrHom.comp k (contF i (g.onDir (f.onPos i) d)) (contG (f.onPos i) d)⟩

/-- Pointwise equivalence on `FinPolyTrHom` (strictly `[]` axioms, zero `funext` / `propext`). -/
def FinPolyTrHom.Equiv : (k : Nat) → {p q : FinPolyTree k} →
    FinPolyTrHom k p q → FinPolyTrHom k p q → Prop
  | 0, _, _, _, _ => True
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩, ⟨f, cf⟩, ⟨g, cg⟩ =>
      ∃ h : f = g,
        Eq.rec
          (motive := fun g' _ =>
            ((i : Fin p.nPos) → (d : Fin (q.dir (g'.onPos i))) →
              FinPolyTrHom k (nextP i (g'.onDir i d)) (nextQ (g'.onPos i) d)) → Prop)
          (fun cg' => ∀ i d, FinPolyTrHom.Equiv k (cf i d) (cg' i d)) h cg

/-- Root-level equivalence of depth-`k+1` tree morphisms. -/
def FinPolyTrHom.RootEquiv {k : Nat} {p q : FinPolyTree (k + 1)}
    (α β : FinPolyTrHom (k + 1) p q) : Prop :=
  PolyHom.Equiv α.1 β.1

theorem finPolyTr_equiv_refl : (k : Nat) → {p q : FinPolyTree k} → (α : FinPolyTrHom k p q) →
    FinPolyTrHom.Equiv k α α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cf⟩ => ⟨rfl, fun i d => finPolyTr_equiv_refl k (cf i d)⟩

theorem finPolyTr_equiv_symm : (k : Nat) → {p q : FinPolyTree k} → {α β : FinPolyTrHom k p q} →
    FinPolyTrHom.Equiv k α β → FinPolyTrHom.Equiv k β α
  | 0, _, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩, h => by
      cases h with | intro heq hc =>
      subst heq
      exact ⟨rfl, fun i d => finPolyTr_equiv_symm k (hc i d)⟩

theorem finPolyTr_comp_id_left : (k : Nat) → {p q : FinPolyTree k} → (α : FinPolyTrHom k p q) →
    FinPolyTrHom.Equiv k (FinPolyTrHom.comp k (FinPolyTrHom.id k p) α) α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cf⟩ => ⟨rfl, fun i d => finPolyTr_comp_id_left k (cf i d)⟩

theorem finPolyTr_comp_id_right : (k : Nat) → {p q : FinPolyTree k} → (α : FinPolyTrHom k p q) →
    FinPolyTrHom.Equiv k (FinPolyTrHom.comp k α (FinPolyTrHom.id k q)) α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cf⟩ => ⟨rfl, fun i d => finPolyTr_comp_id_right k (cf i d)⟩

theorem finPolyTr_comp_assoc : (k : Nat) → {p q r s : FinPolyTree k} →
    (α : FinPolyTrHom k p q) → (β : FinPolyTrHom k q r) → (γ : FinPolyTrHom k r s) →
    FinPolyTrHom.Equiv k
      (FinPolyTrHom.comp k (FinPolyTrHom.comp k α β) γ)
      (FinPolyTrHom.comp k α (FinPolyTrHom.comp k β γ))
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩, ⟨h, ch⟩ =>
      ⟨rfl, fun i d =>
        finPolyTr_comp_assoc k
          (cf i (g.onDir (f.onPos i) (h.onDir (g.onPos (f.onPos i)) d)))
          (cg (f.onPos i) (h.onDir (g.onPos (f.onPos i)) d))
          (ch (g.onPos (f.onPos i)) d)⟩

/-- Depth-recursive truncation functor `PolyTr^(k+1) → PolyTr^(k)` forming the inverse-limit tower. -/
def truncTree : (k : Nat) → FinPolyTree (k + 1) → FinPolyTree k
  | 0, _ => ()
  | k + 1, ⟨p, nextP⟩ => ⟨p, fun i d => truncTree k (nextP i d)⟩

def truncHom : (k : Nat) → {p q : FinPolyTree (k + 1)} →
    FinPolyTrHom (k + 1) p q → FinPolyTrHom k (truncTree k p) (truncTree k q)
  | 0, ⟨_, _⟩, ⟨_, _⟩, _ => ()
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cont⟩ => ⟨f, fun i d => truncHom k (cont i d)⟩

theorem truncHom_id : (k : Nat) → (p : FinPolyTree (k + 1)) →
    FinPolyTrHom.Equiv k (truncHom k (FinPolyTrHom.id (k + 1) p)) (FinPolyTrHom.id k (truncTree k p))
  | 0, ⟨_, _⟩ => trivial
  | k + 1, ⟨_, nextP⟩ => ⟨rfl, fun i d => truncHom_id k (nextP i d)⟩

theorem truncHom_comp : (k : Nat) → {p q r : FinPolyTree (k + 1)} →
    (α : FinPolyTrHom (k + 1) p q) → (β : FinPolyTrHom (k + 1) q r) →
    FinPolyTrHom.Equiv k (truncHom k (FinPolyTrHom.comp (k + 1) α β))
      (FinPolyTrHom.comp k (truncHom k α) (truncHom k β))
  | 0, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩ =>
      ⟨rfl, fun i d => truncHom_comp k (cf i (g.onDir (f.onPos i) d)) (cg (f.onPos i) d)⟩

/-- Helper for dependent child-tree equality from equal positions and equal direction indices. -/
theorem nextTree_eq_of_pos_dir {k : Nat} {q : FinPoly}
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    {j1 j2 : Fin q.nPos} (hj : j1 = j2)
    (d1 : Fin (q.dir j1)) (d2 : Fin (q.dir j2)) (hv : d1.val = d2.val) :
    nextQ j1 d1 = nextQ j2 d2 := by
  subst hj
  exact congrArg (nextQ j1) (Fin.ext hv)

/-- Transport a depth-`k` tree morphism along equalities of domain and codomain trees. -/
def FinPolyTrHom.cast {k : Nat} {p1 p2 q1 q2 : FinPolyTree k}
    (hp : p1 = p2) (hq : q1 = q2) (α : FinPolyTrHom k p1 q1) : FinPolyTrHom k p2 q2 :=
  Eq.rec (motive := fun q' _ => FinPolyTrHom k p2 q')
    (Eq.rec (motive := fun p' _ => FinPolyTrHom k p' q1) α hp)
    hq

theorem finPolyTr_cast_cast {k : Nat} {p1 p2 p3 q1 q2 q3 : FinPolyTree k}
    (hp1 : p1 = p2) (hp2 : p2 = p3) (hq1 : q1 = q2) (hq2 : q2 = q3)
    (α : FinPolyTrHom k p1 q1) :
    FinPolyTrHom.cast hp2 hq2 (FinPolyTrHom.cast hp1 hq1 α) =
      FinPolyTrHom.cast (Eq.trans hp1 hp2) (Eq.trans hq1 hq2) α := by
  subst hp1
  subst hp2
  subst hq1
  subst hq2
  rfl

/-- Pointwise extensional equivalence on `FinPolyTrHom` (strictly `[]` axioms, zero `funext` / `propext`):
root `PolyHom`s agree via `PolyHom.Equiv` and continuations agree recursively under `FinPolyTrHom.cast`. -/
def FinPolyTrHom.ExtEquiv : (k : Nat) → {p q : FinPolyTree k} →
    FinPolyTrHom k p q → FinPolyTrHom k p q → Prop
  | 0, _, _, _, _ => True
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩, ⟨f, cf⟩, ⟨g, cg⟩ =>
      ∃ hroot : PolyHom.Equiv f g,
        ∀ (i : Fin p.nPos) (d1 : Fin (q.dir (f.onPos i))) (d2 : Fin (q.dir (g.onPos i)))
          (hv : d1.val = d2.val),
          FinPolyTrHom.ExtEquiv k
            (FinPolyTrHom.cast
              (congrArg (nextP i) (hroot.2 i d1 d2 hv))
              (nextTree_eq_of_pos_dir nextQ (hroot.1 i) d1 d2 hv)
              (cf i d1))
            (cg i d2)

theorem finPolyTr_extEquiv_refl : (k : Nat) → {p q : FinPolyTree k} → (α : FinPolyTrHom k p q) →
    FinPolyTrHom.ExtEquiv k α α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩ =>
      ⟨polyHom_equiv_refl f, fun i d1 d2 hv => by
        have hd : d1 = d2 := Fin.ext hv
        subst hd
        exact finPolyTr_extEquiv_refl k (cf i d1)⟩

theorem finPolyTr_extEquiv_of_equiv : (k : Nat) → {p q : FinPolyTree k} → {α β : FinPolyTrHom k p q} →
    FinPolyTrHom.Equiv k α β → FinPolyTrHom.ExtEquiv k α β
  | 0, _, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩, h => by
      cases h with | intro heq hc =>
      subst heq
      refine ⟨polyHom_equiv_refl f, fun i d1 d2 hv => ?_⟩
      have hd : d1 = d2 := Fin.ext hv
      subst hd
      exact finPolyTr_extEquiv_of_equiv k (hc i d1)

theorem finPolyTr_extEquiv_cast_both {k : Nat} {p1 p2 q1 q2 : FinPolyTree k}
    (hp : p1 = p2) (hq : q1 = q2) {α β : FinPolyTrHom k p1 q1}
    (h : FinPolyTrHom.ExtEquiv k α β) :
    FinPolyTrHom.ExtEquiv k (FinPolyTrHom.cast hp hq α) (FinPolyTrHom.cast hp hq β) := by
  subst hp
  subst hq
  exact h

theorem finPolyTr_extEquiv_symm : (k : Nat) → {p q : FinPolyTree k} → {α β : FinPolyTrHom k p q} →
    FinPolyTrHom.ExtEquiv k α β → FinPolyTrHom.ExtEquiv k β α
  | 0, _, _, _, _, _ => trivial
  | k + 1, ⟨_, nextP⟩, ⟨_, nextQ⟩, ⟨f, cf⟩, ⟨g, cg⟩, h => by
      cases h with | intro hroot hc =>
      refine ⟨polyHom_equiv_symm hroot, fun i d1 d2 hv => ?_⟩
      have hstep := finPolyTr_extEquiv_symm k (hc i d2 d1 hv.symm)
      have htr := finPolyTr_extEquiv_cast_both
        (congrArg (nextP i) ((polyHom_equiv_symm hroot).2 i d1 d2 hv))
        (nextTree_eq_of_pos_dir nextQ ((polyHom_equiv_symm hroot).1 i) d1 d2 hv)
        hstep
      rw [finPolyTr_cast_cast] at htr
      exact htr

theorem finPolyTr_extEquiv_trans : (k : Nat) → {p q : FinPolyTree k} → {α β γ : FinPolyTrHom k p q} →
    FinPolyTrHom.ExtEquiv k α β → FinPolyTrHom.ExtEquiv k β γ → FinPolyTrHom.ExtEquiv k α γ
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, ⟨_, nextP⟩, ⟨q, nextQ⟩, ⟨f, cf⟩, ⟨g, cg⟩, ⟨h, ch⟩, h1, h2 => by
      cases h1 with | intro hr1 hc1 =>
      cases h2 with | intro hr2 hc2 =>
      refine ⟨polyHom_equiv_trans hr1 hr2, fun i d1 d3 hv => ?_⟩
      have hlt : d1.val < q.dir (g.onPos i) := by
        rw [← hr1.1 i]
        exact d1.isLt
      let d2 : Fin (q.dir (g.onPos i)) := ⟨d1.val, hlt⟩
      have hs1 := hc1 i d1 d2 rfl
      have hs2 := hc2 i d2 d3 hv
      have hs1' := finPolyTr_extEquiv_cast_both
        (congrArg (nextP i) (hr2.2 i d2 d3 hv))
        (nextTree_eq_of_pos_dir nextQ (hr2.1 i) d2 d3 hv)
        hs1
      rw [finPolyTr_cast_cast] at hs1'
      exact finPolyTr_extEquiv_trans k hs1' hs2

theorem finPolyTr_cast_comp_id_left {k : Nat}
    {p1 p2 p3 q1 q2 : FinPolyTree k}
    (hp13 : p1 = p3) (hp23 : p2 = p3) (hp12 : p1 = p2)
    (hq12 : q1 = q2) (hq21 : q2 = q1)
    (γ : FinPolyTrHom k p2 q1) :
    FinPolyTrHom.ExtEquiv k
      (FinPolyTrHom.cast hp12 hq21
        (FinPolyTrHom.comp k
          (FinPolyTrHom.cast rfl hp13 (FinPolyTrHom.id k p1))
          (FinPolyTrHom.cast hp23 hq12 γ)))
      γ := by
  subst hp12
  subst hp13
  subst hq12
  exact finPolyTr_extEquiv_of_equiv k (finPolyTr_comp_id_left k γ)

theorem finPolyTr_extEquiv_of_cast_comp_id_left {k : Nat}
    {p1 p2 p3 p4 q1 q2 q3 : FinPolyTree k}
    (hp12 : p1 = p2) (hp13 : p1 = p3) (hp24 : p2 = p4) (hp34 : p3 = p4)
    (hq12 : q1 = q2) (hq13 : q1 = q3) (hq23 : q2 = q3)
    (γ : FinPolyTrHom k p2 q1) (δ : FinPolyTrHom k p3 q2)
    (h : FinPolyTrHom.ExtEquiv k
      (FinPolyTrHom.cast hp13 hq12
        (FinPolyTrHom.comp k (FinPolyTrHom.cast rfl hp12 (FinPolyTrHom.id k p1)) γ))
      δ) :
    FinPolyTrHom.ExtEquiv k
      (FinPolyTrHom.cast hp24 hq13 γ)
      (FinPolyTrHom.cast hp34 hq23 δ) := by
  subst hp12
  subst hp13
  subst hp24
  subst hq12
  subst hq13
  exact finPolyTr_extEquiv_trans k
    (finPolyTr_extEquiv_symm k (finPolyTr_extEquiv_of_equiv k (finPolyTr_comp_id_left k γ)))
    h

/-- Finite coproduct of depth-`k+1` polynomial trees with full universal property
(`FinPolyTree.coprodElim`, beta-laws `coprodElim_inl`/`coprodElim_inr`, and extensional uniqueness
`coprodElim_uniq` up to `FinPolyTrHom.ExtEquiv`, Spivak `arXiv:2602.17917v1` Proposition 6.12). -/
def treeCoprodNextAux {k : Nat} {p q : FinPoly}
    (nextP : (i : Fin p.nPos) → Fin (p.dir i) → FinPolyTree k)
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    (idx : Fin (p.nPos + q.nPos)) (s : Sum (Fin p.nPos) (Fin q.nPos))
    (hs : finSumDecode p.nPos q.nPos idx = s) (d : Fin (coprodDir p q idx)) : FinPolyTree k :=
  match s, hs with
  | Sum.inl i, hs =>
      have hdir : coprodDir p q idx = p.dir i := by unfold coprodDir; rw [hs]
      nextP i (finCast hdir d)
  | Sum.inr j, hs =>
      have hdir : coprodDir p q idx = q.dir j := by unfold coprodDir; rw [hs]
      nextQ j (finCast hdir d)

def treeCoprodNext {k : Nat} {p q : FinPoly}
    (nextP : (i : Fin p.nPos) → Fin (p.dir i) → FinPolyTree k)
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    (idx : Fin (p.nPos + q.nPos)) (d : Fin (coprodDir p q idx)) : FinPolyTree k :=
  treeCoprodNextAux nextP nextQ idx (finSumDecode p.nPos q.nPos idx) rfl d

def FinPolyTree.coprod {k : Nat} (p q : FinPolyTree (k + 1)) : FinPolyTree (k + 1) :=
  ⟨FinPoly.coprod p.1 q.1, treeCoprodNext p.2 q.2⟩

theorem treeCoprodNext_inl {k : Nat} {p q : FinPoly}
    (nextP : (i : Fin p.nPos) → Fin (p.dir i) → FinPolyTree k)
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    (i : Fin p.nPos) (d : Fin (coprodDir p q (finSumEncode (Sum.inl i)))) :
    treeCoprodNext nextP nextQ (finSumEncode (Sum.inl i)) d =
      nextP i (finCast (coprodDir_inl p q i) d) := by
  have haux : ∀ (s : Sum (Fin p.nPos) (Fin q.nPos))
      (he : finSumDecode p.nPos q.nPos (finSumEncode (Sum.inl i)) = s),
      s = Sum.inl i →
      treeCoprodNextAux nextP nextQ (finSumEncode (Sum.inl i)) s he d =
        nextP i (finCast (coprodDir_inl p q i) d) := by
    intro s he hsi
    subst hsi
    rfl
  exact haux (finSumDecode p.nPos q.nPos (finSumEncode (Sum.inl i))) rfl (finSum_decode_encode_inl i)

theorem treeCoprodNext_inr {k : Nat} {p q : FinPoly}
    (nextP : (i : Fin p.nPos) → Fin (p.dir i) → FinPolyTree k)
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    (j : Fin q.nPos) (d : Fin (coprodDir p q (finSumEncode (Sum.inr j)))) :
    treeCoprodNext nextP nextQ (finSumEncode (Sum.inr j)) d =
      nextQ j (finCast (coprodDir_inr p q j) d) := by
  have haux : ∀ (s : Sum (Fin p.nPos) (Fin q.nPos))
      (he : finSumDecode p.nPos q.nPos (finSumEncode (Sum.inr j)) = s),
      s = Sum.inr j →
      treeCoprodNextAux nextP nextQ (finSumEncode (Sum.inr j)) s he d =
        nextQ j (finCast (coprodDir_inr p q j) d) := by
    intro s he hsj
    subst hsj
    rfl
  exact haux (finSumDecode p.nPos q.nPos (finSumEncode (Sum.inr j))) rfl (finSum_decode_encode_inr j)

def FinPolyTree.inl {k : Nat} (p q : FinPolyTree (k + 1)) :
    FinPolyTrHom (k + 1) p (FinPolyTree.coprod p q) :=
  ⟨FinPoly.inl p.1 q.1, fun i d =>
    Eq.rec (motive := fun t _ => FinPolyTrHom k (p.2 i (finCast (coprodDir_inl p.1 q.1 i) d)) t)
      (FinPolyTrHom.id k (p.2 i (finCast (coprodDir_inl p.1 q.1 i) d)))
      (treeCoprodNext_inl p.2 q.2 i d).symm⟩

def FinPolyTree.inr {k : Nat} (p q : FinPolyTree (k + 1)) :
    FinPolyTrHom (k + 1) q (FinPolyTree.coprod p q) :=
  ⟨FinPoly.inr p.1 q.1, fun j d =>
    Eq.rec (motive := fun t _ => FinPolyTrHom k (q.2 j (finCast (coprodDir_inr p.1 q.1 j) d)) t)
      (FinPolyTrHom.id k (q.2 j (finCast (coprodDir_inr p.1 q.1 j) d)))
      (treeCoprodNext_inr p.2 q.2 j d).symm⟩

theorem treeCoprodNext_eq_inl {k : Nat} {p q : FinPoly}
    (nextP : (i : Fin p.nPos) → Fin (p.dir i) → FinPolyTree k)
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    (idx : Fin (p.nPos + q.nPos)) (i : Fin p.nPos)
    (hs : finSumDecode p.nPos q.nPos idx = Sum.inl i)
    (d : Fin (coprodDir p q idx)) (e : Fin (p.dir i)) (hv : d.val = e.val) :
    treeCoprodNext nextP nextQ idx d = nextP i e := by
  have haux : ∀ (s : Sum (Fin p.nPos) (Fin q.nPos))
      (he : finSumDecode p.nPos q.nPos idx = s),
      s = Sum.inl i → treeCoprodNextAux nextP nextQ idx s he d = nextP i e := by
    intro s he hsi
    subst hsi
    change nextP i (finCast _ d) = nextP i e
    exact congrArg (nextP i) (Fin.ext hv)
  exact haux (finSumDecode p.nPos q.nPos idx) rfl hs

theorem treeCoprodNext_eq_inr {k : Nat} {p q : FinPoly}
    (nextP : (i : Fin p.nPos) → Fin (p.dir i) → FinPolyTree k)
    (nextQ : (j : Fin q.nPos) → Fin (q.dir j) → FinPolyTree k)
    (idx : Fin (p.nPos + q.nPos)) (j : Fin q.nPos)
    (hs : finSumDecode p.nPos q.nPos idx = Sum.inr j)
    (d : Fin (coprodDir p q idx)) (e : Fin (q.dir j)) (hv : d.val = e.val) :
    treeCoprodNext nextP nextQ idx d = nextQ j e := by
  have haux : ∀ (s : Sum (Fin p.nPos) (Fin q.nPos))
      (he : finSumDecode p.nPos q.nPos idx = s),
      s = Sum.inr j → treeCoprodNextAux nextP nextQ idx s he d = nextQ j e := by
    intro s he hsj
    subst hsj
    change nextQ j (finCast _ d) = nextQ j e
    exact congrArg (nextQ j) (Fin.ext hv)
  exact haux (finSumDecode p.nPos q.nPos idx) rfl hs

def treeCoprodElimContAux {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r)
    (idx : Fin (p.1.nPos + q.1.nPos)) (s : Sum (Fin p.1.nPos) (Fin q.1.nPos))
    (hs : finSumDecode p.1.nPos q.1.nPos idx = s)
    (d : Fin (r.1.dir (coprodElimPos α.1 β.1 idx))) :
    FinPolyTrHom k
      (treeCoprodNext p.2 q.2 idx (coprodElimDir α.1 β.1 idx d))
      (r.2 (coprodElimPos α.1 β.1 idx) d) :=
  match s, hs with
  | Sum.inl i, hs =>
      have hpos : coprodElimPos α.1 β.1 idx = α.1.onPos i := by unfold coprodElimPos; rw [hs]
      let d' : Fin (r.1.dir (α.1.onPos i)) := finCast (congrArg r.1.dir hpos) d
      have hdirVal : (coprodElimDir α.1 β.1 idx d).val = (α.1.onDir i d').val :=
        coprodElimDirAux_val_inl α.1 β.1 idx i hs d d' rfl
      have hdom : p.2 i (α.1.onDir i d') =
          treeCoprodNext p.2 q.2 idx (coprodElimDir α.1 β.1 idx d) :=
        (treeCoprodNext_eq_inl p.2 q.2 idx i hs (coprodElimDir α.1 β.1 idx d) (α.1.onDir i d') hdirVal).symm
      have hcod : r.2 (α.1.onPos i) d' = r.2 (coprodElimPos α.1 β.1 idx) d :=
        nextTree_eq_of_pos_dir r.2 hpos.symm d' d rfl
      FinPolyTrHom.cast hdom hcod (α.2 i d')
  | Sum.inr j, hs =>
      have hpos : coprodElimPos α.1 β.1 idx = β.1.onPos j := by unfold coprodElimPos; rw [hs]
      let d' : Fin (r.1.dir (β.1.onPos j)) := finCast (congrArg r.1.dir hpos) d
      have hdirVal : (coprodElimDir α.1 β.1 idx d).val = (β.1.onDir j d').val :=
        coprodElimDirAux_val_inr α.1 β.1 idx j hs d d' rfl
      have hdom : q.2 j (β.1.onDir j d') =
          treeCoprodNext p.2 q.2 idx (coprodElimDir α.1 β.1 idx d) :=
        (treeCoprodNext_eq_inr p.2 q.2 idx j hs (coprodElimDir α.1 β.1 idx d) (β.1.onDir j d') hdirVal).symm
      have hcod : r.2 (β.1.onPos j) d' = r.2 (coprodElimPos α.1 β.1 idx) d :=
        nextTree_eq_of_pos_dir r.2 hpos.symm d' d rfl
      FinPolyTrHom.cast hdom hcod (β.2 j d')

def treeCoprodElimCont {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r)
    (idx : Fin (p.1.nPos + q.1.nPos))
    (d : Fin (r.1.dir (coprodElimPos α.1 β.1 idx))) :
    FinPolyTrHom k
      (treeCoprodNext p.2 q.2 idx (coprodElimDir α.1 β.1 idx d))
      (r.2 (coprodElimPos α.1 β.1 idx) d) :=
  treeCoprodElimContAux α β idx (finSumDecode p.1.nPos q.1.nPos idx) rfl d

/-- Universal copairing (mediating morphism) `[α, β] : p + q → r` in `PolyTr^(k+1)` (Spivak Prop 6.12). -/
def FinPolyTree.coprodElim {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r) :
    FinPolyTrHom (k + 1) (FinPolyTree.coprod p q) r :=
  ⟨FinPoly.coprodElim α.1 β.1, treeCoprodElimCont α β⟩

theorem treeCoprodElimCont_inl {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r)
    (i : Fin p.1.nPos)
    (d1 : Fin (r.1.dir (coprodElimPos α.1 β.1 (finSumEncode (Sum.inl i)))))
    (d2 : Fin (r.1.dir (α.1.onPos i))) (hv : d1.val = d2.val) :
    treeCoprodElimCont α β (finSumEncode (Sum.inl i)) d1 =
      FinPolyTrHom.cast
        (treeCoprodNext_eq_inl p.2 q.2 (finSumEncode (Sum.inl i)) i
          (finSum_decode_encode_inl i)
          (coprodElimDir α.1 β.1 (finSumEncode (Sum.inl i)) d1)
          (α.1.onDir i d2)
          (coprodElimDir_val_inl α.1 β.1 i d1 d2 hv)).symm
        (nextTree_eq_of_pos_dir r.2 (coprodElimPos_inl α.1 β.1 i).symm d2 d1 hv.symm)
        (α.2 i d2) := by
  have haux : ∀ (s : Sum (Fin p.1.nPos) (Fin q.1.nPos))
      (he : finSumDecode p.1.nPos q.1.nPos (finSumEncode (Sum.inl i)) = s),
      s = Sum.inl i →
      treeCoprodElimContAux α β (finSumEncode (Sum.inl i)) s he d1 =
        FinPolyTrHom.cast
          (treeCoprodNext_eq_inl p.2 q.2 (finSumEncode (Sum.inl i)) i
            (finSum_decode_encode_inl i)
            (coprodElimDir α.1 β.1 (finSumEncode (Sum.inl i)) d1)
            (α.1.onDir i d2)
            (coprodElimDir_val_inl α.1 β.1 i d1 d2 hv)).symm
          (nextTree_eq_of_pos_dir r.2 (coprodElimPos_inl α.1 β.1 i).symm d2 d1 hv.symm)
          (α.2 i d2) := by
    intro s he hsi
    subst hsi
    have hpos : coprodElimPos α.1 β.1 (finSumEncode (Sum.inl i)) = α.1.onPos i :=
      coprodElimPos_inl α.1 β.1 i
    have hd : d2 = finCast (congrArg r.1.dir hpos) d1 := (Fin.ext hv).symm
    subst hd
    rfl
  exact haux (finSumDecode p.1.nPos q.1.nPos (finSumEncode (Sum.inl i))) rfl (finSum_decode_encode_inl i)

theorem treeCoprodElimCont_inr {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r)
    (j : Fin q.1.nPos)
    (d1 : Fin (r.1.dir (coprodElimPos α.1 β.1 (finSumEncode (Sum.inr j)))))
    (d2 : Fin (r.1.dir (β.1.onPos j))) (hv : d1.val = d2.val) :
    treeCoprodElimCont α β (finSumEncode (Sum.inr j)) d1 =
      FinPolyTrHom.cast
        (treeCoprodNext_eq_inr p.2 q.2 (finSumEncode (Sum.inr j)) j
          (finSum_decode_encode_inr j)
          (coprodElimDir α.1 β.1 (finSumEncode (Sum.inr j)) d1)
          (β.1.onDir j d2)
          (coprodElimDir_val_inr α.1 β.1 j d1 d2 hv)).symm
        (nextTree_eq_of_pos_dir r.2 (coprodElimPos_inr α.1 β.1 j).symm d2 d1 hv.symm)
        (β.2 j d2) := by
  have haux : ∀ (s : Sum (Fin p.1.nPos) (Fin q.1.nPos))
      (he : finSumDecode p.1.nPos q.1.nPos (finSumEncode (Sum.inr j)) = s),
      s = Sum.inr j →
      treeCoprodElimContAux α β (finSumEncode (Sum.inr j)) s he d1 =
        FinPolyTrHom.cast
          (treeCoprodNext_eq_inr p.2 q.2 (finSumEncode (Sum.inr j)) j
            (finSum_decode_encode_inr j)
            (coprodElimDir α.1 β.1 (finSumEncode (Sum.inr j)) d1)
            (β.1.onDir j d2)
            (coprodElimDir_val_inr α.1 β.1 j d1 d2 hv)).symm
          (nextTree_eq_of_pos_dir r.2 (coprodElimPos_inr α.1 β.1 j).symm d2 d1 hv.symm)
          (β.2 j d2) := by
    intro s he hsj
    subst hsj
    have hpos : coprodElimPos α.1 β.1 (finSumEncode (Sum.inr j)) = β.1.onPos j :=
      coprodElimPos_inr α.1 β.1 j
    have hd : d2 = finCast (congrArg r.1.dir hpos) d1 := (Fin.ext hv).symm
    subst hd
    rfl
  exact haux (finSumDecode p.1.nPos q.1.nPos (finSumEncode (Sum.inr j))) rfl (finSum_decode_encode_inr j)

/-- Left beta-law for depth-`k+1` polynomial-tree coproducts: `inl ≻ [α, β] ≈ α` (Spivak Prop 6.12). -/
theorem coprodElim_inl {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r) :
    FinPolyTrHom.ExtEquiv (k + 1)
      (FinPolyTrHom.comp (k + 1) (FinPolyTree.inl p q) (FinPolyTree.coprodElim α β))
      α := by
  refine ⟨poly_coprod_inl α.1 β.1, fun i d1 d2 hv => ?_⟩
  change FinPolyTrHom.ExtEquiv k
    (FinPolyTrHom.cast _ _
      (FinPolyTrHom.comp k
        (FinPolyTrHom.cast rfl (treeCoprodNext_inl p.2 q.2 i _).symm (FinPolyTrHom.id k _))
        (treeCoprodElimCont α β (finSumEncode (Sum.inl i)) d1)))
    (α.2 i d2)
  rw [treeCoprodElimCont_inl α β i d1 d2 hv]
  exact finPolyTr_cast_comp_id_left _ _ _ _ _ (α.2 i d2)

/-- Right beta-law for depth-`k+1` polynomial-tree coproducts: `inr ≻ [α, β] ≈ β` (Spivak Prop 6.12). -/
theorem coprodElim_inr {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r) :
    FinPolyTrHom.ExtEquiv (k + 1)
      (FinPolyTrHom.comp (k + 1) (FinPolyTree.inr p q) (FinPolyTree.coprodElim α β))
      β := by
  refine ⟨poly_coprod_inr α.1 β.1, fun j d1 d2 hv => ?_⟩
  change FinPolyTrHom.ExtEquiv k
    (FinPolyTrHom.cast _ _
      (FinPolyTrHom.comp k
        (FinPolyTrHom.cast rfl (treeCoprodNext_inr p.2 q.2 j _).symm (FinPolyTrHom.id k _))
        (treeCoprodElimCont α β (finSumEncode (Sum.inr j)) d1)))
    (β.2 j d2)
  rw [treeCoprodElimCont_inr α β j d1 d2 hv]
  exact finPolyTr_cast_comp_id_left _ _ _ _ _ (β.2 j d2)

/-- Uniqueness of the depth-`k+1` polynomial-tree coproduct mediator (Spivak Prop 6.12):
any `γ : p + q → r` satisfying `inl ≻ γ ≈ α` and `inr ≻ γ ≈ β` is extensionally equivalent
to `FinPolyTree.coprodElim α β` (strictly `[]` axioms, zero `funext`/`propext`). -/
theorem coprodElim_uniq {k : Nat} {p q r : FinPolyTree (k + 1)}
    (α : FinPolyTrHom (k + 1) p r) (β : FinPolyTrHom (k + 1) q r)
    (γ : FinPolyTrHom (k + 1) (FinPolyTree.coprod p q) r)
    (hl : FinPolyTrHom.ExtEquiv (k + 1) (FinPolyTrHom.comp (k + 1) (FinPolyTree.inl p q) γ) α)
    (hr : FinPolyTrHom.ExtEquiv (k + 1) (FinPolyTrHom.comp (k + 1) (FinPolyTree.inr p q) γ) β) :
    FinPolyTrHom.ExtEquiv (k + 1) γ (FinPolyTree.coprodElim α β) := by
  refine ⟨poly_coprod_unique α.1 β.1 γ.1 hl.1 hr.1, fun idx d1 d2 hv => ?_⟩
  have hed := finSum_encode_decode p.1.nPos q.1.nPos idx
  cases hdec : finSumDecode p.1.nPos q.1.nPos idx with
  | inl i =>
      rw [hdec] at hed
      subst hed
      have hdα : d2.val < r.1.dir (α.1.onPos i) := by
        rw [← coprodElimPos_inl α.1 β.1 i]
        exact d2.isLt
      let dα : Fin (r.1.dir (α.1.onPos i)) := ⟨d2.val, hdα⟩
      have hstep := hl.2 i d1 dα hv
      change FinPolyTrHom.ExtEquiv k
        (FinPolyTrHom.cast _ _ (γ.2 (finSumEncode (Sum.inl i)) d1))
        (treeCoprodElimCont α β (finSumEncode (Sum.inl i)) d2)
      rw [treeCoprodElimCont_inl α β i d2 dα rfl]
      exact finPolyTr_extEquiv_of_cast_comp_id_left _ _ _ _ _ _ _
        (γ.2 (finSumEncode (Sum.inl i)) d1) (α.2 i dα) hstep
  | inr j =>
      rw [hdec] at hed
      subst hed
      have hdβ : d2.val < r.1.dir (β.1.onPos j) := by
        rw [← coprodElimPos_inr α.1 β.1 j]
        exact d2.isLt
      let dβ : Fin (r.1.dir (β.1.onPos j)) := ⟨d2.val, hdβ⟩
      have hstep := hr.2 j d1 dβ hv
      change FinPolyTrHom.ExtEquiv k
        (FinPolyTrHom.cast _ _ (γ.2 (finSumEncode (Sum.inr j)) d1))
        (treeCoprodElimCont α β (finSumEncode (Sum.inr j)) d2)
      rw [treeCoprodElimCont_inr α β j d2 dβ rfl]
      exact finPolyTr_extEquiv_of_cast_comp_id_left _ _ _ _ _ _ _
        (γ.2 (finSumEncode (Sum.inr j)) d1) (β.2 j dβ) hstep

/-! ## Section 4: Exact Obstruction Theorem (Spivak Remark 7.20 — Non-Existence of Finite Products) -/

/-- Minimal depth-1 trees `0`, `1`, and `y`. -/
def zeroTree1 : FinPolyTree 1 := ⟨zeroPoly, fun i => Fin.elim0 i⟩
def oneTree1 : FinPolyTree 1 := ⟨onePoly, fun _ d => Fin.elim0 d⟩
def yTree1 : FinPolyTree 1 := ⟨yPoly, fun _ _ => ()⟩

/-- Minimal depth-2 trees `y ◁ 1`, `y ◁ 0`, and `y² ◁ (1, 0)`. -/
def yThenOne : FinPolyTree 2 := ⟨yPoly, fun _ _ => oneTree1⟩
def yThenZero : FinPolyTree 2 := ⟨yPoly, fun _ _ => zeroTree1⟩
def y2Branch : FinPolyTree 2 :=
  ⟨corollaPoly 2, fun _ d => if d.val == 0 then oneTree1 else zeroTree1⟩

/-- Fundamental direction obstruction: NO `PolyHom onePoly yPoly` exists
(`yPoly` demands `1` direction while `onePoly` offers `0`). -/
theorem onePoly_to_yPoly_empty (f : PolyHom onePoly yPoly) : False :=
  Fin.elim0 (f.onDir ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)

theorem oneTree1_to_yTree1_empty (α : FinPolyTrHom 1 oneTree1 yTree1) : False :=
  onePoly_to_yPoly_empty α.1

/-- Natural trace-preserving product `p ×_tr q` on finite polynomial trees:
a direction from `p` transitions `p` while keeping `q` active (`nextP ×_tr trunc q`),
and a direction from `q` transitions `q` while keeping `p` active (`trunc p ×_tr nextQ`). -/
def traceProd : (k : Nat) → FinPolyTree k → FinPolyTree k → FinPolyTree k
  | 0, _, _ => ()
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ⟨FinPoly.prod p q, fun idx d =>
        let ij := finProdDecode p.nPos q.nPos idx
        Sum.elim
          (fun d1 => traceProd k (nextP ij.1 d1) (truncTree k ⟨q, nextQ⟩))
          (fun d2 => traceProd k (truncTree k ⟨p, nextP⟩) (nextQ ij.2 d2))
          (finSumDecode (p.dir ij.1) (q.dir ij.2) d)⟩

/-- First projection `π₁ : traceProd p q → p` exists at every depth `k`. -/
def traceProdFst : (k : Nat) → (p q : FinPolyTree k) → FinPolyTrHom k (traceProd k p q) p
  | 0, _, _ => ()
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ⟨FinPoly.fst p q, fun idx d =>
        have hdec :
            Sum.elim
              (fun d1 => traceProd k (nextP (finProdDecode p.nPos q.nPos idx).1 d1) (truncTree k ⟨q, nextQ⟩))
              (fun d2 => traceProd k (truncTree k ⟨p, nextP⟩) (nextQ (finProdDecode p.nPos q.nPos idx).2 d2))
              (finSumDecode (p.dir (finProdDecode p.nPos q.nPos idx).1)
                (q.dir (finProdDecode p.nPos q.nPos idx).2) (finSumEncode (Sum.inl d))) =
            traceProd k (nextP (finProdDecode p.nPos q.nPos idx).1 d) (truncTree k ⟨q, nextQ⟩) :=
          congrArg
            (Sum.elim
              (fun d1 => traceProd k (nextP (finProdDecode p.nPos q.nPos idx).1 d1) (truncTree k ⟨q, nextQ⟩))
              (fun d2 => traceProd k (truncTree k ⟨p, nextP⟩) (nextQ (finProdDecode p.nPos q.nPos idx).2 d2)))
            (finSum_decode_encode_inl (n := q.dir (finProdDecode p.nPos q.nPos idx).2) d)
        Eq.rec (motive := fun t _ => FinPolyTrHom k t (nextP (finProdDecode p.nPos q.nPos idx).1 d))
          (traceProdFst k (nextP (finProdDecode p.nPos q.nPos idx).1 d) (truncTree k ⟨q, nextQ⟩))
          hdec.symm⟩

/-- Second projection `π₂ : traceProd p q → q` exists at every depth `k`. -/
def traceProdSnd : (k : Nat) → (p q : FinPolyTree k) → FinPolyTrHom k (traceProd k p q) q
  | 0, _, _ => ()
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ⟨FinPoly.snd p q, fun idx d =>
        have hdec :
            Sum.elim
              (fun d1 => traceProd k (nextP (finProdDecode p.nPos q.nPos idx).1 d1) (truncTree k ⟨q, nextQ⟩))
              (fun d2 => traceProd k (truncTree k ⟨p, nextP⟩) (nextQ (finProdDecode p.nPos q.nPos idx).2 d2))
              (finSumDecode (p.dir (finProdDecode p.nPos q.nPos idx).1)
                (q.dir (finProdDecode p.nPos q.nPos idx).2) (finSumEncode (Sum.inr d))) =
            traceProd k (truncTree k ⟨p, nextP⟩) (nextQ (finProdDecode p.nPos q.nPos idx).2 d) :=
          congrArg
            (Sum.elim
              (fun d1 => traceProd k (nextP (finProdDecode p.nPos q.nPos idx).1 d1) (truncTree k ⟨q, nextQ⟩))
              (fun d2 => traceProd k (truncTree k ⟨p, nextP⟩) (nextQ (finProdDecode p.nPos q.nPos idx).2 d2)))
            (finSum_decode_encode_inr (m := p.dir (finProdDecode p.nPos q.nPos idx).1) d)
        Eq.rec (motive := fun t _ => FinPolyTrHom k t (nextQ (finProdDecode p.nPos q.nPos idx).2 d))
          (traceProdSnd k (truncTree k ⟨p, nextP⟩) (nextQ (finProdDecode p.nPos q.nPos idx).2 d))
          hdec.symm⟩

theorem traceProd_yThenOne_iface :
    (traceProd 2 yThenOne yThenOne).1.nPos = 1 ∧
    (traceProd 2 yThenOne yThenOne).1.dir ⟨0, Nat.zero_lt_succ 0⟩ = 2 :=
  ⟨rfl, rfl⟩

theorem traceProd_yThenOne_child0_eq :
    (traceProd 2 yThenOne yThenOne).2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩ =
      traceProd 1 oneTree1 yTree1 := rfl

/-- Remark 7.20 Core Obstruction: `traceProd 2 yThenOne yThenOne` admits NO morphism from `yThenOne`! -/
theorem rem720_traceProd_no_hom_yThenOne
    (h : FinPolyTrHom 2 yThenOne (traceProd 2 yThenOne yThenOne)) : False := by
  have hk : h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩ = ⟨0, Nat.zero_lt_succ 0⟩ :=
    Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩).isLt) (Nat.zero_le _))
  have hdlt : (0 : Nat) < (FinPoly.prod yPoly yPoly).dir (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) := by
    rw [hk]
    exact Nat.zero_lt_succ 1
  have hcont := h.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, hdlt⟩
  have hstep : FinPolyTrHom 1 oneTree1 (traceProd 1 oneTree1 yTree1) := by
    revert hcont
    rw [hk]
    intro hcont
    exact hcont
  exact oneTree1_to_yTree1_empty (FinPolyTrHom.comp 1 hstep (traceProdSnd 1 oneTree1 yTree1))

/-- Remark 7.20 Non-Universality Theorem: for the valid cone `(id, id)` on `yThenOne`,
the natural trace-preserving product `(traceProd, π₁, π₂)` has NO mediating morphism. -/
theorem rem720_traceProd_not_universal :
    ¬ ∃ h : FinPolyTrHom 2 yThenOne (traceProd 2 yThenOne yThenOne),
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h (traceProdFst 2 yThenOne yThenOne)) (FinPolyTrHom.id 2 yThenOne) ∧
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h (traceProdSnd 2 yThenOne yThenOne)) (FinPolyTrHom.id 2 yThenOne) := by
  intro hex
  cases hex with | intro h _ =>
  exact rem720_traceProd_no_hom_yThenOne h

/-- Valid cone morphisms `α : y2Branch → yThenOne` and `β : y2Branch → yThenZero`. -/
def y2ToOne : FinPolyTrHom 2 y2Branch yThenOne :=
  ⟨{ onPos := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
     onDir := fun _ _ => ⟨0, Nat.zero_lt_succ 1⟩ },
   fun _ _ => FinPolyTrHom.id 1 oneTree1⟩

def y2ToZero : FinPolyTrHom 2 y2Branch yThenZero :=
  ⟨{ onPos := fun _ => ⟨0, Nat.zero_lt_succ 0⟩
     onDir := fun _ _ => ⟨1, Nat.lt_succ_self 1⟩ },
   fun _ _ => FinPolyTrHom.id 1 zeroTree1⟩

/-- Concrete depth-2 coproduct universal-property witness on `yThenOne + y2Branch → yThenOne`:
`FinPolyTree.coprodElim (FinPolyTrHom.id 2 yThenOne) y2ToOne` satisfies both beta-laws and is
extensionally unique among all mediating morphisms. -/
theorem coprodElim_depth2_witness :
    FinPolyTrHom.ExtEquiv 2
      (FinPolyTrHom.comp 2 (FinPolyTree.inl yThenOne y2Branch)
        (FinPolyTree.coprodElim (FinPolyTrHom.id 2 yThenOne) y2ToOne))
      (FinPolyTrHom.id 2 yThenOne) ∧
    FinPolyTrHom.ExtEquiv 2
      (FinPolyTrHom.comp 2 (FinPolyTree.inr yThenOne y2Branch)
        (FinPolyTree.coprodElim (FinPolyTrHom.id 2 yThenOne) y2ToOne))
      y2ToOne ∧
    (∀ γ : FinPolyTrHom 2 (FinPolyTree.coprod yThenOne y2Branch) yThenOne,
      FinPolyTrHom.ExtEquiv 2
        (FinPolyTrHom.comp 2 (FinPolyTree.inl yThenOne y2Branch) γ)
        (FinPolyTrHom.id 2 yThenOne) →
      FinPolyTrHom.ExtEquiv 2
        (FinPolyTrHom.comp 2 (FinPolyTree.inr yThenOne y2Branch) γ)
        y2ToOne →
      FinPolyTrHom.ExtEquiv 2 γ
        (FinPolyTree.coprodElim (FinPolyTrHom.id 2 yThenOne) y2ToOne)) :=
  ⟨coprodElim_inl (FinPolyTrHom.id 2 yThenOne) y2ToOne,
   coprodElim_inr (FinPolyTrHom.id 2 yThenOne) y2ToOne,
   fun γ hl hr => coprodElim_uniq (FinPolyTrHom.id 2 yThenOne) y2ToOne γ hl hr⟩

/-- Remark 7.20 Cone-Conflict Obstruction: even though `y2Branch → traceProd yThenOne yThenZero`
is inhabited via the `zeroTree1` branch, NO morphism can factor the valid cone `(y2ToOne, y2ToZero)`! -/
theorem rem720_cone_conflict_y2Branch :
    ¬ ∃ h : FinPolyTrHom 2 y2Branch (traceProd 2 yThenOne yThenZero),
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h (traceProdFst 2 yThenOne yThenZero)) y2ToOne ∧
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h (traceProdSnd 2 yThenOne yThenZero)) y2ToZero := by
  intro hex
  cases hex with | intro h hfact =>
  have hk : h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩ = ⟨0, Nat.zero_lt_succ 0⟩ :=
    Fin.ext (Nat.le_antisymm (Nat.le_of_succ_le_succ (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩).isLt) (Nat.zero_le _))
  have hdir0 : h.1.onDir ⟨0, Nat.zero_lt_succ 0⟩
      ((FinPoly.fst yPoly yPoly).onDir (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩) =
      ⟨0, Nat.zero_lt_succ 1⟩ :=
    hfact.1.2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩ rfl
  have hcont := h.2 ⟨0, Nat.zero_lt_succ 0⟩
    ((FinPoly.fst yPoly yPoly).onDir (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩)
  rw [hdir0] at hcont
  have hstep : FinPolyTrHom 1 oneTree1 (traceProd 1 oneTree1 yTree1) := by
    revert hcont
    rw [hk]
    intro hcont
    exact hcont
  exact oneTree1_to_yTree1_empty (FinPolyTrHom.comp 1 hstep (traceProdSnd 1 oneTree1 yTree1))

/-- UNIVERSAL Remark 7.20 Obstruction: NO depth-2 polynomial tree `X` whatsoever whose
`π₁`-transition retains a projection to the second factor's root interface `yTree1`
can satisfy the categorical product universal property for `(yThenOne, yThenOne)`! -/
theorem rem720_no_trace_preserving_product_exists
    (X : FinPolyTree 2)
    (π1 : FinPolyTrHom 2 X yThenOne)
    (π2 : FinPolyTrHom 2 X yThenOne)
    (hpreserve : ∀ (x : Fin X.1.nPos),
      Nonempty (FinPolyTrHom 1 (X.2 x (π1.1.onDir x ⟨0, Nat.zero_lt_succ 0⟩)) yTree1))
    (huniv : ∃ h : FinPolyTrHom 2 yThenOne X,
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h π1) (FinPolyTrHom.id 2 yThenOne) ∧
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h π2) (FinPolyTrHom.id 2 yThenOne)) :
    False := by
  cases huniv with | intro h _ =>
  have hstep : FinPolyTrHom 1 oneTree1
      (X.2 (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) (π1.1.onDir (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩)) :=
    h.2 ⟨0, Nat.zero_lt_succ 0⟩ (π1.1.onDir (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) ⟨0, Nat.zero_lt_succ 0⟩)
  cases hpreserve (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) with | intro ψ =>
  exact oneTree1_to_yTree1_empty (FinPolyTrHom.comp 1 hstep ψ)

/-- Universal product forces discarding the inactive factor: any `X` admitting a morphism
from `yThenOne` cannot have any child at `h.1.onPos 0` projecting onto `yTree1`. -/
theorem rem720_universal_product_forces_discard
    (X : FinPolyTree 2)
    (h : FinPolyTrHom 2 yThenOne X)
    (d : Fin (X.1.dir (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩))) :
    ¬ Nonempty (FinPolyTrHom 1 (X.2 (h.1.onPos ⟨0, Nat.zero_lt_succ 0⟩) d) yTree1) := by
  intro hne
  cases hne with | intro ψ =>
  exact oneTree1_to_yTree1_empty (FinPolyTrHom.comp 1 (h.2 ⟨0, Nat.zero_lt_succ 0⟩ d) ψ)

/-- Contrast: the discarding additive-branching product `branchProd` drops the untaken factor
after step 1, explaining the exact separation between raw `Poly` and trace-preserving `PolyTr`. -/
def branchProd : (k : Nat) → FinPolyTree k → FinPolyTree k → FinPolyTree k
  | 0, _, _ => ()
  | _ + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ⟨FinPoly.prod p q, fun idx d =>
        let ij := finProdDecode p.nPos q.nPos idx
        Sum.elim (fun d1 => nextP ij.1 d1) (fun d2 => nextQ ij.2 d2)
          (finSumDecode (p.dir ij.1) (q.dir ij.2) d)⟩

theorem branchProd_discards_snd :
    ¬ Nonempty (FinPolyTrHom 1
      ((branchProd 2 yThenOne yThenOne).2 ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 1⟩) yTree1) := by
  intro hne
  cases hne with | intro ψ =>
  exact oneTree1_to_yTree1_empty ψ

/-- Concrete separation: `yPoly × yPoly` IS a valid product in `FinPoly` (depth 1),
whereas `traceProd yThenOne yThenOne` FAILS universality at depth 2! -/
theorem poly_vs_polyTr_product_separation :
    (∃ pair : PolyHom yPoly (FinPoly.prod yPoly yPoly),
      PolyHom.Equiv (PolyHom.comp pair (FinPoly.fst yPoly yPoly)) (PolyHom.id yPoly) ∧
      PolyHom.Equiv (PolyHom.comp pair (FinPoly.snd yPoly yPoly)) (PolyHom.id yPoly)) ∧
    (¬ ∃ h : FinPolyTrHom 2 yThenOne (traceProd 2 yThenOne yThenOne),
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h (traceProdFst 2 yThenOne yThenOne)) (FinPolyTrHom.id 2 yThenOne) ∧
      FinPolyTrHom.RootEquiv (FinPolyTrHom.comp 2 h (traceProdSnd 2 yThenOne yThenOne)) (FinPolyTrHom.id 2 yThenOne)) :=
  ⟨⟨FinPoly.prodPair (PolyHom.id yPoly) (PolyHom.id yPoly),
    poly_prod_fst (PolyHom.id yPoly) (PolyHom.id yPoly),
    poly_prod_snd (PolyHom.id yPoly) (PolyHom.id yPoly)⟩,
   rem720_traceProd_not_universal⟩

/-! ## Section 5: Monoidal Closure of Finite-Depth Polynomial Trees (Spivak Theorem 8.21 Tower, All Depths `k`) -/

/-- Level-0 (`Type`) polynomial interface `u = Σ_{A ∈ U} y^A` for the finite-depth truncation tower `UTree k`
(all depths `k : Nat`, left naturality and eval universality; inverse limit / projection-compatibility not formalized). -/
structure UPoly where
  Pos : Type
  Dir : Pos → Type

/-- Morphism of universe-indexed polynomials (dependent lens). -/
structure UPolyHom (p q : UPoly) where
  onPos : p.Pos → q.Pos
  onDir : (i : p.Pos) → q.Dir (onPos i) → p.Dir i

def UPoly.id (p : UPoly) : UPolyHom p p where
  onPos := fun i => i
  onDir := fun _ d => d

def UPoly.comp {p q r : UPoly} (f : UPolyHom p q) (g : UPolyHom q r) : UPolyHom p r where
  onPos := fun i => g.onPos (f.onPos i)
  onDir := fun i d => f.onDir i (g.onDir (f.onPos i) d)

def UPoly.tensor (p q : UPoly) : UPoly where
  Pos := p.Pos × q.Pos
  Dir := fun ij => p.Dir ij.1 × q.Dir ij.2

def UPoly.unit : UPoly where
  Pos := Unit
  Dir := fun _ => Unit

def UPoly.internalHom (p q : UPoly) : UPoly where
  Pos := UPolyHom p q
  Dir := fun f => (i : p.Pos) × q.Dir (f.onPos i)

def UPoly.curry {r p q : UPoly} (α : UPolyHom (UPoly.tensor r p) q) :
    UPolyHom r (UPoly.internalHom p q) where
  onPos := fun k =>
    { onPos := fun i => α.onPos (k, i)
      onDir := fun i d => (α.onDir (k, i) d).2 }
  onDir := fun k id => (α.onDir (k, id.1) id.2).1

def UPoly.uncurry {r p q : UPoly} (β : UPolyHom r (UPoly.internalHom p q)) :
    UPolyHom (UPoly.tensor r p) q where
  onPos := fun ki => (β.onPos ki.1).onPos ki.2
  onDir := fun ki d => (β.onDir ki.1 ⟨ki.2, d⟩, (β.onPos ki.1).onDir ki.2 d)

theorem uPoly_uncurry_curry_pos {r p q : UPoly} (α : UPolyHom (UPoly.tensor r p) q)
    (k : r.Pos) (i : p.Pos) :
    (UPoly.uncurry (UPoly.curry α)).onPos (k, i) = α.onPos (k, i) := rfl

theorem uPoly_uncurry_curry_dir {r p q : UPoly} (α : UPolyHom (UPoly.tensor r p) q)
    (k : r.Pos) (i : p.Pos) (d : q.Dir (α.onPos (k, i))) :
    (UPoly.uncurry (UPoly.curry α)).onDir (k, i) d = α.onDir (k, i) d := rfl

theorem uPoly_curry_uncurry_pos {r p q : UPoly} (β : UPolyHom r (UPoly.internalHom p q))
    (k : r.Pos) (i : p.Pos) :
    ((UPoly.curry (UPoly.uncurry β)).onPos k).onPos i = (β.onPos k).onPos i := rfl

theorem uPoly_curry_uncurry_dir_inner {r p q : UPoly} (β : UPolyHom r (UPoly.internalHom p q))
    (k : r.Pos) (i : p.Pos) (d : q.Dir ((β.onPos k).onPos i)) :
    ((UPoly.curry (UPoly.uncurry β)).onPos k).onDir i d = (β.onPos k).onDir i d := rfl

theorem uPoly_curry_uncurry_dir_outer {r p q : UPoly} (β : UPolyHom r (UPoly.internalHom p q))
    (k : r.Pos) (i : p.Pos) (d : q.Dir ((β.onPos k).onPos i)) :
    (UPoly.curry (UPoly.uncurry β)).onDir k ⟨i, d⟩ = β.onDir k ⟨i, d⟩ := rfl

/-- Depth-`k` universe polynomial trees `PolyTr_U^(k)` (Spivak inverse-limit tower),
defined recursively via `Sigma`/`PUnit` for strict `[]`-axiom Pure-Init verification. -/
def UTree : Nat → Type 1
  | 0 => PUnit
  | k + 1 => (iface : UPoly) × ((i : iface.Pos) → iface.Dir i → UTree k)

/-- Morphism in `PolyTr_U^(k)(p, q)`. -/
def UTreeHom : (k : Nat) → UTree k → UTree k → Type 1
  | 0, _, _ => PUnit
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      (root : UPolyHom p q) ×
      ((i : p.Pos) → (d : q.Dir (root.onPos i)) →
        UTreeHom k (nextP i (root.onDir i d)) (nextQ (root.onPos i) d))

def UTreeHom.id : (k : Nat) → (p : UTree k) → UTreeHom k p p
  | 0, _ => PUnit.unit
  | k + 1, ⟨p, nextP⟩ => ⟨UPoly.id p, fun i d => UTreeHom.id k (nextP i d)⟩

def UTreeHom.comp : (k : Nat) → {p q r : UTree k} →
    UTreeHom k p q → UTreeHom k q r → UTreeHom k p r
  | 0, _, _, _, _, _ => PUnit.unit
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩ =>
      ⟨UPoly.comp f g,
       fun i d => UTreeHom.comp k (cf i (g.onDir (f.onPos i) d)) (cg (f.onPos i) d)⟩

/-- Pointwise equivalence on `UTreeHom` (strictly `[]` axioms, zero `funext` / `propext`). -/
def UTreeHom.Equiv : (k : Nat) → {p q : UTree k} → UTreeHom k p q → UTreeHom k p q → Prop
  | 0, _, _, _, _ => True
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩, ⟨f, cf⟩, ⟨g, cg⟩ =>
      ∃ h : f = g,
        Eq.rec
          (motive := fun g' _ =>
            ((i : p.Pos) → (d : q.Dir (g'.onPos i)) →
              UTreeHom k (nextP i (g'.onDir i d)) (nextQ (g'.onPos i) d)) → Prop)
          (fun cg' => ∀ i d, UTreeHom.Equiv k (cf i d) (cg' i d)) h cg

theorem uTreeHom_equiv_refl : (k : Nat) → {p q : UTree k} → (α : UTreeHom k p q) →
    UTreeHom.Equiv k α α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cf⟩ => ⟨rfl, fun i d => uTreeHom_equiv_refl k (cf i d)⟩

theorem uTreeHom_comp_id_left : (k : Nat) → {p q : UTree k} → (α : UTreeHom k p q) →
    UTreeHom.Equiv k (UTreeHom.comp k (UTreeHom.id k p) α) α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cf⟩ => ⟨rfl, fun i d => uTreeHom_comp_id_left k (cf i d)⟩

theorem uTreeHom_comp_id_right : (k : Nat) → {p q : UTree k} → (α : UTreeHom k p q) →
    UTreeHom.Equiv k (UTreeHom.comp k α (UTreeHom.id k q)) α
  | 0, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cf⟩ => ⟨rfl, fun i d => uTreeHom_comp_id_right k (cf i d)⟩

theorem uTreeHom_comp_assoc : (k : Nat) → {p q r s : UTree k} →
    (α : UTreeHom k p q) → (β : UTreeHom k q r) → (γ : UTreeHom k r s) →
    UTreeHom.Equiv k (UTreeHom.comp k (UTreeHom.comp k α β) γ) (UTreeHom.comp k α (UTreeHom.comp k β γ))
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩, ⟨h, ch⟩ =>
      ⟨rfl, fun i d =>
        uTreeHom_comp_assoc k
          (cf i (g.onDir (f.onPos i) (h.onDir (g.onPos (f.onPos i)) d)))
          (cg (f.onPos i) (h.onDir (g.onPos (f.onPos i)) d))
          (ch (g.onPos (f.onPos i)) d)⟩

/-- Monoidal unit tree `y_bar`, tensor product `p ⊗ q`, and internal hom `[p, q]` at all depths `k`. -/
def UTree.unit : (k : Nat) → UTree k
  | 0 => PUnit.unit
  | k + 1 => ⟨UPoly.unit, fun _ _ => UTree.unit k⟩

def UTree.tensor : (k : Nat) → UTree k → UTree k → UTree k
  | 0, _, _ => PUnit.unit
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ⟨UPoly.tensor p q, fun ij d => UTree.tensor k (nextP ij.1 d.1) (nextQ ij.2 d.2)⟩

def UTree.internalHom : (k : Nat) → UTree k → UTree k → UTree k
  | 0, _, _ => PUnit.unit
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ⟨UPoly.internalHom p q,
       fun f id => UTree.internalHom k (nextP id.1 (f.onDir id.1 id.2)) (nextQ (f.onPos id.1) id.2)⟩

def UTree.swap : (k : Nat) → (p q : UTree k) → UTreeHom k (UTree.tensor k p q) (UTree.tensor k q p)
  | 0, _, _ => PUnit.unit
  | k + 1, ⟨_, nextP⟩, ⟨_, nextQ⟩ =>
      ⟨{ onPos := fun ij => (ij.2, ij.1)
         onDir := fun _ d => (d.2, d.1) },
       fun ij d => UTree.swap k (nextP ij.1 d.2) (nextQ ij.2 d.1)⟩

theorem uTree_swap_invol : (k : Nat) → (p q : UTree k) →
    UTreeHom.Equiv k (UTreeHom.comp k (UTree.swap k p q) (UTree.swap k q p))
      (UTreeHom.id k (UTree.tensor k p q))
  | 0, _, _ => trivial
  | k + 1, ⟨_, nextP⟩, ⟨_, nextQ⟩ =>
      ⟨rfl, fun ij d => uTree_swap_invol k (nextP ij.1 d.1) (nextQ ij.2 d.2)⟩

def UTree.tensorHom : (k : Nat) → {p1 q1 p2 q2 : UTree k} →
    UTreeHom k p1 q1 → UTreeHom k p2 q2 → UTreeHom k (UTree.tensor k p1 p2) (UTree.tensor k q1 q2)
  | 0, _, _, _, _, _, _ => PUnit.unit
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨g, cg⟩ =>
      ⟨{ onPos := fun ij => (f.onPos ij.1, g.onPos ij.2)
         onDir := fun ij d => (f.onDir ij.1 d.1, g.onDir ij.2 d.2) },
       fun ij d => UTree.tensorHom k (cf ij.1 d.1) (cg ij.2 d.2)⟩

theorem uTree_tensorHom_id : (k : Nat) → (p q : UTree k) →
    UTreeHom.Equiv k (UTree.tensorHom k (UTreeHom.id k p) (UTreeHom.id k q))
      (UTreeHom.id k (UTree.tensor k p q))
  | 0, _, _ => trivial
  | k + 1, ⟨_, nextP⟩, ⟨_, nextQ⟩ =>
      ⟨rfl, fun ij d => uTree_tensorHom_id k (nextP ij.1 d.1) (nextQ ij.2 d.2)⟩

theorem uTree_tensorHom_comp : (k : Nat) → {p1 q1 r1 p2 q2 r2 : UTree k} →
    (f1 : UTreeHom k p1 q1) → (g1 : UTreeHom k q1 r1) →
    (f2 : UTreeHom k p2 q2) → (g2 : UTreeHom k q2 r2) →
    UTreeHom.Equiv k
      (UTreeHom.comp k (UTree.tensorHom k f1 f2) (UTree.tensorHom k g1 g2))
      (UTree.tensorHom k (UTreeHom.comp k f1 g1) (UTreeHom.comp k f2 g2))
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f1, cf1⟩, ⟨g1, cg1⟩, ⟨f2, cf2⟩, ⟨g2, cg2⟩ =>
      ⟨rfl, fun ij d =>
        uTree_tensorHom_comp k
          (cf1 ij.1 (g1.onDir (f1.onPos ij.1) d.1)) (cg1 (f1.onPos ij.1) d.1)
          (cf2 ij.2 (g2.onDir (f2.onPos ij.2) d.2)) (cg2 (f2.onPos ij.2) d.2)⟩

/-- Monoidal closure adjunction (Spivak Theorem 8.21): `PolyTr^(k)(r ⊗ p, q) ≃ PolyTr^(k)(r, [p, q])`. -/
def UTree.curry : (k : Nat) → {r p q : UTree k} →
    UTreeHom k (UTree.tensor k r p) q → UTreeHom k r (UTree.internalHom k p q)
  | 0, _, _, _, _ => PUnit.unit
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨α0, cα⟩ =>
      ⟨UPoly.curry α0, fun idx id => UTree.curry k (cα (idx, id.1) id.2)⟩

def UTree.uncurry : (k : Nat) → {r p q : UTree k} →
    UTreeHom k r (UTree.internalHom k p q) → UTreeHom k (UTree.tensor k r p) q
  | 0, _, _, _, _ => PUnit.unit
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨β0, cβ⟩ =>
      ⟨UPoly.uncurry β0, fun ki d => UTree.uncurry k (cβ ki.1 ⟨ki.2, d⟩)⟩

theorem thm821_uTree_uncurry_curry : (k : Nat) → {r p q : UTree k} →
    (α : UTreeHom k (UTree.tensor k r p) q) →
    UTreeHom.Equiv k (UTree.uncurry k (UTree.curry k α)) α
  | 0, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cα⟩ =>
      ⟨rfl, fun ki d => thm821_uTree_uncurry_curry k (cα ki d)⟩

theorem thm821_uTree_curry_uncurry : (k : Nat) → {r p q : UTree k} →
    (β : UTreeHom k r (UTree.internalHom k p q)) →
    UTreeHom.Equiv k (UTree.curry k (UTree.uncurry k β)) β
  | 0, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cβ⟩ =>
      ⟨rfl, fun idx id => thm821_uTree_curry_uncurry k (cβ idx id)⟩

theorem thm821_uTree_curry_natural_left : (k : Nat) → {r' r p q : UTree k} →
    (h : UTreeHom k r' r) → (α : UTreeHom k (UTree.tensor k r p) q) →
    UTreeHom.Equiv k
      (UTree.curry k (UTreeHom.comp k (UTree.tensorHom k h (UTreeHom.id k p)) α))
      (UTreeHom.comp k h (UTree.curry k α))
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨f, cf⟩, ⟨α0, cα⟩ =>
      ⟨rfl, fun idx id =>
        thm821_uTree_curry_natural_left k
          (cf idx (α0.onDir (f.onPos idx, id.1) id.2).1)
          (cα (f.onPos idx, id.1) id.2)⟩

/-- Evaluation morphism `eval : [p, q] ⊗ p → q` obtained by uncurrying `id_[p,q]`. -/
def UTree.eval (k : Nat) (p q : UTree k) :
    UTreeHom k (UTree.tensor k (UTree.internalHom k p q) p) q :=
  UTree.uncurry k (UTreeHom.id k (UTree.internalHom k p q))

theorem thm821_uTree_eval_universal : (k : Nat) → {r p q : UTree k} →
    (α : UTreeHom k (UTree.tensor k r p) q) →
    UTreeHom.Equiv k
      (UTreeHom.comp k (UTree.tensorHom k (UTree.curry k α) (UTreeHom.id k p)) (UTree.eval k p q))
      α
  | 0, _, _, _, _ => trivial
  | k + 1, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, cα⟩ =>
      ⟨rfl, fun ki d => thm821_uTree_eval_universal k (cα ki d)⟩

/-! ## Section 6: Finite-State Traced Dynamical Coalitions (`OrgTr`) & Closure Theorems -/

/-- A finite-state traced dynamical coalition (`[p, q]`-coalgebra / `OrgTr` 1-cell)
with state space `S`, input interface `p`, output interface `q`,
state-dependent dependent lens `(onPos, onDir)`, and exact state update `step`. -/
structure OrgCoalition (S : Type) (p q : FinPoly) where
  onPos : S → Fin p.nPos → Fin q.nPos
  onDir : (s : S) → (i : Fin p.nPos) → Fin (q.dir (onPos s i)) → Fin (p.dir i)
  step  : (s : S) → (i : Fin p.nPos) → Fin (q.dir (onPos s i)) → S

/-- Step-invariance predicate on the state space `S` of a coalition `M`. -/
def OrgCoalition.PreservesInv {S : Type} {p q : FinPoly}
    (M : OrgCoalition S p q) (Inv : S → Prop) : Prop :=
  ∀ (s : S) (i : Fin p.nPos) (d : Fin (q.dir (M.onPos s i))), Inv s → Inv (M.step s i d)

def OrgCoalition.id (p : FinPoly) : OrgCoalition Unit p p where
  onPos := fun _ i => i
  onDir := fun _ _ d => d
  step  := fun _ _ _ => ()

/-- Sequential composition `M₁ ⨾ M₂` in `OrgTr` on product state space `S₁ × S₂`. -/
def OrgCoalition.seq {S1 S2 : Type} {p q r : FinPoly}
    (M1 : OrgCoalition S1 p q) (M2 : OrgCoalition S2 q r) :
    OrgCoalition (S1 × S2) p r where
  onPos := fun (s1, s2) i => M2.onPos s2 (M1.onPos s1 i)
  onDir := fun (s1, s2) i d => M1.onDir s1 i (M2.onDir s2 (M1.onPos s1 i) d)
  step  := fun (s1, s2) i d =>
    (M1.step s1 i (M2.onDir s2 (M1.onPos s1 i) d), M2.step s2 (M1.onPos s1 i) d)

/-- Parallel monoidal composition `M₁ ⊗ M₂` in `OrgTr` on `S₁ × S₂`. -/
def OrgCoalition.tensor {S1 S2 : Type} {p1 q1 p2 q2 : FinPoly}
    (M1 : OrgCoalition S1 p1 q1) (M2 : OrgCoalition S2 p2 q2) :
    OrgCoalition (S1 × S2) (FinPoly.tensor p1 p2) (FinPoly.tensor q1 q2) where
  onPos := fun (s1, s2) k =>
    let ij := finProdDecode p1.nPos p2.nPos k
    finProdEncode (M1.onPos s1 ij.1) (M2.onPos s2 ij.2)
  onDir := fun (s1, s2) k d =>
    let ij := finProdDecode p1.nPos p2.nPos k
    let ab := finProdDecode (q1.dir (M1.onPos s1 ij.1)) (q2.dir (M2.onPos s2 ij.2))
      (finCast (tensorDir_encode q1 q2 (M1.onPos s1 ij.1) (M2.onPos s2 ij.2)) d)
    finProdEncode (M1.onDir s1 ij.1 ab.1) (M2.onDir s2 ij.2 ab.2)
  step := fun (s1, s2) k d =>
    let ij := finProdDecode p1.nPos p2.nPos k
    let ab := finProdDecode (q1.dir (M1.onPos s1 ij.1)) (q2.dir (M2.onPos s2 ij.2))
      (finCast (tensorDir_encode q1 q2 (M1.onPos s1 ij.1) (M2.onPos s2 ij.2)) d)
    (M1.step s1 ij.1 ab.1, M2.step s2 ij.2 ab.2)

/-- Feedback-traced closure of a dynamical coalition `M : OrgCoalition S (p ⊗ f) (q ⊗ f)`:
a delayed state-register `(s, pos_f)` feeds the feedback position `pos_f` into the input
and latches the current (pre-update) feedback output back into state on every round
(`org_feedback_preserves_inv` tracks `Inv ∘ fst` on `S`). -/
def OrgCoalition.feedback {S : Type} {p q f : FinPoly}
    (M : OrgCoalition S (FinPoly.tensor p f) (FinPoly.tensor q f))
    (fbDir : (s : S) → (j : Fin f.nPos) → Fin (f.dir j)) :
    OrgCoalition (S × Fin f.nPos) p q where
  onPos := fun (s, jf) i =>
    (finProdDecode q.nPos f.nPos (M.onPos s (finProdEncode i jf))).1
  onDir := fun (s, jf) i dq =>
    let outQF := finProdDecode q.nPos f.nPos (M.onPos s (finProdEncode i jf))
    let df := fbDir s outQF.2
    let dpf := M.onDir s (finProdEncode i jf) (finProdEncode dq df)
    (finProdDecode (p.dir i) (f.dir jf) (finCast (tensorDir_encode p f i jf) dpf)).1
  step := fun (s, jf) i dq =>
    let outQF := finProdDecode q.nPos f.nPos (M.onPos s (finProdEncode i jf))
    let df := fbDir s outQF.2
    (M.step s (finProdEncode i jf) (finProdEncode dq df), outQF.2)

theorem org_seq_preserves_inv {S1 S2 : Type} {p q r : FinPoly}
    (M1 : OrgCoalition S1 p q) (M2 : OrgCoalition S2 q r)
    (Inv1 : S1 → Prop) (Inv2 : S2 → Prop)
    (h1 : M1.PreservesInv Inv1) (h2 : M2.PreservesInv Inv2) :
    (OrgCoalition.seq M1 M2).PreservesInv (fun s => Inv1 s.1 ∧ Inv2 s.2) := by
  intro s i d hs
  exact ⟨h1 s.1 i (M2.onDir s.2 (M1.onPos s.1 i) d) hs.1, h2 s.2 (M1.onPos s.1 i) d hs.2⟩

theorem org_tensor_preserves_inv {S1 S2 : Type} {p1 q1 p2 q2 : FinPoly}
    (M1 : OrgCoalition S1 p1 q1) (M2 : OrgCoalition S2 p2 q2)
    (Inv1 : S1 → Prop) (Inv2 : S2 → Prop)
    (h1 : M1.PreservesInv Inv1) (h2 : M2.PreservesInv Inv2) :
    (OrgCoalition.tensor M1 M2).PreservesInv (fun s => Inv1 s.1 ∧ Inv2 s.2) := by
  intro s k d hs
  exact ⟨h1 s.1 _ _ hs.1, h2 s.2 _ _ hs.2⟩

theorem org_feedback_preserves_inv {S : Type} {p q f : FinPoly}
    (M : OrgCoalition S (FinPoly.tensor p f) (FinPoly.tensor q f))
    (fbDir : (s : S) → (j : Fin f.nPos) → Fin (f.dir j))
    (Inv : S → Prop) (hM : M.PreservesInv Inv) :
    (OrgCoalition.feedback M fbDir).PreservesInv (fun sf => Inv sf.1) := by
  intro sf i dq hs
  exact hM sf.1 _ _ hs

theorem org_id_left_onPos {S : Type} {p q : FinPoly} (M : OrgCoalition S p q)
    (s : S) (i : Fin p.nPos) :
    (OrgCoalition.seq (OrgCoalition.id p) M).onPos ((), s) i = M.onPos s i := rfl

theorem org_id_right_onPos {S : Type} {p q : FinPoly} (M : OrgCoalition S p q)
    (s : S) (i : Fin p.nPos) :
    (OrgCoalition.seq M (OrgCoalition.id q)).onPos (s, ()) i = M.onPos s i := rfl

theorem org_seq_assoc_onPos {S1 S2 S3 : Type} {p q r t : FinPoly}
    (M1 : OrgCoalition S1 p q) (M2 : OrgCoalition S2 q r) (M3 : OrgCoalition S3 r t)
    (s1 : S1) (s2 : S2) (s3 : S3) (i : Fin p.nPos) :
    (OrgCoalition.seq (OrgCoalition.seq M1 M2) M3).onPos ((s1, s2), s3) i =
      (OrgCoalition.seq M1 (OrgCoalition.seq M2 M3)).onPos (s1, (s2, s3)) i := rfl

theorem org_seq_assoc_onDir {S1 S2 S3 : Type} {p q r t : FinPoly}
    (M1 : OrgCoalition S1 p q) (M2 : OrgCoalition S2 q r) (M3 : OrgCoalition S3 r t)
    (s1 : S1) (s2 : S2) (s3 : S3) (i : Fin p.nPos)
    (d : Fin (t.dir (M3.onPos s3 (M2.onPos s2 (M1.onPos s1 i))))) :
    (OrgCoalition.seq (OrgCoalition.seq M1 M2) M3).onDir ((s1, s2), s3) i d =
      (OrgCoalition.seq M1 (OrgCoalition.seq M2 M3)).onDir (s1, (s2, s3)) i d := rfl

theorem org_seq_assoc_step {S1 S2 S3 : Type} {p q r t : FinPoly}
    (M1 : OrgCoalition S1 p q) (M2 : OrgCoalition S2 q r) (M3 : OrgCoalition S3 r t)
    (s1 : S1) (s2 : S2) (s3 : S3) (i : Fin p.nPos)
    (d : Fin (t.dir (M3.onPos s3 (M2.onPos s2 (M1.onPos s1 i))))) :
    ((OrgCoalition.seq (OrgCoalition.seq M1 M2) M3).step ((s1, s2), s3) i d).1.1 =
      ((OrgCoalition.seq M1 (OrgCoalition.seq M2 M3)).step (s1, (s2, s3)) i d).1 ∧
    ((OrgCoalition.seq (OrgCoalition.seq M1 M2) M3).step ((s1, s2), s3) i d).1.2 =
      ((OrgCoalition.seq M1 (OrgCoalition.seq M2 M3)).step (s1, (s2, s3)) i d).2.1 ∧
    ((OrgCoalition.seq (OrgCoalition.seq M1 M2) M3).step ((s1, s2), s3) i d).2 =
      ((OrgCoalition.seq M1 (OrgCoalition.seq M2 M3)).step (s1, (s2, s3)) i d).2.2 :=
  ⟨rfl, rfl, rfl⟩

/-- Spivak Prop 10.6 finite analog: 1-state `OrgCoalition Unit p q` recovers `PolyHom p q` identically. -/
def orgUnitToPolyHom {p q : FinPoly} (M : OrgCoalition Unit p q) : PolyHom p q where
  onPos := M.onPos ()
  onDir := M.onDir ()

def polyHomToOrgUnit {p q : FinPoly} (f : PolyHom p q) : OrgCoalition Unit p q where
  onPos := fun _ => f.onPos
  onDir := fun _ => f.onDir
  step  := fun _ _ _ => ()

theorem org_unit_recovers_polyHom_lr {p q : FinPoly} (f : PolyHom p q) :
    orgUnitToPolyHom (polyHomToOrgUnit f) = f := rfl

theorem org_unit_recovers_polyHom_rl {p q : FinPoly} (M : OrgCoalition Unit p q) :
    PolyHom.Equiv (orgUnitToPolyHom (polyHomToOrgUnit (orgUnitToPolyHom M))) (orgUnitToPolyHom M) :=
  polyHom_equiv_refl (orgUnitToPolyHom M)

/-- Homogeneous interface `(nPos, nDir)` polynomial and trace runner over discrete rounds. -/
def homPoly (nPos nDir : Nat) : FinPoly := { nPos := nPos, dir := fun _ => nDir }

def orgRunHomTrace {S : Type} {pPos pDir qPos qDir : Nat}
    (M : OrgCoalition S (homPoly pPos pDir) (homPoly qPos qDir)) :
    S → List (Fin pPos × Fin qDir) → S
  | s, [] => s
  | s, (i, d) :: rest => orgRunHomTrace M (M.step s i d) rest

theorem orgRunHomTrace_preserves_inv {S : Type} {pPos pDir qPos qDir : Nat}
    (M : OrgCoalition S (homPoly pPos pDir) (homPoly qPos qDir))
    (Inv : S → Prop) (hInv : M.PreservesInv Inv)
    (trace : List (Fin pPos × Fin qDir)) (s : S) (hs : Inv s) :
    Inv (orgRunHomTrace M s trace) := by
  induction trace generalizing s with
  | nil => exact hs
  | cons hd tl ih =>
      unfold orgRunHomTrace
      exact ih (M.step s hd.1 hd.2) (hInv s hd.1 hd.2 hs)

theorem orgRunHomTrace_append {S : Type} {pPos pDir qPos qDir : Nat}
    (M : OrgCoalition S (homPoly pPos pDir) (homPoly qPos qDir))
    (s : S) (t1 t2 : List (Fin pPos × Fin qDir)) :
    orgRunHomTrace M s (t1 ++ t2) = orgRunHomTrace M (orgRunHomTrace M s t1) t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons hd tl ih => exact ih (M.step s hd.1 hd.2)

/-- Interface-reshaping state machine unrolling into a depth-`k` `FinPolyTree k`. -/
structure DynamicSystem (S : Type) where
  iface : S → FinPoly
  next  : (s : S) → (i : Fin (iface s).nPos) → Fin ((iface s).dir i) → S

def unrollDynamic {S : Type} (D : DynamicSystem S) : (k : Nat) → S → FinPolyTree k
  | 0, _ => ()
  | k + 1, s => ⟨D.iface s, fun i d => unrollDynamic D k (D.next s i d)⟩

/-- Pointwise tree bisimulation equivalence at depth `k` (strictly `[]` axioms). -/
def FinPolyTree.Bisim : (k : Nat) → FinPolyTree k → FinPolyTree k → Prop
  | 0, _, _ => True
  | k + 1, ⟨p, nextP⟩, ⟨q, nextQ⟩ =>
      ∃ h : p = q,
        Eq.rec
          (motive := fun q' _ => ((i : Fin q'.nPos) → Fin (q'.dir i) → FinPolyTree k) → Prop)
          (fun nextQ' => ∀ i d, FinPolyTree.Bisim k (nextP i d) (nextQ' i d)) h nextQ

theorem unrollDynamic_trunc_bisim {S : Type} (D : DynamicSystem S) :
    (k : Nat) → (s : S) →
      FinPolyTree.Bisim k (truncTree k (unrollDynamic D (k + 1) s)) (unrollDynamic D k s)
  | 0, _ => trivial
  | k + 1, s => ⟨rfl, fun i d => unrollDynamic_trunc_bisim D k (D.next s i d)⟩

/-- Concrete 2-state traced coalition witness over `homPoly 2 2` preserving even-parity invariant. -/
def twoStepCoalition : OrgCoalition Nat (homPoly 2 2) (homPoly 2 2) where
  onPos := fun _ i => i
  onDir := fun _ _ d => d
  step  := fun s i d => s + 2 * (i.val + d.val)

def isEvenNat (n : Nat) : Prop := ∃ k : Nat, n = 2 * k

theorem twoStepCoalition_preserves_even :
    twoStepCoalition.PreservesInv isEvenNat := by
  intro s i d hs
  cases hs with | intro k hk =>
  refine ⟨k + (i.val + d.val), ?_⟩
  change s + 2 * (i.val + d.val) = 2 * (k + (i.val + d.val))
  rw [hk, Nat.mul_add 2 k (i.val + d.val)]

theorem twoStepCoalition_seq_preserves_even :
    (OrgCoalition.seq twoStepCoalition twoStepCoalition).PreservesInv
      (fun s => isEvenNat s.1 ∧ isEvenNat s.2) :=
  org_seq_preserves_inv twoStepCoalition twoStepCoalition isEvenNat isEvenNat
    twoStepCoalition_preserves_even twoStepCoalition_preserves_even

theorem twoStepCoalition_feedback_preserves_even :
    (OrgCoalition.feedback
      (OrgCoalition.tensor twoStepCoalition (OrgCoalition.id (homPoly 2 2)))
      (fun _ _ => ⟨0, Nat.zero_lt_succ 1⟩)).PreservesInv
      (fun sf => isEvenNat sf.1.1) := by
  intro sf i dq hs
  exact twoStepCoalition_preserves_even sf.1.1 _ _ hs

end Ground0PolyTr
