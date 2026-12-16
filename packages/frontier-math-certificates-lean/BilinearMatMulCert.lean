/-!
Exact Bilinear Matrix-Multiplication Complexity Certificates (`Z` and `F_2`).

Formally verifies in Pure-`Init` Lean `4.36.0` (zero external imports, zero custom axioms)
the exact 6-index Brent tensor identities for:
- Strassen `<2,2,2> <= 7` over `Z` (`64` tensor entries)
- Laderman `<3,3,3> <= 23` over `Z` (`729` tensor entries)
- Flip-graph `<2,4,4> <= 26` over `F_2` (`1,024` tensor entries)
- Flip-graph `<3,3,4> <= 29` over `F_2` (`1,296` tensor entries)
- Flip-graph `<3,4,4> <= 39` over `F_2` (`2,304` tensor entries)
- Flip-graph `<4,4,4> <= 47` over `F_2` (`4,096` tensor entries)

Over `F_2`, we prove exact equivalence between the raw 6-variable tensor identity and a
carry-free radix-64 packed verifier (`terms.length < 64`), enabling full kernel reduction
of all `4,096` entries of `<4,4,4> <= 47` via pure `decide`.
-/

namespace FrontierMath.BilinearMatMul

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, P => allBelow k P && P k

theorem allBelow_true_iff (k : Nat) (P : Nat → Bool) :
    allBelow k P = true ↔ ∀ i, i < k → P i = true := by
  induction k with
  | zero =>
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hlt : i < k
      · exact h1 i hlt
      · have heq : i = k := by omega
        rw [heq]; exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h k (by omega)⟩

-- =========================================================================
-- PART 1: EXACT INTEGER MATRIX-MULTIPLICATION SCHEMES (Z)
-- =========================================================================

def matMulEntryZ (n p : Nat) (terms : List (List Int × List Int × List Int))
    (i j k l q s : Nat) : Int :=
  terms.foldl (fun acc t =>
    acc + t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 * t.2.2.getD (q * p + s) 0) 0

def IsMatMulSchemeZ (m n p : Nat) (terms : List (List Int × List Int × List Int)) : Prop :=
  ∀ i j k l q s, i < m → j < n → k < n → l < p → q < m → s < p →
    matMulEntryZ n p terms i j k l q s = if q = i ∧ j = k ∧ s = l then 1 else 0

def activeZ (aIdx bIdx : Nat) (terms : List (List Int × List Int × List Int)) :
    List (Int × List Int) :=
  terms.foldr (fun t acc =>
    let uv := t.1.getD aIdx 0 * t.2.1.getD bIdx 0
    if decide (uv = 0) then acc else (uv, t.2.2) :: acc) []

def evalActiveZ (cIdx : Nat) (act : List (Int × List Int)) : Int :=
  act.foldl (fun acc pr => acc + pr.1 * pr.2.getD cIdx 0) 0

theorem foldl_int_shift {α : Type} (f : α → Int) (xs : List α) (init : Int) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem evalActiveZ_eq_matMulEntryZ (n p : Nat)
    (terms : List (List Int × List Int × List Int)) (i j k l q s : Nat) :
    evalActiveZ (q * p + s) (activeZ (i * n + j) (k * p + l) terms) =
      matMulEntryZ n p terms i j k l q s := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    unfold activeZ matMulEntryZ at *
    simp only [List.foldr, List.foldl]
    have hshift := foldl_int_shift
      (fun x : List Int × List Int × List Int =>
        x.1.getD (i * n + j) 0 * x.2.1.getD (k * p + l) 0 * x.2.2.getD (q * p + s) 0)
      ts (0 + t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 * t.2.2.getD (q * p + s) 0)
    rw [hshift]
    cases h0 : decide (t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 = 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, evalActiveZ, List.foldl]
      have hshift2 := foldl_int_shift
        (fun x : Int × List Int => x.1 * x.2.getD (q * p + s) 0)
        (List.foldr
          (fun t acc =>
            let uv := t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0
            if decide (uv = 0) then acc else (uv, t.2.2) :: acc)
          [] ts)
        (0 + t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 * t.2.2.getD (q * p + s) 0)
      rw [hshift2]
      dsimp only [evalActiveZ] at ih
      rw [ih]
    · simp only [↓reduceIte]
      have hz : t.1.getD (i * n + j) 0 * t.2.1.getD (k * p + l) 0 = 0 := of_decide_eq_true h0
      rw [hz, ih]; simp

def checkMatMulZ (m n p : Nat) (terms : List (List Int × List Int × List Int)) : Bool :=
  allBelow m fun i =>
  allBelow n fun j =>
  allBelow n fun k =>
  allBelow p fun l =>
    let act := activeZ (i * n + j) (k * p + l) terms
    allBelow m fun q =>
    allBelow p fun s =>
      decide (evalActiveZ (q * p + s) act = (if q = i ∧ j = k ∧ s = l then 1 else 0))

theorem checkMatMulZ_sound (m n p : Nat) (terms : List (List Int × List Int × List Int))
    (h : checkMatMulZ m n p terms = true) :
    IsMatMulSchemeZ m n p terms := by
  intro i j k l q s hi hj hk hl hq hs
  unfold checkMatMulZ at h
  have h1 := (allBelow_true_iff m _).mp h i hi
  have h2 := (allBelow_true_iff n _).mp h1 j hj
  have h3 := (allBelow_true_iff n _).mp h2 k hk
  have h4 := (allBelow_true_iff p _).mp h3 l hl
  have h5 := (allBelow_true_iff m _).mp h4 q hq
  have h6 := (allBelow_true_iff p _).mp h5 s hs
  have heq := of_decide_eq_true h6
  rw [← evalActiveZ_eq_matMulEntryZ n p terms i j k l q s, heq]

-- =========================================================================
-- PART 2: EXACT F_2 BITMASK SCHEMES WITH CARRY-FREE RADIX-64 VERIFIER
-- =========================================================================

def bitAt (mask idx : Nat) : Bool :=
  decide ((mask / (2 ^ idx)) % 2 = 1)

def matMulEntryF2 (n p : Nat) (terms : List (Nat × Nat × Nat))
    (i j k l q s : Nat) : Bool :=
  terms.foldl (fun acc t =>
    if bitAt t.1 (i * n + j) && bitAt t.2.1 (k * p + l) && bitAt t.2.2 (q * p + s)
    then !acc else acc) false

def IsMatMulSchemeF2 (m n p : Nat) (terms : List (Nat × Nat × Nat)) : Prop :=
  ∀ i j k l q s, i < m → j < n → k < n → l < p → q < m → s < p →
    matMulEntryF2 n p terms i j k l q s = decide (q = i ∧ j = k ∧ s = l)

def countIdx (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat)) : Nat :=
  terms.foldl (fun acc t =>
    if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx
    then acc + 1 else acc) 0

theorem foldl_nat_shift {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl]
    rw [ih (init + f x), ih (0 + f x)]
    omega

theorem foldl_count_xor_aux (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat))
    (accN : Nat) (accB : Bool) (hinv : decide (accN % 2 = 1) = accB) :
    decide (terms.foldl (fun acc t =>
      if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx then acc + 1 else acc) accN % 2 = 1) =
    terms.foldl (fun acc t =>
      if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx then !acc else acc) accB := by
  induction terms generalizing accN accB with
  | nil => exact hinv
  | cons t ts ih =>
    simp only [List.foldl]
    by_cases hc : (bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx) = true
    · simp only [hc, ↓reduceIte]
      apply ih
      have hflip : decide ((accN + 1) % 2 = 1) = !decide (accN % 2 = 1) := by
        cases hmod : accN % 2 with
        | zero =>
          have h1 : (accN + 1) % 2 = 1 := by omega
          rw [h1]; rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          have h2 : (accN + 1) % 2 = 0 := by omega
          rw [h2]; rfl
      rw [hflip, hinv]
    · simp only [hc]
      exact ih accN accB hinv

theorem countIdx_mod2_eq_matMulEntryF2 (n p : Nat) (terms : List (Nat × Nat × Nat))
    (i j k l q s : Nat) :
    decide (countIdx (i * n + j) (k * p + l) (q * p + s) terms % 2 = 1) =
      matMulEntryF2 n p terms i j k l q s :=
  foldl_count_xor_aux (i * n + j) (k * p + l) (q * p + s) terms 0 false rfl

theorem countIdx_le_length_aux (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat)) (acc : Nat) :
    terms.foldl (fun a t =>
      if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx then a + 1 else a) acc
    ≤ acc + terms.length := by
  induction terms generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl, List.length]
    cases hc : (bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 cIdx)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := ih acc
      omega
    · simp only [↓reduceIte]
      have h := ih (acc + 1)
      omega

theorem countIdx_le_length (aIdx bIdx cIdx : Nat) (terms : List (Nat × Nat × Nat)) :
    countIdx aIdx bIdx cIdx terms ≤ terms.length := by
  unfold countIdx
  have h := countIdx_le_length_aux aIdx bIdx cIdx terms 0
  omega

def polyEval (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K + 1, f => polyEval B K f + f K * B ^ K

theorem polyEval_add (B K : Nat) (f g : Nat → Nat) :
    polyEval B K f + polyEval B K g = polyEval B K (fun c => f c + g c) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [polyEval, Nat.add_mul]
    omega

theorem polyEval_zero (B K : Nat) : polyEval B K (fun _ => 0) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp only [polyEval, ih, Nat.zero_mul, Nat.add_zero]

theorem polyEval_lt (B K : Nat) (f : Nat → Nat)
    (hf : ∀ c, c < K → f c < B) :
    polyEval B K f < B ^ K := by
  induction K with
  | zero => simp [polyEval]
  | succ K ih =>
    simp only [polyEval]
    have h1 : polyEval B K f < B ^ K := ih (fun c hc => hf c (by omega))
    have h2 : f K < B := hf K (by omega)
    have h3 : f K + 1 ≤ B := by omega
    have h4 : (f K + 1) * B ^ K ≤ B * B ^ K := Nat.mul_le_mul_right (B ^ K) h3
    have h5 : B ^ (K + 1) = B * B ^ K := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h6 : (f K + 1) * B ^ K = f K * B ^ K + B ^ K := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem polyEval_digit (B K c : Nat) (f : Nat → Nat) (hB : 0 < B)
    (hf : ∀ i, i < K → f i < B) (hc : c < K) :
    (polyEval B K f / B ^ c) % B = f c := by
  induction K with
  | zero => omega
  | succ K ih =>
    simp only [polyEval]
    have hpow_pos : 0 < B ^ c := Nat.pow_pos hB
    by_cases hlt : c < K
    · have hsub : K = c + ((K - c - 1) + 1) := by omega
      have hpow_split : B ^ K = (B ^ (K - c - 1) * B) * B ^ c := by
        conv => lhs; rw [hsub]
        rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (B ^ c)]
      rw [hpow_split, ← Nat.mul_assoc]
      rw [Nat.add_mul_div_right _ _ hpow_pos]
      have hmul : f K * (B ^ (K - c - 1) * B) = (f K * B ^ (K - c - 1)) * B := by
        rw [Nat.mul_assoc]
      rw [hmul, Nat.add_mul_mod_self_right]
      exact ih (fun i hi => hf i (by omega)) hlt
    · have heq : c = K := by omega
      subst heq
      have hlo : polyEval B c f < B ^ c := polyEval_lt B c f (fun i hi => hf i (by omega))
      rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo, Nat.zero_add]
      exact Nat.mod_eq_of_lt (hf c (by omega))

def packBase (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | K + 1, mask => packBase B K mask + (if bitAt mask K then B ^ K else 0)

theorem packBase_eq_polyEval (B K mask : Nat) :
    packBase B K mask = polyEval B K (fun c => if bitAt mask c then 1 else 0) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [packBase, polyEval, ih]
    cases bitAt mask K <;> simp

def packTerms (B K : Nat) (terms : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  terms.map (fun t => (t.1, t.2.1, packBase B K t.2.2))

def sumPacked (aIdx bIdx : Nat) (pterms : List (Nat × Nat × Nat)) : Nat :=
  pterms.foldl (fun acc t => if bitAt t.1 aIdx && bitAt t.2.1 bIdx then acc + t.2.2 else acc) 0

theorem sumPacked_cons (aIdx bIdx : Nat) (t : Nat × Nat × Nat) (ps : List (Nat × Nat × Nat)) :
    sumPacked aIdx bIdx (t :: ps) =
      (if bitAt t.1 aIdx && bitAt t.2.1 bIdx then t.2.2 else 0) + sumPacked aIdx bIdx ps := by
  unfold sumPacked
  have hfn : (fun acc (x : Nat × Nat × Nat) =>
        if bitAt x.1 aIdx && bitAt x.2.1 bIdx then acc + x.2.2 else acc) =
      (fun acc (x : Nat × Nat × Nat) =>
        acc + (if bitAt x.1 aIdx && bitAt x.2.1 bIdx then x.2.2 else 0)) := by
    funext acc x
    cases (bitAt x.1 aIdx && bitAt x.2.1 bIdx) <;> simp
  rw [hfn]
  simp only [List.foldl]
  rw [foldl_nat_shift]
  cases (bitAt t.1 aIdx && bitAt t.2.1 bIdx) <;> simp

theorem sumPacked_eq_polyEval (B K aIdx bIdx : Nat) (terms : List (Nat × Nat × Nat)) :
    sumPacked aIdx bIdx (packTerms B K terms) =
      polyEval B K (fun c => countIdx aIdx bIdx c terms) := by
  induction terms with
  | nil =>
    simp [sumPacked, packTerms, countIdx, polyEval_zero]
  | cons t ts ih =>
    have hpack : packTerms B K (t :: ts) = (t.1, t.2.1, packBase B K t.2.2) :: packTerms B K ts := rfl
    rw [hpack, sumPacked_cons, ih]
    have hcnt : ∀ c, countIdx aIdx bIdx c (t :: ts) =
        (if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 c then 1 else 0) +
        countIdx aIdx bIdx c ts := by
      intro c
      simp only [countIdx, List.foldl]
      have hfn : (fun acc (x : Nat × Nat × Nat) =>
            if bitAt x.1 aIdx && bitAt x.2.1 bIdx && bitAt x.2.2 c then acc + 1 else acc) =
          (fun acc (x : Nat × Nat × Nat) =>
            acc + (if bitAt x.1 aIdx && bitAt x.2.1 bIdx && bitAt x.2.2 c then 1 else 0)) := by
        funext acc x
        cases (bitAt x.1 aIdx && bitAt x.2.1 bIdx && bitAt x.2.2 c) <;> simp
      rw [hfn, foldl_nat_shift]
    have hpoly_eq : polyEval B K (fun c => countIdx aIdx bIdx c (t :: ts)) =
        polyEval B K (fun c =>
          (if bitAt t.1 aIdx && bitAt t.2.1 bIdx && bitAt t.2.2 c then 1 else 0) +
          countIdx aIdx bIdx c ts) := by
      congr 1; funext c; exact hcnt c
    rw [hpoly_eq, ← polyEval_add]
    congr 1
    cases hab : (bitAt t.1 aIdx && bitAt t.2.1 bIdx)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, polyEval_zero]
    · simp only [↓reduceIte, Bool.true_and, packBase_eq_polyEval]

def checkMatMulF2 (m n p : Nat) (terms : List (Nat × Nat × Nat)) : Bool :=
  decide (terms.length < 64) &&
  let K := m * p
  let pterms := packTerms 64 K terms
  allBelow m fun i =>
  allBelow n fun j =>
  allBelow n fun k =>
  allBelow p fun l =>
    let S := sumPacked (i * n + j) (k * p + l) pterms
    allBelow m fun q =>
    allBelow p fun s =>
      let c := q * p + s
      decide (decide (((S / (64 ^ c)) % 64) % 2 = 1) = decide (q = i ∧ j = k ∧ s = l))

theorem checkMatMulF2_sound (m n p : Nat) (terms : List (Nat × Nat × Nat))
    (h : checkMatMulF2 m n p terms = true) :
    IsMatMulSchemeF2 m n p terms := by
  unfold checkMatMulF2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlen, hall⟩
  intro i j k l q s hi hj hk hl hq hs
  have h1 := (allBelow_true_iff m _).mp hall i hi
  have h2 := (allBelow_true_iff n _).mp h1 j hj
  have h3 := (allBelow_true_iff n _).mp h2 k hk
  have h4 := (allBelow_true_iff p _).mp h3 l hl
  have h5 := (allBelow_true_iff m _).mp h4 q hq
  have h6 := (allBelow_true_iff p _).mp h5 s hs
  have heq := of_decide_eq_true h6
  have hc_lt : q * p + s < m * p := by
    have hq1 : q + 1 ≤ m := by omega
    have hmul : (q + 1) * p ≤ m * p := Nat.mul_le_mul_right p hq1
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hcnt_lt : ∀ c, c < m * p → countIdx (i * n + j) (k * p + l) c terms < 64 := by
    intro c _
    have hle := countIdx_le_length (i * n + j) (k * p + l) c terms
    omega
  have hdig :
      (sumPacked (i * n + j) (k * p + l) (packTerms 64 (m * p) terms) / (64 ^ (q * p + s))) % 64 =
      countIdx (i * n + j) (k * p + l) (q * p + s) terms := by
    rw [sumPacked_eq_polyEval 64 (m * p) (i * n + j) (k * p + l) terms]
    exact polyEval_digit 64 (m * p) (q * p + s)
      (fun c => countIdx (i * n + j) (k * p + l) c terms) (by omega) hcnt_lt hc_lt
  rw [← countIdx_mod2_eq_matMulEntryF2 n p terms i j k l q s, ← hdig, heq]


-- =========================================================================
-- PART 3: KERNEL-CHECKED BILINEAR SCHEMES (Z AND F_2)
-- =========================================================================

def strassen_2x2x2_terms : List (List Int × List Int × List Int) := [
  ([1, 0, 0, 1], [1, 0, 0, 1], [1, 0, 0, 1]),
  ([0, 0, 1, 1], [1, 0, 0, 0], [0, 0, 1, -1]),
  ([1, 0, 0, 0], [0, 1, 0, -1], [0, 1, 0, 1]),
  ([0, 0, 0, 1], [-1, 0, 1, 0], [1, 0, 1, 0]),
  ([1, 1, 0, 0], [0, 0, 0, 1], [-1, 1, 0, 0]),
  ([-1, 0, 1, 0], [1, 1, 0, 0], [0, 0, 0, 1]),
  ([0, 1, 0, -1], [0, 0, 1, 1], [1, 0, 0, 0])
]

theorem strassen_2x2x2_rank : strassen_2x2x2_terms.length = 7 := rfl

theorem strassen_2x2x2_verified : IsMatMulSchemeZ 2 2 2 strassen_2x2x2_terms :=
  checkMatMulZ_sound 2 2 2 strassen_2x2x2_terms (by decide)

def laderman_3x3x3_terms : List (List Int × List Int × List Int) := [
  ([1, 1, 1, -1, -1, 0, 0, -1, -1], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0]),
  ([1, 0, 0, -1, 0, 0, 0, 0, 0], [0, -1, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0]),
  ([0, 0, 0, 0, 1, 0, 0, 0, 0], [-1, 1, 0, 1, -1, -1, -1, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0]),
  ([-1, 0, 0, 1, 1, 0, 0, 0, 0], [1, -1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 1, 1, 0, 0, 0, 0]),
  ([0, 0, 0, 1, 1, 0, 0, 0, 0], [-1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0]),
  ([1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 1]),
  ([-1, 0, 0, 0, 0, 0, 1, 1, 0], [1, 0, -1, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 1]),
  ([-1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1]),
  ([0, 0, 0, 0, 0, 0, 1, 1, 0], [-1, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1]),
  ([1, 1, 1, 0, -1, -1, -1, -1, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]),
  ([0, 0, 0, 0, 0, 0, 0, 1, 0], [-1, 0, 1, 1, -1, -1, -1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0]),
  ([0, 0, -1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 1, 0, 1, -1, 0], [0, 1, 0, 0, 0, 0, 1, 1, 0]),
  ([0, 0, 1, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 1, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 1, 1, 0]),
  ([0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [1, 1, 1, 1, 0, 1, 1, 1, 0]),
  ([0, 0, 0, 0, 0, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, -1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0]),
  ([0, 0, -1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, -1], [0, 0, 1, 1, 0, 1, 0, 0, 0]),
  ([0, 0, 1, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, -1], [0, 0, 0, 1, 0, 1, 0, 0, 0]),
  ([0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0, 1], [0, 0, 1, 0, 0, 1, 0, 0, 0]),
  ([0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0]),
  ([0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0]),
  ([0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0]),
  ([0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0]),
  ([0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1])
]

theorem laderman_3x3x3_rank : laderman_3x3x3_terms.length = 23 := rfl

theorem laderman_3x3x3_verified : IsMatMulSchemeZ 3 3 3 laderman_3x3x3_terms :=
  checkMatMulZ_sound 3 3 3 laderman_3x3x3_terms (by decide)

def flipgraph_2x4x4_r26_terms : List (Nat × Nat × Nat) := [
  (10, 40970, 221),
  (17, 17476, 4),
  (26, 42058, 212),
  (204, 9362, 10),
  (144, 42002, 255),
  (153, 42002, 95),
  (6, 1024, 7),
  (249, 42144, 82),
  (153, 57568, 80),
  (8, 45067, 1),
  (128, 31170, 16),
  (25, 57435, 84),
  (170, 208, 208),
  (11, 42010, 9),
  (192, 2448, 170),
  (244, 3760, 178),
  (16, 85, 68),
  (4, 1280, 187),
  (255, 176, 2),
  (68, 8738, 176),
  (202, 1168, 218),
  (240, 43680, 34),
  (196, 10642, 186),
  (9, 9, 85),
  (176, 3808, 144),
  (96, 42032, 112)
]

theorem flipgraph_2x4x4_r26_rank : flipgraph_2x4x4_r26_terms.length = 26 := rfl

theorem flipgraph_2x4x4_r26_verified : IsMatMulSchemeF2 2 4 4 flipgraph_2x4x4_r26_terms :=
  checkMatMulF2_sound 2 4 4 flipgraph_2x4x4_r26_terms (by decide)

def flipgraph_3x3x4_r29_terms : List (Nat × Nat × Nat) := [
  (384, 204, 1168),
  (89, 15, 128),
  (455, 12, 1280),
  (66, 180, 3329),
  (65, 15, 129),
  (130, 60, 3328),
  (2, 3908, 3342),
  (63, 6, 80),
  (16, 153, 992),
  (258, 4044, 3337),
  (64, 187, 753),
  (24, 5, 144),
  (6, 3840, 212),
  (72, 2, 240),
  (32, 512, 163),
  (80, 185, 1008),
  (144, 1516, 768),
  (192, 188, 3072),
  (256, 1996, 2569),
  (400, 1484, 912),
  (36, 1632, 3),
  (263, 2828, 1289),
  (432, 1280, 144),
  (54, 102, 208),
  (39, 2822, 83),
  (260, 780, 9),
  (38, 3942, 211),
  (3, 2820, 15),
  (7, 2816, 1365)
]

theorem flipgraph_3x3x4_r29_rank : flipgraph_3x3x4_r29_terms.length = 29 := rfl

theorem flipgraph_3x3x4_r29_verified : IsMatMulSchemeF2 3 3 4 flipgraph_3x3x4_r29_terms :=
  checkMatMulF2_sound 3 3 4 flipgraph_3x3x4_r29_terms (by decide)

def flipgraph_3x4x4_r39_terms : List (Nat × Nat × Nat) := [
  (2030, 34952, 3328),
  (51, 38153, 1913),
  (828, 52416, 119),
  (51, 42506, 13),
  (3310, 35720, 3568),
  (238, 1536, 3536),
  (2734, 48003, 3583),
  (2816, 11, 1536),
  (512, 48048, 512),
  (819, 9, 1911),
  (63, 49164, 4),
  (153, 4352, 15),
  (830, 52425, 1143),
  (14, 21859, 34),
  (153, 819, 2),
  (187, 12339, 96),
  (942, 34944, 3328),
  (1632, 32904, 128),
  (174, 13059, 3549),
  (149, 25907, 98),
  (62, 21765, 1092),
  (1536, 47883, 2176),
  (3310, 40089, 880),
  (3822, 39321, 768),
  (14, 21840, 17),
  (3276, 4113, 112),
  (238, 1280, 3808),
  (46, 24678, 64),
  (3123, 46859, 1904),
  (2720, 54539, 255),
  (2732, 6536, 127),
  (2622, 21771, 1279),
  (3072, 45067, 4080),
  (11, 21760, 102),
  (158, 21763, 221),
  (12, 50521, 115),
  (318, 52423, 1024),
  (6, 39168, 8),
  (2611, 8715, 1919)
]

theorem flipgraph_3x4x4_r39_rank : flipgraph_3x4x4_r39_terms.length = 39 := rfl

theorem flipgraph_3x4x4_r39_verified : IsMatMulSchemeF2 3 4 4 flipgraph_3x4x4_r39_terms :=
  checkMatMulF2_sound 3 4 4 flipgraph_3x4x4_r39_terms (by decide)

def flipgraph_4x4x4_r47_terms : List (Nat × Nat × Nat) := [
  (40969, 10920, 41474),
  (41003, 8306, 3264),
  (41195, 8242, 16066),
  (12, 4097, 1285),
  (3003, 54748, 19632),
  (2599, 5121, 3492),
  (3822, 6416, 41483),
  (9, 6552, 41486),
  (139, 32984, 2244),
  (20199, 8736, 40960),
  (1771, 1280, 768),
  (24811, 8226, 12288),
  (2618, 10975, 2208),
  (56299, 9506, 2992),
  (53472, 10786, 15280),
  (56107, 9507, 18864),
  (32779, 32904, 15115),
  (49152, 8483, 20480),
  (3276, 5392, 1280),
  (40960, 10904, 28354),
  (55271, 9504, 512),
  (32768, 37272, 63243),
  (144, 10972, 19680),
  (48, 10962, 2176),
  (3, 32776, 2056),
  (819, 54736, 2048),
  (2603, 20485, 1028),
  (13, 6401, 2209),
  (3811, 2048, 2059),
  (12288, 10792, 32768),
  (2723, 24024, 2052),
  (11, 32920, 15303),
  (224, 10802, 15250),
  (36583, 4368, 42763),
  (6955, 9511, 16384),
  (35771, 54744, 19456),
  (2791, 9986, 2720),
  (128, 50396, 2292),
  (2875, 54749, 2224),
  (57070, 10784, 41472),
  (53248, 10787, 6576),
  (41191, 8194, 514),
  (192, 9266, 1360),
  (237, 10754, 2210),
  (33323, 21840, 3072),
  (2730, 6620, 2212),
  (41104, 10968, 19648)
]

theorem flipgraph_4x4x4_r47_rank : flipgraph_4x4x4_r47_terms.length = 47 := rfl

theorem flipgraph_4x4x4_r47_verified : IsMatMulSchemeF2 4 4 4 flipgraph_4x4x4_r47_terms :=
  checkMatMulF2_sound 4 4 4 flipgraph_4x4x4_r47_terms (by decide)


end FrontierMath.BilinearMatMul
