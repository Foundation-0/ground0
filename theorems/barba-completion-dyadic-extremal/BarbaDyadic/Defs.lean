/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# Barba Completion, Rigidity, and the Dyadic Extremal Law M(2^t) = 2^t

Pure Lean 4 (`Init` only; zero external dependencies, zero axioms) specification of:
(1) the universal upper bound `M(n) ≤ n + 1` for `n ≥ 8`, `4 ∣ n`;
(2) canonical row-switching completion to an `(n + 1) × (n + 1)` Barba matrix, parity-imbalance
    rigidity `r² = 2 n + 1`, column-Gram rigidity `Xᵀ X = n I + v vᵀ`, row-score squares, and
    exact `↔` uniqueness up to two independent global signs;
(3) the necessary odd-square obstruction `2 n + 1 = r²` (`n = 2 q (q + 1)`), the extremal
    equivalence `M(n) = n + 1 ↔ HasBarba n`, the non-square drop `M(n) ≤ n`, and the dyadic
    extremal law `M(2^t) = 2^t` for all `t ≥ 3`;
(4) sharpness of `n ≥ 8` and `t ≥ 3` at `n = 4` (`M(4) = 8` and a non-completable `5 × 4`
    packed frame despite `HasBarba 4`); and
(5) the conference-matrix / affine-plane realization family at `n = 2 q (q + 1)` together with
    certified extremal witnesses at `n ∈ {12, 24, 112, 264, 760}`.
-/

namespace BarbaDyadic

/-- Sum `f 0 + f 1 + ⋯ + f (n - 1)` of an integer sequence over `{0, …, n - 1}`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Integer inner product `∑_{j < n} f j * g j`. -/
def dotRange (n : Nat) (f g : Nat → Int) : Int :=
  sumRange n (fun j => f j * g j)

/-- Product `f 0 * f 1 * ⋯ * f (n - 1)` over `{0, …, n - 1}`. -/
def prodRange : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodRange n f * f n

/-- Sign orientation: `+1` on nonnegative integers, `-1` on strictly negative integers. -/
def orientation : Int → Int
  | .ofNat _ => 1
  | .negSucc _ => -1

/-- Predicate asserting that an integer is a unit sign (`+1` or `-1`). -/
def Sign (z : Int) : Prop := z = 1 ∨ z = -1

/-- An `m × n` sign matrix with entries in `{-1, +1}` on `0 ≤ i < m, 0 ≤ j < n`. -/
def IsSignedMatrix (m n : Nat) (X : Nat → Nat → Int) : Prop :=
  ∀ i, i < m → ∀ j, j < n → Sign (X i j)

/-- An `m × n` packed sign frame: entries in `{-1, +1}` and inner products of distinct rows
    in `{-2, -1, 0, 1, 2}` (equivalently `⟨X i, X k⟩² ≤ 4` for `i ≠ k`). -/
def IsPackedFrame (m n : Nat) (X : Nat → Nat → Int) : Prop :=
  IsSignedMatrix m n X ∧
  ∀ i, i < m → ∀ k, k < m → i ≠ k → dotRange n (X i) (X k) * dotRange n (X i) (X k) ≤ 4

/-- Existence of an `m × n` packed sign frame in dimension `n`. -/
def Realizes (n m : Nat) : Prop :=
  ∃ X : Nat → Nat → Int, IsPackedFrame m n X

/-- Exact extremal size `M(n) = m`: `m` rows are realizable and every packed frame in
    dimension `n` has at most `m` rows. -/
def Sharp (n m : Nat) : Prop :=
  Realizes n m ∧ ∀ l, Realizes n l → l ≤ m

/-- An `(n + 1) × (n + 1)` Barba matrix `[Y | e]`: an `(n + 1) × n` sign matrix `Y` together with
    a distinguished sign column `e` whose distinct completed rows have pairwise inner product `1`. -/
def IsBarbaMatrix (n : Nat) (Y : Nat → Nat → Int) (e : Nat → Int) : Prop :=
  IsSignedMatrix (n + 1) n Y ∧
  (∀ i, i < n + 1 → Sign (e i)) ∧
  ∀ i, i < n + 1 → ∀ k, k < n + 1 → i ≠ k → dotRange n (Y i) (Y k) + e i * e k = 1

/-- Existence of a Barba matrix of order `n + 1`. -/
def HasBarba (n : Nat) : Prop :=
  ∃ (Y : Nat → Nat → Int) (e : Nat → Int), IsBarbaMatrix n Y e

/-- Row parity `p_i = ∏_{j < n} X_{i,j}` of row `i`. -/
def rowParity (n : Nat) (X : Nat → Nat → Int) (i : Nat) : Int :=
  prodRange n (X i)

/-- Column parity `v_j = ∏_{i < m} X_{i,j}` of column `j`. -/
def colParity (m : Nat) (X : Nat → Nat → Int) (j : Nat) : Int :=
  prodRange m (fun i => X i j)

/-- Row parity imbalance `r = ∑_{i < m} p_i`. -/
def rowParitySum (m n : Nat) (X : Nat → Nat → Int) : Int :=
  sumRange m (rowParity n X)

/-- Intrinsic row score `s_i = ∑_{j < n} v_j X_{i,j}` against the column parity vector. -/
def rowScore (m n : Nat) (X : Nat → Nat → Int) (i : Nat) : Int :=
  dotRange n (colParity m X) (X i)

/-- Intrinsic row switch `σ_i = orientation(s_i) ∈ {-1, +1}`. -/
def rowSwitch (m n : Nat) (X : Nat → Nat → Int) (i : Nat) : Int :=
  orientation (rowScore m n X i)

/-- Explicit `5 × 4` packed sign frame witnessing failure of Barba completion at `n = 4`. -/
def boundaryMatrix : Nat → Nat → Int
  | 1, 2 | 1, 3 | 2, 3 | 3, 1 | 4, 1 | 4, 3 => -1
  | _, _ => 1

end BarbaDyadic

end
