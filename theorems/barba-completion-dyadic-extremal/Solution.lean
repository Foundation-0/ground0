/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import BarbaDyadic.Defs
import BarbaDyadic.Bridge

@[expose] public section

/-!
# Solution: Barba Completion, Rigidity, and the Dyadic Extremal Law M(2^t) = 2^t

Imports the proof-free public definitions in `BarbaDyadic.Defs` together with the constructive
zero-axiom bridge module `BarbaDyadic.Bridge` to discharge all seventeen target theorems declared
in `Challenge.lean` with zero `sorry`, zero external dependencies, and zero axioms (`[]`).
-/

namespace BarbaDyadic

/-- **Theorem 1 (Universal Upper Bound):** In every dimension `n ≥ 8` divisible by `4`,
    every packed sign frame has at most `n + 1` rows. -/
theorem upper {n m : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    (h : Realizes n m) : m ≤ n + 1 :=
  BarbaDyadicBridge.upper_proof hn hd h

/-- **Theorem 2 (Canonical Barba Completion):** Every extremal `(n + 1) × n` packed frame
    (`n ≥ 8`, `4 ∣ n`) completes to an `(n + 1) × (n + 1)` Barba matrix via row switches
    `rowSwitch` and extra column `rowParity`. -/
theorem completion {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    IsBarbaMatrix n (fun i j => rowSwitch (n + 1) n X i * X i j) (rowParity n X) :=
  BarbaDyadicBridge.completion_proof hn hd hX

/-- **Theorem 3 (Parity, Column-Gram, and Score Rigidity):** For every extremal `(n + 1) × n`
    packed frame (`n ≥ 8`, `4 ∣ n`): `r² = 2 n + 1`, `Xᵀ X = n I + v vᵀ`, and
    `s_i² = 2 (n + 1) - 2 p_i r` for every `i < n + 1`. -/
theorem rigidity {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X) :
    rowParitySum (n + 1) n X * rowParitySum (n + 1) n X = 2 * Int.ofNat n + 1 ∧
    (∀ j, j < n → ∀ l, l < n →
      dotRange (n + 1) (fun i => X i j) (fun i => X i l) =
        (if j = l then Int.ofNat n else 0) +
          colParity (n + 1) X j * colParity (n + 1) X l) ∧
    (∀ i, i < n + 1 →
      rowScore (n + 1) n X i * rowScore (n + 1) n X i =
        2 * (Int.ofNat n + 1) - 2 * (rowParity n X i * rowParitySum (n + 1) n X)) :=
  BarbaDyadicBridge.rigidity_proof hn hd hX

/-- **Theorem 4 (Exact Uniqueness of Completion):** For every extremal `(n + 1) × n` packed
    frame (`n ≥ 8`, `4 ∣ n`), row switches `u` and an extra column `e` complete `X` to a Barba
    matrix if and only if `(u, e) = (s₁ · rowSwitch, s₂ · rowParity)` on `{0, …, n}` for two
    independent global signs `s₁, s₂ ∈ {-1, +1}`. -/
theorem unique_completion {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    {X : Nat → Nat → Int} (hX : IsPackedFrame (n + 1) n X)
    (u e : Nat → Int) (hu : ∀ i, i < n + 1 → Sign (u i)) :
    IsBarbaMatrix n (fun i j => u i * X i j) e ↔
      ∃ s₁ s₂ : Int, Sign s₁ ∧ Sign s₂ ∧
        (∀ i, i < n + 1 → u i = s₁ * rowSwitch (n + 1) n X i) ∧
        (∀ i, i < n + 1 → e i = s₂ * rowParity n X i) :=
  BarbaDyadicBridge.unique_completion_proof hn hd hX u e hu

/-- **Theorem 5 (Necessary Odd-Square Condition):** Existence of an `(n + 1) × n` packed frame
    (`n ≥ 8`, `4 ∣ n`) forces `2 n + 1` to be a square, equivalently `n = 2 q (q + 1)`. -/
theorem necessary_square {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    (h : Realizes n (n + 1)) :
    (∃ r : Int, r * r = 2 * Int.ofNat n + 1) ∧ (∃ q : Nat, n = 2 * q * (q + 1)) :=
  BarbaDyadicBridge.necessary_square_proof hn hd h

/-- **Theorem 6 (Extremal Barba Equivalence):** For `n ≥ 8` divisible by `4`,
    `M(n) = n + 1` if and only if a Barba matrix of order `n + 1` exists. -/
theorem sharp_iff_barba {n : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k) :
    Sharp n (n + 1) ↔ HasBarba n :=
  BarbaDyadicBridge.sharp_iff_barba_proof hn hd

/-- **Theorem 7 (Non-Square Drop):** Whenever `n ≥ 8`, `4 ∣ n`, and `2 n + 1` is not a square,
    every packed sign frame in dimension `n` has at most `n` rows. -/
theorem nonsquare_upper {n m : Nat} (hn : 8 ≤ n) (hd : ∃ k : Nat, n = 4 * k)
    (hns : ∀ r : Int, r * r ≠ 2 * Int.ofNat n + 1) (h : Realizes n m) : m ≤ n :=
  BarbaDyadicBridge.nonsquare_upper_proof hn hd hns h

/-- **Theorem 8 (Dyadic Odd-Square Obstruction):** For every `t ≥ 3`, `2 · 2^t + 1` is not
    an integer square. -/
theorem dyadic_nonsquare {t : Nat} (ht : 3 ≤ t) (r : Int) :
    r * r ≠ 2 * Int.ofNat (2 ^ t) + 1 :=
  BarbaDyadicBridge.dyadic_nonsquare_proof ht r

/-- **Theorem 9 (Dyadic Extremal Law):** For every `t ≥ 3`, the exact maximum number of rows
    of a packed sign frame in dimension `2^t` is `M(2^t) = 2^t`. -/
theorem sharp_dyadic {t : Nat} (ht : 3 ≤ t) : Sharp (2 ^ t) (2 ^ t) :=
  BarbaDyadicBridge.sharp_dyadic_proof ht

/-- **Theorem 10 (Sharpness of `n ≥ 8` and `t ≥ 3`):** At `n = 4 = 2²`, the exact extremal
    size is `M(4) = 8`, violating both `M(n) ≤ n + 1` and `M(2^t) = 2^t`. -/
theorem sharp_four : Sharp 4 8 :=
  BarbaDyadicBridge.sharp_four_proof

/-- **Theorem 11 (Boundary Completion Obstruction at `n = 4`):** `boundaryMatrix` is a `5 × 4`
    packed sign frame admitting no Barba completion under any row switching, even though a Barba
    matrix of order `5` exists (`HasBarba 4`). -/
theorem boundary_obstruction :
    IsPackedFrame 5 4 boundaryMatrix ∧
    (∀ s e : Nat → Int, (∀ i, i < 5 → Sign (s i)) →
      ¬ IsBarbaMatrix 4 (fun i j => s i * boundaryMatrix i j) e) ∧
    HasBarba 4 :=
  BarbaDyadicBridge.boundary_obstruction_proof

/-- **Theorem 12 (Conference-Matrix / Affine-Plane Realization):** Any order-`(q + 1)` conference
    matrix `C`, `(q + 1) × q` truncated core `W`, and affine-plane parallel-class labelling `L`
    produce a `(2 q (q + 1) + 1) × 2 q (q + 1)` packed sign frame, sharp for all `q ≥ 2`. -/
theorem design_realizes (q : Nat) (C W : Nat → Nat → Int) (L : Nat → Nat → Nat → Nat)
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
      (2 ≤ q → Sharp (2 * q * (q + 1)) (2 * q * (q + 1) + 1)) :=
  BarbaDyadicBridge.design_realizes_proof q C W L
    hc_sign hc_diag hc_orth hw_sign hw_gram hw_sum hl_val hl_one

/-- **Theorem 13 (Certified Witness `n = 12`, `q = 2`):** `M(12) = 13`. -/
theorem sharp_12 : Sharp 12 13 := BarbaDyadicBridge.sharp_12_proof

/-- **Theorem 14 (Certified Witness `n = 24`, `q = 3`):** `M(24) = 25`. -/
theorem sharp_24 : Sharp 24 25 := BarbaDyadicBridge.sharp_24_proof

/-- **Theorem 15 (Certified Witness `n = 112`, `q = 7`):** `M(112) = 113`. -/
theorem sharp_112 : Sharp 112 113 := BarbaDyadicBridge.sharp_112_proof

/-- **Theorem 16 (Certified Witness `n = 264`, `q = 11`):** `M(264) = 265`. -/
theorem sharp_264 : Sharp 264 265 := BarbaDyadicBridge.sharp_264_proof

/-- **Theorem 17 (Certified Witness `n = 760`, `q = 19`):** `M(760) = 761`. -/
theorem sharp_760 : Sharp 760 761 := BarbaDyadicBridge.sharp_760_proof

end BarbaDyadic

end
