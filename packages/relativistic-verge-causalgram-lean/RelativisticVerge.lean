import CausalGramFrames
import CausalGramObstructions

/-!
Relativistic O⁺(1,d)-Invariant Minkowski Gram Lift, Discrete-Gradient Conservation,
and Signature-Indefiniteness Obstructions (Braiding Foundation-0/continuum × Verge-Phys).

All theorems are Pure `Init` (zero axioms, zero `[Div R]` uninterpreted division,
denominator-cleared integer/rational step equations in arbitrary spatial dimension `1 + d`).
-/
namespace CausalGram
open Arithmetic

/-! ### Section 1: Pure-Init Ring Cancellation & Polarization Identities -/

theorem add_sub_add_right (a b c : Int) : (a + c) - (b + c) = a - b := by
  rw [isub_eq, ineg_add, iadd_four_swap, iadd_neg_right, iadd_zero]
  rfl

theorem add_sub_add (p r u v : Int) : (p + r) - (u + v) = (p - u) + (r - v) := by
  rw [isub_eq, ineg_add, iadd_four_swap]
  rfl

theorem mul_zero_cancel {c z : Int} (hc : 0 < c) (h : c * z = 0) : z = 0 := by
  rcases sign_cases z with hz | hp | hn
  · exact hz
  · exact False.elim (pos_ne (pos_mul hc hp) h)
  · have hneg : c * (-z) = 0 := by
      rw [imul_neg, h]
      rfl
    exact False.elim (pos_ne (pos_mul hc hn) hneg)

theorem sq_diff_int (X x : Int) : X * X - x * x = (X - x) * (X + x) := by
  rw [isub_mul, imul_add, imul_add, imul_comm x X, iadd_comm (X * x) (x * x),
      add_sub_add_right]

theorem quartic_potential_diff (a b R r : Int) :
    (a * R + b * (R * R)) - (a * r + b * (r * r)) = (a + b * (R + r)) * (R - r) := by
  rw [add_sub_add, ← imul_sub a R r, ← imul_sub b (R * R) (r * r), sq_diff_int R r,
      imul_comm (R - r) (R + r), ← imul_assoc b (R + r) (R - r), ← iadd_mul]

theorem q_sq_diff (d : Nat) (U u : Event) :
    q d U - q d u = eta d (diff U u) (add U u) := by
  rw [eta_diff, eta_sym d U, eta_sym d u, eta_add, eta_add, eta_sym d u U,
      iadd_comm (eta d U u) (eta d u u), add_sub_add_right]
  rfl

theorem q_add (d : Nat) (U u : Event) :
    q d (add U u) = q d U + q d u + 2 * eta d U u := by
  unfold q
  rw [eta_add, eta_sym d U (add U u), eta_sym d u (add U u), eta_add, eta_add,
      eta_sym d u U, iadd_comm (eta d U u) (eta d u u), iadd_four_swap, ← itwo_mul]

theorem q_scale (d : Nat) (k : Int) (u : Event) :
    q d (scale k u) = (k * k) * q d u := by
  unfold q
  rw [eta_scale, eta_sym, eta_scale, imul_assoc]

/-! ### Section 2: Relativistic Lorentz-Force Casimir & Einstein Future-Cone Preservation -/

/-- Minkowski-skew operator (e.g. electromagnetic 2-form F^μ_ν): η(F u, u) = 0. -/
def MinkowskiSkew (d : Nat) (F : Event → Event) : Prop :=
  ∀ u, eta d (F u) u = 0

/-- General (1+d) electromagnetic Lorentz-force generator with electric vector `e`
    and spatially skew magnetic operator `mag`. -/
def emField (d : Nat) (e : Vec) (mag : Vec → Vec) (u : Event) : Event :=
  ⟨dot d e u.x, vecAdd (vecScale u.t e) (mag u.x)⟩

theorem emField_skew (d : Nat) (e : Vec) (mag : Vec → Vec)
    (hmag : ∀ x, dot d (mag x) x = 0) :
    MinkowskiSkew d (emField d e mag) := by
  intro u
  unfold emField eta
  rw [dot_add_left, dot_scale_left, hmag u.x, iadd_zero, imul_comm (dot d e u.x) u.t, isub_self]

/-- Concrete 3D spatial magnetic cross product x × B. -/
def cross3 (b x : Vec) : Vec :=
  fun i =>
    if Nat.beq i 0 then x 1 * b 2 - x 2 * b 1
    else if Nat.beq i 1 then x 2 * b 0 - x 0 * b 2
    else if Nat.beq i 2 then x 0 * b 1 - x 1 * b 0
    else 0

theorem cross3_skew (b x : Vec) : dot 3 (cross3 b x) x = 0 := by
  change ((0 + (x 1 * b 2 - x 2 * b 1) * x 0) + (x 2 * b 0 - x 0 * b 2) * x 1) +
      (x 0 * b 1 - x 1 * b 0) * x 2 = 0
  rw [izero_add, isub_mul, isub_mul, isub_mul]
  rw [imul_comm (x 1 * b 2) (x 0), ← imul_assoc (x 0) (x 1) (b 2)]
  rw [imul_comm (x 2 * b 1) (x 0), imul_comm (x 2) (b 1), ← imul_assoc (x 0) (b 1) (x 2)]
  rw [imul_comm (x 2 * b 0) (x 1), imul_comm (x 2) (b 0), ← imul_assoc (x 1) (b 0) (x 2)]
  rw [imul_comm (x 0 * b 2) (x 1), ← imul_assoc (x 1) (x 0) (b 2), imul_comm (x 1) (x 0)]
  rw [isub_eq (x 0 * x 1 * b 2), isub_eq (x 1 * b 0 * x 2), isub_eq (x 0 * b 1 * x 2)]
  rw [iadd_four_swap (x 0 * x 1 * b 2) (-(x 0 * b 1 * x 2)) (x 1 * b 0 * x 2) (-(x 0 * x 1 * b 2))]
  rw [iadd_comm (x 0 * x 1 * b 2) (x 1 * b 0 * x 2), iadd_assoc (x 1 * b 0 * x 2) (x 0 * x 1 * b 2)]
  rw [iadd_comm (-(x 0 * b 1 * x 2)) (-(x 0 * x 1 * b 2)), ← iadd_assoc (x 1 * b 0 * x 2)]
  rw [iadd_assoc (x 1 * b 0 * x 2) (x 0 * x 1 * b 2) (-(x 0 * x 1 * b 2) + -(x 0 * b 1 * x 2)),
      ← iadd_assoc (x 0 * x 1 * b 2) (-(x 0 * x 1 * b 2)) (-(x 0 * b 1 * x 2)),
      iadd_neg_right, izero_add]
  rw [iadd_comm (x 0 * b 1 * x 2) (-(x 1 * b 0 * x 2)),
      iadd_four_swap (x 1 * b 0 * x 2) (-(x 0 * b 1 * x 2)) (-(x 1 * b 0 * x 2)) (x 0 * b 1 * x 2),
      iadd_neg_right, iadd_neg_left, iadd_zero]

theorem emForce3_skew (e b : Vec) : MinkowskiSkew 3 (emField 3 e (cross3 b)) :=
  emField_skew 3 e (cross3 b) (cross3_skew b)

/-- Denominator-cleared implicit-midpoint relativistic Lorentz step `c (P' - P) = F (P' + P)`
    conserves the 4-momentum mass-shell Casimir `Q(P') = Q(P)` exactly in 1+d dimensions. -/
theorem lorentz_casimir_exact (d : Nat) {c : Int} {F : Event → Event}
    (hc : 0 < c) (hF : MinkowskiSkew d F) (P P' : Event)
    (hstep : scale c (diff P' P) = F (add P' P)) :
    q d P' = q d P := by
  apply isub_eq_zero_iff.mp
  apply mul_zero_cancel hc
  rw [q_sq_diff, ← eta_scale, hstep]
  exact hF (add P' P)

/-- Discrete relativistic Lorentz worldline step preserves both positive-energy orthochronous
    sheet `0 < P'.t` AND strict Einstein future causality `Future d (diff X' X)`. -/
theorem lorentz_worldline_future (d : Nat) {c tau : Int} {F : Event → Event}
    (hc : 0 < c) (htau : 0 < tau) (hF : MinkowskiSkew d F)
    (X X' P P' : Event)
    (hp_mass : 0 < q d P) (hp_orth : 0 < P.t)
    (h_sheet : 0 < 2 * eta d P P')
    (hstepP : scale c (diff P' P) = F (add P' P))
    (hstepX : scale c (diff X' X) = scale tau (add P' P)) :
    0 < P'.t ∧ Future d (diff X' X) := by
  have hq' : q d P' = q d P := lorentz_casimir_exact d hc hF P P' hstepP
  have hq'_nonneg : 0 ≤ q d P' := by
    rw [hq']
    exact nonneg_of_pos hp_mass
  have hp'_orth : 0 < P'.t := (cone_test hp_mass hp_orth hq'_nonneg).mp h_sheet
  have hq_sum_pos : 0 < q d (add P' P) := by
    rw [q_add, hq', eta_sym d P' P]
    exact pos_add (pos_add hp_mass (nonneg_of_pos hp_mass)) (nonneg_of_pos h_sheet)
  have hq_dx_scaled : (c * c) * q d (diff X' X) = (tau * tau) * q d (add P' P) := by
    rw [← q_scale, hstepX, q_scale]
  have hq_dx_pos : 0 < q d (diff X' X) := by
    apply pos_cancel (pos_mul hc hc)
    rw [hq_dx_scaled]
    exact pos_mul (pos_mul htau htau) hq_sum_pos
  have ht_dx_scaled : c * (diff X' X).t = tau * (P'.t + P.t) :=
    congrArg Event.t hstepX
  have ht_dx_pos : 0 < (diff X' X).t := by
    apply pos_cancel hc
    rw [ht_dx_scaled]
    exact pos_mul htau (pos_add hp'_orth (nonneg_of_pos hp_orth))
  exact ⟨hp'_orth, nonneg_of_pos hq_dx_pos, ht_dx_pos⟩

/-- End-to-end Relativistic Law-to-CausalGram Inversion Braid:
    A single discrete relativistic Lorentz worldline step supplies the calibrated causal arrow
    needed by `CausalGram.decode_correct` to invert an entire Minkowski interval table `D`. -/
theorem relativistic_step_decodes_table {ι : Type} {d : Nat} {X : ι → Event} {D : Table ι}
    {a b k : ι} {c tau : Int} {F : Event → Event} {P P' : Event}
    (observed : ∀ i j, D i j = intervals d X i j)
    (hc : 0 < c) (htau : 0 < tau) (hF : MinkowskiSkew d F)
    (hp_mass : 0 < q d P) (hp_orth : 0 < P.t) (h_sheet : 0 < 2 * eta d P P')
    (hstepP : scale c (diff P' P) = F (add P' P))
    (hstepX : scale c (diff (X b) (X a)) = scale tau (add P' P))
    (hg : D a k ≠ D b k) (i j : ι) :
    decode D a b k i j = true ↔ Future d (diff (X j) (X i)) := by
  have hab : Future d (diff (X b) (X a)) :=
    (lorentz_worldline_future d hc htau hF (X a) (X b) P P'
      hp_mass hp_orth h_sheet hstepP hstepX).2
  exact decode_correct observed hab hg i j

/-! ### Section 3: O⁺(1,d) Quartic Minkowski Gram-Lift Discrete-Gradient Theorems -/

def minkowskiGram (d : Nat) (X P : Event) : Int × Int × Int :=
  (q d X, eta d X P, q d P)

def gramDet (d : Nat) (X P : Event) : Int :=
  q d X * q d P - eta d X P * eta d X P

def covariantQuarticH (d : Nat) (a b : Int) (X P : Event) : Int :=
  q d P + (a * q d X + b * (q d X * q d X))

/-- O⁺(1,d) / Conformal invariance of the Minkowski phase-space Gram lift (k = 1 gives exact invariance). -/
theorem minkowskiGram_conformal {d e : Nat} {F : Event → Event} {k : Int}
    (h : Conformal d e F k) (X P : Event) :
    q e (F X) = k * q d X ∧ eta e (F X) (F P) = k * eta d X P ∧ q e (F P) = k * q d P :=
  ⟨h X X, h X P, h P P⟩

/-- Unit-scale Lorentz transformations (k = 1) preserve the covariant quartic Hamiltonian identically. -/
theorem covariantQuarticH_lorentz_invariant {d e : Nat} {F : Event → Event}
    (h : Conformal d e F 1) (a b : Int) (X P : Event) :
    covariantQuarticH e a b (F X) (F P) = covariantQuarticH d a b X P := by
  unfold covariantQuarticH q
  rw [h P P, h X X, ione_mul, ione_mul]

/-- Exact Covariant Quartic Discrete-Gradient Conservation Theorem in 1+d Minkowski Spacetime.
    Denominator-cleared rational timestep `tau / c` (`0 < c`) with zero `[Div R]` axioms. -/
theorem minkowski_quartic_hamiltonian_exact (d : Nat) {c : Int} (hc : 0 < c)
    (tau a b : Int) (X X' P P' : Event)
    (hx : scale c (diff X' X) = scale tau (add P' P))
    (hp : scale c (diff P' P) = scale (-(tau * (a + b * (q d X' + q d X)))) (add X' X)) :
    covariantQuarticH d a b X' P' = covariantQuarticH d a b X P := by
  apply isub_eq_zero_iff.mp
  apply mul_zero_cancel hc
  unfold covariantQuarticH
  rw [add_sub_add, imul_add, quartic_potential_diff, q_sq_diff d P' P, q_sq_diff d X' X]
  rw [← eta_scale d c (diff P' P), hp, eta_scale]
  rw [imul_comm c ((a + b * (q d X' + q d X)) * eta d (diff X' X) (add X' X)),
      imul_assoc (a + b * (q d X' + q d X)) (eta d (diff X' X) (add X' X)) c,
      imul_comm (eta d (diff X' X) (add X' X)) c,
      ← eta_scale d c (diff X' X), hx, eta_scale]
  rw [eta_sym d (add X' X) (add P' P), ineg_mul,
      imul_assoc tau (a + b * (q d X' + q d X)),
      imul_comm tau ((a + b * (q d X' + q d X)) * eta d (add P' P) (add X' X)),
      imul_assoc (a + b * (q d X' + q d X)) (eta d (add P' P) (add X' X)) tau,
      imul_comm (eta d (add P' P) (add X' X)) tau,
      iadd_neg_left]

/-- Universal 2-plane symplectic polarization identity over `Int`:
    2((U V' - X Y') - (u v - x y)) = ... used for ALL so(1,d) bivector generators M^{μν}. -/
theorem bivector_double_diff (T t X x E e P p : Int) :
    2 * ((T * P - X * E) - (t * p - x * e)) =
      ((T - t) * (P + p) + (T + t) * (P - p)) -
      ((X - x) * (E + e) + (X + x) * (E - e)) := by
  have pair (A a B b : Int) :
      (A - a) * (B + b) + (A + a) * (B - b) = 2 * (A * B - a * b) := by
    rw [isub_mul, iadd_mul, imul_add, imul_add, imul_sub, imul_sub]
    rw [isub_eq (A * B + A * b), ineg_add,
        iadd_four_swap (A * B) (A * b) (-(a * B)) (-(a * b))]
    rw [isub_eq (A * B) (A * b), isub_eq (a * B) (a * b),
        iadd_four_swap (A * B) (-(A * b)) (a * B) (-(a * b))]
    rw [iadd_four_swap (A * B + -(a * B)) (A * b + -(a * b))
          (A * B + a * B) (-(A * b) + -(a * b))]
    rw [iadd_four_swap (A * B) (-(a * B)) (A * B) (a * B),
        iadd_comm (-(a * B)) (a * B), iadd_neg_right, iadd_zero]
    rw [iadd_four_swap (A * b) (-(a * b)) (-(A * b)) (-(a * b)),
        iadd_neg_right, izero_add]
    rw [← itwo_mul (A * B), ← ineg_add, ← itwo_mul (a * b), ← imul_neg 2 (a * b),
        ← imul_add, ← isub_eq]
  rw [pair T t P p, pair X x E e, ← imul_sub, sub_sub]

/-- Universal 2-plane Noether conservation under denominator-cleared central/covariant midpoint flow. -/
theorem symplectic_plane_exact {c : Int} (hc : 0 < c) (tau kappa T t X x E e P p : Int)
    (hT : c * (T - t) = tau * (E + e))
    (hX : c * (X - x) = tau * (P + p))
    (hE : c * (E - e) = -(kappa * (T + t)))
    (hP : c * (P - p) = -(kappa * (X + x))) :
    T * P - X * E = t * p - x * e := by
  apply isub_eq_zero_iff.mp
  apply mul_zero_cancel (pos_mul hc pos_two)
  rw [imul_assoc, bivector_double_diff, imul_sub c, imul_add c, imul_add c]
  rw [← imul_assoc c (T - t), hT, imul_comm c ((T + t) * (P - p)),
      imul_assoc (T + t) (P - p) c, imul_comm (P - p) c, hP]
  rw [← imul_assoc c (X - x), hX, imul_comm c ((X + x) * (E - e)),
      imul_assoc (X + x) (E - e) c, imul_comm (E - e) c, hE]
  rw [imul_assoc tau (E + e) (P + p), imul_comm (E + e) (P + p), ← imul_assoc tau (P + p) (E + e)]
  rw [imul_neg (T + t), imul_neg (X + x),
      imul_comm (T + t) (kappa * (X + x)), imul_assoc kappa (X + x) (T + t),
      imul_comm (X + x) (kappa * (T + t)), imul_assoc kappa (T + t) (X + x),
      imul_comm (T + t) (X + x)]
  exact isub_self _

/-- Relativistic Lorentz Boost / Center-of-Energy Charge K_i = X⁰ Pⁱ - Xⁱ P⁰. -/
def boostCharge (i : Nat) (X P : Event) : Int :=
  X.t * P.x i - X.x i * P.t

/-- Spatial Angular-Momentum Bivector L_{ij} = Xⁱ Pʲ - Xʲ Pⁱ. -/
def angularCharge (i j : Nat) (X P : Event) : Int :=
  X.x i * P.x j - X.x j * P.x i

/-- Every Lorentz boost generator K_i in so(1,d) is conserved identically by the discrete step. -/
theorem minkowski_boost_charge_exact (d : Nat) {c : Int} (hc : 0 < c)
    (tau a b : Int) (i : Nat) (X X' P P' : Event)
    (hx : scale c (diff X' X) = scale tau (add P' P))
    (hp : scale c (diff P' P) = scale (-(tau * (a + b * (q d X' + q d X)))) (add X' X)) :
    boostCharge i X' P' = boostCharge i X P := by
  let kappa := tau * (a + b * (q d X' + q d X))
  have hT : c * (X'.t - X.t) = tau * (P'.t + P.t) := congrArg Event.t hx
  have hX : c * (X'.x i - X.x i) = tau * (P'.x i + P.x i) :=
    congrArg (fun u => u.x i) hx
  have hE : c * (P'.t - P.t) = -(kappa * (X'.t + X.t)) := by
    have h0 : c * (P'.t - P.t) = (-kappa) * (X'.t + X.t) := congrArg Event.t hp
    rw [h0, ineg_mul]
  have hP : c * (P'.x i - P.x i) = -(kappa * (X'.x i + X.x i)) := by
    have h0 : c * (P'.x i - P.x i) = (-kappa) * (X'.x i + X.x i) :=
      congrArg (fun u => u.x i) hp
    rw [h0, ineg_mul]
  exact symplectic_plane_exact hc tau kappa X'.t X.t (X'.x i) (X.x i) P'.t P.t (P'.x i) (P.x i)
    hT hX hE hP

/-- Every spatial angular-momentum generator L_{ij} in so(d) ⊂ so(1,d) is conserved identically. -/
theorem minkowski_angular_charge_exact (d : Nat) {c : Int} (hc : 0 < c)
    (tau a b : Int) (i j : Nat) (X X' P P' : Event)
    (hx : scale c (diff X' X) = scale tau (add P' P))
    (hp : scale c (diff P' P) = scale (-(tau * (a + b * (q d X' + q d X)))) (add X' X)) :
    angularCharge i j X' P' = angularCharge i j X P := by
  let kappa := tau * (a + b * (q d X' + q d X))
  have hXi : c * (X'.x i - X.x i) = tau * (P'.x i + P.x i) := congrArg (fun u => u.x i) hx
  have hXj : c * (X'.x j - X.x j) = tau * (P'.x j + P.x j) := congrArg (fun u => u.x j) hx
  have hPi : c * (P'.x i - P.x i) = -(kappa * (X'.x i + X.x i)) := by
    have h0 : c * (P'.x i - P.x i) = (-kappa) * (X'.x i + X.x i) := congrArg (fun u => u.x i) hp
    rw [h0, ineg_mul]
  have hPj : c * (P'.x j - P.x j) = -(kappa * (X'.x j + X.x j)) := by
    have h0 : c * (P'.x j - P.x j) = (-kappa) * (X'.x j + X.x j) := congrArg (fun u => u.x j) hp
    rw [h0, ineg_mul]
  exact symplectic_plane_exact hc tau kappa (X'.x i) (X.x i) (X'.x j) (X.x j)
    (P'.x i) (P.x i) (P'.x j) (P.x j) hXi hXj hPi hPj

/-! ### Section 4: Signature-Indefiniteness Obstructions Where Euclidean Positivity Breaks -/

/-- Obstruction 1 (Light-Cone Stiffness Unidentifiability):
    In signature (1, d) with d ≥ 1, every nonzero null ray `ray k` (`k ≠ 0`) has `ray k ≠ origin`
    yet `q 1 (ray k) = 0`, collapsing Verge-Phys's radial Gram potential `a Q(X) + b Q(X)²`
    to `0` for ALL stiffness pairs `(a, b)`! -/
theorem obstruction_null_stiffness_blind {k : Int} (hk : k ≠ 0) (a b : Int) :
    (ray k).t ≠ 0 ∧ q 1 (ray k) = 0 ∧
      covariantQuarticH 1 a b (ray k) origin = 0 := by
  have hq : q 1 (ray k) = 0 := by
    change k * k - (0 + k * k) = 0
    rw [izero_add, isub_self]
  have hp0 : q 1 origin = 0 := eta_origin 1 origin
  refine ⟨hk, hq, ?_⟩
  unfold covariantQuarticH
  rw [hp0, hq, imul_zero, imul_zero, imul_zero, iadd_zero, iadd_zero]

/-- Obstruction 2 (Minkowski Gram Determinant Sign Reversal):
    In Euclidean signature, Cauchy-Schwarz guarantees `det G = r u - s² ≥ 0` everywhere
    (assumed by Verge-Phys `infer.py` line 138 `sqrt(max(0, r*u - s*s))`).
    In Minkowski signature (1, 1), for every massive rest-frame momentum `P = (m, 0)` (`m ≠ 0`)
    and nonzero spatial displacement `X = (0, x₀)` (`x₀ ≠ 0`), `gramDet 1 X P = -(m² x₀²) < 0`! -/
theorem obstruction_gram_det_negative {x0 m : Int} (hx : x0 ≠ 0) (hm : m ≠ 0) :
    0 < -(gramDet 1 ⟨0, fun _ => x0⟩ ⟨m, fun _ => 0⟩) := by
  have hdet : gramDet 1 ⟨0, fun _ => x0⟩ ⟨m, fun _ => 0⟩ = -((x0 * x0) * (m * m)) := by
    change (0 * 0 - (0 + x0 * x0)) * (m * m - (0 + 0 * 0)) -
      (0 * m - (0 + x0 * 0)) * (0 * m - (0 + x0 * 0)) = -((x0 * x0) * (m * m))
    rw [imul_zero, imul_zero, izero_mul, izero_add, iadd_zero, isub_self, imul_zero,
        isub_eq 0 (x0 * x0), izero_add, isub_eq (m * m) 0,
        show -(0 : Int) = 0 from rfl, iadd_zero, ineg_mul, isub_eq _ 0,
        show -(0 : Int) = 0 from rfl, iadd_zero]
  rw [hdet, ineg_neg]
  exact pos_mul (pos_sq hx) (pos_sq hm)

/-- Obstruction 3 (Loss of Coercive Lyapunov Compactness on Null Rays):
    Even with strictly positive stiffness `0 < a` and `0 < b`, arbitrarily large spacetime
    excursions `|(ray k).t| = k` lie on the zero-energy shell `covariantQuarticH 1 a b (ray k) origin = 0`,
    falsifying Euclidean coercive boundedness `V(X, P) = 0 → X = 0`. -/
theorem obstruction_noncoercive_zero_shell {a b k : Int}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    0 < a + b ∧ k ≤ (ray k).t ∧ covariantQuarticH 1 a b (ray k) origin = 0 := by
  have hab : 0 < a + b := pos_add ha (nonneg_of_pos hb)
  have hblind := obstruction_null_stiffness_blind (pos_ne hk) a b
  exact ⟨hab, ile_refl_af k, hblind.2.2⟩

end CausalGram
