-- SPDX-License-Identifier: Apache-2.0
import LorentzSchwarzschildRelativityCore

/-!
# Integral chains, weighted Hodge energy and finite surfaces

A chain is an allocation of signed multiplicities. Equal chains can have
different lists, so we compare them against arbitrary integer cochains.
In particular we can test a single coordinate. An oriented face [a,b,c]
has boundary [a,b] + [b,c] - [a,c]. The meshes below store increasing
vertices and put the orientation sign in the multiplicity.
-/

namespace ExactCert6.Hodge
open Finite PExpr

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

abbrev Edge := Nat × Nat
abbrev Face := Nat × Nat × Nat
abbrev Chain (I : Type) := List (I × Int)
abbrev Form (I : Type) := I → Int

variable {I J K : Type}

def pair (c : Chain I) (f : Form I) := total c fun t => t.2 * f t.1

def Equivalent (c b : Chain I) := ∀ f, pair c f = pair b f

def scale (k : Int) (c : Chain I) : Chain I := c.map fun t => (t.1, k*t.2)

def loads (xs : List I) (f : Form I) : Chain I := xs.map fun i => (i,f i)

def All (p : I → Prop) : List I → Prop
  | [] => True
  | x :: xs => p x ∧ All p xs

def OnChain (p : I → Prop) (c : Chain I) := All (fun t => p t.1) c

theorem pair_join (a b : Chain I) (f : Form I) :
    pair (a ++ b) f = pair a f + pair b f := by
  induction a with
  | nil => exact (izero_add _).symm
  | cons t a ih => exact (congrArg (t.2*f t.1 + ·) ih).trans (iadd_assoc _ _ _).symm

theorem pair_scale (k : Int) (c : Chain I) (f : Form I) :
    pair (scale k c) f = k * pair c f := by
  induction c with
  | nil => exact (imul_zero _).symm
  | cons t c ih =>
    change k*t.2*f t.1 + pair (scale k c) f = k * (t.2*f t.1 + pair c f)
    rw [ih, imul_assoc, imul_add]

theorem pair_loads (xs : List I) (f g : Form I) :
    pair (loads xs f) g = dot xs f g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg (f i*g i + ·) ih

theorem pair_agree {c : Chain I} {f g : Form I} (h : OnChain (fun i => f i = g i) c) :
    pair c f = pair c g := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    change t.2*f t.1 + pair c f = t.2*g t.1 + pair c g
    rw [h.1, ih h.2]

theorem pair_vanish {c : Chain I} {f : Form I} (h : OnChain (fun i => f i = 0) c) :
    pair c f = 0 := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    change t.2*f t.1 + pair c f = 0
    rw [h.1, ih h.2, imul_zero, izero_add]

theorem pair_zero (c : Chain I) : pair c (fun _ => 0) = 0 := by
  unfold pair
  exact (total_congr c (fun t => imul_zero t.2)).trans (total_zero c)

theorem pair_sum (c : Chain I) (f g : Form I) :
    pair c (fun i => f i + g i) = pair c f + pair c g :=
  (total_congr c (fun t => imul_add t.2 (f t.1) (g t.1))).trans (total_add c _ _)

theorem pair_weight (c : Chain I) (k : Int) (f : Form I) :
    pair c (fun i => k*f i) = k*pair c f := by
  unfold pair
  refine (total_congr c ?_).trans (total_scale c k _)
  intro t
  rw [← imul_assoc, imul_comm t.2, imul_assoc]

theorem pair_single (i : I) (f : Form I) : pair [(i,1)] f = f i :=
  (iadd_zero _).trans (ione_mul _)

theorem cancel_double {c b : Chain I} (h : Equivalent (scale 2 c) (scale 2 b)) :
    Equivalent c b := by
  intro f
  have e := h f
  rw [pair_scale, pair_scale] at e
  exact imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0) e

/-! ## Boundary, coboundary and integral Stokes formulas -/

def d0 (u : Form Nat) (e : Edge) := u e.2 - u e.1
def d1 (w : Form Edge) (t : Face) :=
  w (t.1,t.2.1) + w (t.2.1,t.2.2) - w (t.1,t.2.2)

def b1 : Chain Edge → Chain Nat
  | [] => []
  | ((a,b),k) :: c => (b,k) :: (a,-k) :: b1 c

def b2 : Chain Face → Chain Edge
  | [] => []
  | ((a,b,c),k) :: s => ((a,b),k) :: ((b,c),k) :: ((a,c),-k) :: b2 s

theorem d0_reverse (u : Form Nat) (a b : Nat) : d0 u (b,a) = -d0 u (a,b) :=
  poly_eq_of_norm (values [u a,u b]) (var 0-var 1) (-(var 1-var 0)) rfl

theorem d0_telescopes (u : Form Nat) (a b c : Nat) :
    d0 u (a,b) + d0 u (b,c) = d0 u (a,c) :=
  poly_eq_of_norm (values [u a,u b,u c]) ((var 1-var 0)+(var 2-var 1)) (var 2-var 0) rfl

theorem d0_shift (u : Form Nat) (k : Int) (e : Edge) :
    d0 (fun i => u i + k) e = d0 u e :=
  poly_eq_of_norm (values [u e.1,u e.2,k]) ((var 1+var 2)-(var 0+var 2)) (var 1-var 0) rfl

theorem d0_sum (u v : Form Nat) (e : Edge) :
    d0 (fun i => u i + v i) e = d0 u e + d0 v e := by
  unfold d0
  rw [Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rfl

theorem d0_scale (u : Form Nat) (k : Int) (e : Edge) :
    d0 (fun i => k*u i) e = k*d0 u e := (imul_sub _ _ _).symm

theorem d1_sum (u v : Form Edge) (t : Face) :
    d1 (fun i => u i + v i) t = d1 u t + d1 v t := by
  unfold d1
  rw [iadd_four_swap, Int.sub_eq_add_neg, ineg_add, iadd_four_swap]
  rfl

theorem d1_scale (u : Form Edge) (k : Int) (t : Face) :
    d1 (fun i => k*u i) t = k*d1 u t := by
  unfold d1
  rw [imul_sub, imul_add]

theorem cochain_nilpotent (u : Form Nat) (t : Face) : d1 (d0 u) t = 0 := by
  unfold d1
  rw [d0_telescopes, isub_self]

theorem gauge_invariant_curl (w : Form Edge) (u : Form Nat) (t : Face) :
    d1 (fun e => w e + d0 u e) t = d1 w t := by
  rw [d1_sum, cochain_nilpotent, iadd_zero]

theorem tetra_cocycle (w : Form Edge) (a b c d : Nat) :
    d1 w (b,c,d) - d1 w (a,c,d) + d1 w (a,b,d) - d1 w (a,b,c) = 0 :=
  poly_eq_of_norm (values [w (a,b),w (a,c),w (a,d),w (b,c),w (b,d),w (c,d)])
    ((var 3+var 5-var 4)-(var 1+var 5-var 2)+(var 0+var 4-var 2)-(var 0+var 3-var 1)) 0 rfl

theorem diagonal_flip (w : Form Edge) (a b c d : Nat) :
    d1 w (a,b,c) + d1 w (a,c,d) = d1 w (a,b,d) + d1 w (b,c,d) :=
  poly_eq_of_norm (values [w (a,b),w (a,c),w (a,d),w (b,c),w (b,d),w (c,d)])
    ((var 0+var 3-var 1)+(var 1+var 5-var 2)) ((var 0+var 4-var 2)+(var 3+var 5-var 4)) rfl

theorem stokes0 (c : Chain Edge) (u : Form Nat) : pair c (d0 u) = pair (b1 c) u := by
  induction c with
  | nil => rfl
  | cons t c ih =>
    obtain ⟨⟨a,b⟩,k⟩ := t
    change k*(u b-u a)+pair c (d0 u) = k*u b+(-k*u a + pair (b1 c) u)
    rw [ih, ineg_mul, imul_sub, Int.sub_eq_add_neg, iadd_assoc]

theorem stokes1 (s : Chain Face) (w : Form Edge) : pair s (d1 w) = pair (b2 s) w := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨⟨a,b,c⟩,k⟩ := t
    change k*(w (a,b)+w (b,c)-w (a,c)) + pair s (d1 w) =
      k*w (a,b)+(k*w (b,c)+(-k*w (a,c)+pair (b2 s) w))
    rw [ih, ineg_mul, imul_sub, imul_add, Int.sub_eq_add_neg, iadd_assoc, iadd_assoc]

def Cycle (c : Chain Edge) := ∀ u, pair (b1 c) u = 0
def SurfaceCycle (s : Chain Face) := ∀ w, pair (b2 s) w = 0

theorem chain_nilpotent (s : Chain Face) : Cycle (b2 s) := by
  intro u
  rw [← stokes0, ← stokes1]
  unfold pair
  refine (total_congr s ?_).trans (total_zero s)
  intro t
  rw [cochain_nilpotent, imul_zero]

theorem boundary_preserves_equivalence {a b : Chain Face} (h : Equivalent a b) :
    Equivalent (b2 a) (b2 b) := by
  intro w
  rw [← stokes1, ← stokes1, h]

theorem endpoint_preserves_equivalence {a b : Chain Edge} (h : Equivalent a b) :
    Equivalent (b1 a) (b1 b) := by
  intro u
  rw [← stokes0, ← stokes0, h]

theorem boundary_join (a b : Chain Face) : Equivalent (b2 (a ++ b)) (b2 a ++ b2 b) := by
  intro w
  rw [← stokes1, pair_join, pair_join, stokes1, stokes1]

theorem boundary_scale (k : Int) (a : Chain Face) :
    Equivalent (b2 (scale k a)) (scale k (b2 a)) := by
  intro w
  rw [← stokes1, pair_scale, pair_scale, stokes1]

theorem cycle_join {a b : Chain Edge} (ha : Cycle a) (hb : Cycle b) : Cycle (a ++ b) := by
  intro u
  rw [← stokes0, pair_join, stokes0, stokes0, ha, hb, izero_add]

theorem cycle_scale (k : Int) {a : Chain Edge} (ha : Cycle a) : Cycle (scale k a) := by
  intro u
  rw [← stokes0, pair_scale, stokes0, ha, imul_zero]

theorem potential_period {c : Chain Edge} (hc : Cycle c) (u : Form Nat) :
    pair c (d0 u) = 0 := (stokes0 c u).trans (hc u)

theorem period_gauge {c : Chain Edge} (hc : Cycle c) (w : Form Edge) (u : Form Nat) :
    pair c (fun e => w e + d0 u e) = pair c w := by
  rw [pair_sum, potential_period hc, iadd_zero]

theorem period_homology {a b : Chain Edge} {s : Chain Face} {w : Form Edge}
    (hab : Equivalent a (b ++ b2 s)) (hs : OnChain (fun t => d1 w t = 0) s) :
    pair a w = pair b w := by
  rw [hab, pair_join, ← stokes1, pair_vanish hs, iadd_zero]

theorem circulation_obstruction {c : Chain Edge} {w : Form Edge}
    (hc : Cycle c) (hw : pair c w ≠ 0) :
    ¬ ∃ u, OnChain (fun e => w e = d0 u e) c := by
  rintro ⟨u,hu⟩
  exact hw ((pair_agree hu).trans (potential_period hc u))

theorem period_blocks_filling {c : Chain Edge} {w : Form Edge} (hw : pair c w ≠ 0) :
    ¬ ∃ s, OnChain (fun t => d1 w t = 0) s ∧ Equivalent (b2 s) c := by
  rintro ⟨s,hs,h⟩
  exact hw ((h w).symm.trans ((stokes1 s w).symm.trans (pair_vanish hs)))

theorem flux_constraint {s : Chain Face} (h : SurfaceCycle s) (w : Form Edge) :
    pair s (d1 w) = 0 := (stokes1 s w).trans (h w)

theorem flux_obstruction {s : Chain Face} {f : Form Face} (h : SurfaceCycle s)
    (hf : pair s f ≠ 0) : ¬ ∃ w, OnChain (fun t => f t = d1 w t) s := by
  rintro ⟨w,hw⟩
  exact hf ((pair_agree hw).trans (flux_constraint h w))

/-! ## Weighted Hodge energy

Weights may be signed for the identities. Nonnegativity is only required
for the energy bounds. All field equations are pointwise.
-/

def inner (xs : List I) (w x y : Form I) := total xs (fun i => w i * (x i*y i))

def energy (xs : List I) (w x : Form I) := inner xs w x x

def plus (x y : Form I) : Form I := fun i => x i + y i
def times (k : Int) (x : Form I) : Form I := fun i => k*x i
def gap (x y : Form I) : Form I := fun i => x i - y i

variable (xs : List I) (w : Form I)

theorem inner_flip (x y : Form I) : inner xs w x y = inner xs w y x :=
  total_congr xs (fun i => congrArg (w i * ·) (imul_comm _ _))

theorem inner_unit (x y : Form I) : inner xs (fun _ => 1) x y = dot xs x y :=
  total_congr xs (fun _ => ione_mul _)

theorem inner_sum (x y z : Form I) :
    inner xs w x (plus y z) = inner xs w x y + inner xs w x z := by
  unfold inner plus
  refine (total_congr xs ?_).trans (total_add xs _ _)
  intro i
  rw [imul_add (x i), imul_add]

theorem inner_left_sum (x y z : Form I) :
    inner xs w (plus x y) z = inner xs w x z + inner xs w y z := by
  rw [inner_flip, inner_sum, inner_flip xs w z x, inner_flip xs w z y]

theorem inner_scale (k : Int) (x y : Form I) :
    inner xs w x (times k y) = k * inner xs w x y := by
  unfold inner times
  refine (total_congr xs ?_).trans (total_scale xs k _)
  intro i
  rw [← imul_assoc (x i), imul_comm (x i), imul_assoc k, ← imul_assoc, imul_comm (w i), imul_assoc]

theorem inner_gap (x y z : Form I) :
    inner xs w x (gap y z) = inner xs w x y - inner xs w x z := by
  have h := inner_sum xs w x y (times (-1) z)
  rw [inner_scale, ineg_mul, ione_mul] at h
  refine Eq.trans ?_ h
  unfold inner
  apply total_congr
  intro i
  unfold plus times gap
  rw [ineg_mul, ione_mul]
  rfl

theorem inner_weights (p x y : Form I) :
    inner xs (plus w p) x y = inner xs w x y + inner xs p x y :=
  (total_congr xs (fun i => iadd_mul (w i) (p i) (x i*y i))).trans (total_add xs _ _)

theorem energy_congr {x y : Form I} (h : ∀ i, x i = y i) :
    energy xs w x = energy xs w y := by
  unfold energy inner
  apply total_congr
  intro i
  rw [h]

theorem energy_zero : energy xs w (fun _ => 0) = 0 := by
  unfold energy inner
  refine (total_congr xs ?_).trans (total_zero xs)
  intro i
  rw [imul_zero, imul_zero]

theorem energy_scale (k : Int) (x : Form I) :
    energy xs w (times k x) = k*k*energy xs w x := by
  unfold energy
  rw [inner_scale, inner_flip, inner_scale, imul_assoc]

theorem energy_sum (x y : Form I) :
    energy xs w (plus x y) = energy xs w x + energy xs w y + 2*inner xs w x y := by
  unfold energy
  rw [inner_sum, inner_left_sum, inner_left_sum, inner_flip xs w y x]
  exact poly_eq_of_norm (values [inner xs w x x,inner xs w y y,inner xs w x y])
    ((var 0+var 2)+(var 2+var 1)) (var 0+var 1+2*var 2) rfl

theorem energy_gap (x y : Form I) :
    energy xs w (gap x y) = energy xs w x + energy xs w y - 2*inner xs w x y := by
  unfold energy
  rw [inner_gap, inner_flip xs w _ x, inner_flip xs w _ y, inner_gap, inner_gap,
    inner_flip xs w y x]
  exact poly_eq_of_norm (values [inner xs w x x,inner xs w y y,inner xs w x y])
    ((var 0-var 2)-(var 2-var 1)) (var 0+var 1-2*var 2) rfl

theorem energy_sign (x : Form I) : energy xs w (times (-1) x) = energy xs w x := by
  rw [energy_scale]
  exact ione_mul _

theorem gap_symmetry (x y : Form I) : energy xs w (gap x y) = energy xs w (gap y x) := by
  rw [energy_gap, energy_gap, inner_flip, iadd_comm]

theorem parallelogram (x y : Form I) :
    energy xs w (plus x y) + energy xs w (gap x y) = 2*(energy xs w x + energy xs w y) := by
  rw [energy_sum, energy_gap]
  exact poly_eq_of_norm (values [energy xs w x+energy xs w y,2*inner xs w x y])
    ((var 0+var 1)+(var 0-var 1)) (2*var 0) rfl

theorem polarization (x y : Form I) :
    energy xs w (plus x y) - energy xs w (gap x y) = 4*inner xs w x y := by
  rw [energy_sum, energy_gap]
  exact poly_eq_of_norm (values [energy xs w x+energy xs w y,inner xs w x y])
    ((var 0+2*var 1)-(var 0-2*var 1)) (4*var 1) rfl

theorem pythagoras {x y : Form I} (h : inner xs w x y = 0) :
    energy xs w (plus x y) = energy xs w x + energy xs w y := by
  rw [energy_sum, h, imul_zero, iadd_zero]

theorem pythagoras_converse {x y : Form I}
    (h : energy xs w (plus x y) = energy xs w x + energy xs w y) :
    inner xs w x y = 0 := by
  rw [energy_sum] at h
  apply imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0)
  rw [imul_zero]
  exact iadd_left_cancel (h.trans (iadd_zero _).symm)

theorem residual_normal {x y : Form I} :
    inner xs w x (gap y x) = 0 ↔ inner xs w x y = energy xs w x := by
  rw [inner_gap]
  exact isub_eq_zero_iff

theorem projection_energy {x y : Form I} (h : inner xs w x (gap y x) = 0) :
    energy xs w y = energy xs w x + energy xs w (gap y x) := by
  refine Eq.trans ?_ (pythagoras xs w h)
  apply energy_congr
  intro i
  exact poly_eq_of_norm (values [x i,y i]) (var 1) (var 0+(var 1-var 0)) rfl

theorem weighted_three {x y z : Form I}
    (xy : inner xs w x y = 0) (xz : inner xs w x z = 0) (yz : inner xs w y z = 0) :
    energy xs w (plus (plus x y) z) = energy xs w x + energy xs w y + energy xs w z := by
  have orth : inner xs w (plus x y) z = 0 := by rw [inner_left_sum, xz, yz, izero_add]
  rw [pythagoras xs w orth, pythagoras xs w xy]

theorem weighted_hodge (es : List Edge) (rho : Form Edge) (u : Form Nat)
    (curl h omega : Form Edge) (split : ∀ e, omega e = d0 u e + curl e + h e)
    (gc : inner es rho (d0 u) curl = 0) (gh : inner es rho (d0 u) h = 0)
    (ch : inner es rho curl h = 0) :
    energy es rho omega = energy es rho (d0 u) + energy es rho curl + energy es rho h :=
  (energy_congr es rho (y := plus (plus (d0 u) curl) h) split).trans (weighted_three es rho gc gh ch)

theorem hodge_component_work {x y z : Form I}
    (xy : inner xs w x y = 0) (xz : inner xs w x z = 0) :
    inner xs w x (plus (plus x y) z) = energy xs w x := by
  rw [inner_sum, inner_sum, xy, xz, iadd_zero, iadd_zero]
  rfl

theorem orthogonal_perturbation {x y : Form I} (k : Int) (h : inner xs w x y = 0) :
    energy xs w (plus x (times k y)) = energy xs w x + k*k*energy xs w y := by
  rw [energy_sum, inner_scale, h, imul_zero, imul_zero, iadd_zero, energy_scale]

theorem energy_nonnegative (p : ∀ i, 0 ≤ w i) (x : Form I) : 0 ≤ energy xs w x := by
  unfold energy inner
  exact (total_zero xs) ▸ total_mono xs (fun i => imul_nonneg_af (p i) (isq_nonneg_af (x i)))

theorem energy_monotone {v : Form I} (p : ∀ i, w i ≤ v i) (x : Form I) :
    energy xs w x ≤ energy xs v x :=
  total_mono xs (fun i => imul_le_right (isq_nonneg_af (x i)) (p i))

theorem orthogonal_minimum (p : ∀ i, 0 ≤ w i) {x y : Form I} (h : inner xs w x y = 0) :
    energy xs w x ≤ energy xs w (plus x y) := by
  rw [pythagoras xs w h]
  have e := iadd_le_iadd_af (ile_refl_af (energy xs w x)) (energy_nonnegative xs w p y)
  rw [iadd_zero] at e
  exact e

theorem projection_contraction (p : ∀ i, 0 ≤ w i) {x y : Form I}
    (h : inner xs w x (gap y x) = 0) : energy xs w x ≤ energy xs w y := by
  rw [projection_energy xs w h]
  have e := iadd_le_iadd_af (ile_refl_af (energy xs w x)) (energy_nonnegative xs w p (gap y x))
  rw [iadd_zero] at e
  exact e

theorem two_field_bound (p : ∀ i, 0 ≤ w i) (x y : Form I) :
    2*inner xs w x y ≤ energy xs w x + energy xs w y := by
  apply ile_of_sub_nonneg
  rw [← energy_gap]
  exact energy_nonnegative xs w p _

theorem lagrange_residual (x y : Form I) :
    energy xs w (gap (times (energy xs w y) x) (times (inner xs w x y) y)) =
      energy xs w y * (energy xs w x * energy xs w y - inner xs w x y * inner xs w x y) := by
  rw [energy_gap, energy_scale, energy_scale, inner_scale, inner_flip xs w (times _ x) y, inner_scale,
    inner_flip xs w y x]
  exact poly_eq_of_norm (values [energy xs w x,energy xs w y,inner xs w x y])
    (var 1*var 1*var 0 + var 2*var 2*var 1 - 2*(var 2*(var 1*var 2)))
    (var 1*(var 0*var 1-var 2*var 2)) rfl

theorem weighted_schwarz (p : ∀ i, 0 ≤ w i) (x y : Form I)
    (e : energy xs w y ≠ 0) :
    inner xs w x y * inner xs w x y ≤ energy xs w x * energy xs w y := by
  have ge := energy_nonnegative xs w p (gap (times (energy xs w y) x) (times (inner xs w x y) y))
  rw [lagrange_residual, imul_sub] at ge
  have t := ile_of_sub_nonneg ge
  cases ile_total (inner xs w x y * inner xs w x y) (energy xs w x * energy xs w y) with
  | inl h => exact h
  | inr h =>
    have s := imul_cancel_ne_zero_af e (ile_antisymm t (imul_le_left (energy_nonnegative xs w p y) h))
    exact s ▸ ile_refl_af _

/-! ## Green formulas and the two parts of the 1-Laplacian

Rows and columns can have different index types. The relation D G = 0
is pointwise on potentials. G and D need not come from a triangulation.
-/

abbrev Matrix (I J : Type) := I → J → Int

def mv (cols : List I) (a : Matrix J I) (x : Form I) : Form J :=
  fun j => total cols (fun i => a j i * x i)

def tr (a : Matrix J I) : Matrix I J := fun i j => a j i

def prod (mid : List J) (b : Matrix K J) (a : Matrix J I) : Matrix K I :=
  fun k i => total mid fun j => b k j * a j i

def gram (src : List I) (dst : List J) (a : Matrix J I) (x : Form I) :=
  mv dst (tr a) (mv src a x)

def lap (vs : List I) (es : List J) (fs : List K)
    (g : Matrix J I) (d : Matrix K J) (x : Form J) :=
  plus (gram es vs (tr g) x) (gram es fs d x)

def Complex (vs : List I) (es : List J) (g : Matrix J I) (d : Matrix K J) :=
  ∀ (x : Form I) (k : K), mv es d (mv vs g x) k = 0

def Harmonic (es : List J) (g : Matrix J I) (d : Matrix K J) (x : Form J) :=
  (∀ i, mv es (tr g) x i = 0) ∧ (∀ k, mv es d x k = 0)

variable (vs : List I) (es : List J) (fs : List K) (g : Matrix J I) (d : Matrix K J)

theorem swap_sums (f : I → J → Int) :
    total vs (fun i => total es (f i)) = total es (fun j => total vs fun i => f i j) := by
  induction vs with
  | nil => exact (total_zero es).symm
  | cons i vs ih =>
    exact (congrArg (total es (f i) + ·) ih).trans (total_add es (f i) _).symm

theorem dot_zero_left {x : Form I} (h : ∀ i, x i = 0) (y : Form I) : dot vs x y = 0 := by
  unfold dot
  refine (total_congr vs ?_).trans (total_zero vs)
  intro i
  rw [h, izero_mul]

theorem dot_sum (x y z : Form I) : dot vs x (plus y z) = dot vs x y + dot vs x z := by
  rw [← inner_unit, inner_sum, inner_unit, inner_unit]

theorem mv_sum (x y : Form I) (j : J) :
    mv vs g (plus x y) j = mv vs g x j + mv vs g y j := dot_sum vs (g j) _ _

theorem mv_scale (x : Form I) (k : Int) (j : J) :
    mv vs g (times k x) j = k*mv vs g x j := by
  change dot vs (g j) _ = k * dot vs (g j) _
  rw [← inner_unit, inner_scale, inner_unit]

theorem mv_congr {x y : Form I} (h : ∀ i, x i = y i) (j : J) :
    mv vs g x j = mv vs g y j :=
  total_congr vs (fun i => congrArg (g j i * ·) (h i))

theorem mv_vanish {x : Form I} (h : ∀ i, x i = 0) (j : J) : mv vs g x j = 0 :=
  (dot_comm vs (g j) x).trans (dot_zero_left vs h _)

theorem matrix_stokes (x : Form I) (y : Form J) :
    dot es (mv vs g x) y = dot vs x (mv es (tr g) y) := by
  unfold dot mv tr
  refine Eq.trans ?_ ((swap_sums es vs (fun j i => x i * (g j i * y j))).trans ?_)
  · apply total_congr
    intro j
    rw [imul_comm, ← total_scale]
    apply total_congr
    intro i
    exact poly_eq_of_norm (values [x i,g j i,y j]) (var 2*(var 1*var 0)) (var 0*(var 1*var 2)) rfl
  · apply total_congr
    intro i
    rw [total_scale]

theorem product_action (x : Form I) (k : K) :
    mv vs (prod es d g) x k = mv es d (mv vs g x) k :=
  by
    refine Eq.trans ?_ (matrix_stokes es vs (tr g) (d k) x)
    apply total_congr
    intro i
    exact congrArg (· * x i) (dot_comm es (d k) (tr g i))

theorem transpose_prod (k : K) (i : I) :
    tr (prod es d g) i k = prod es (tr g) (tr d) i k :=
  total_congr es (fun j => imul_comm (d k j) (g j i))

theorem nilpotent_of_entries (h : ∀ k i, prod es d g k i = 0) : Complex vs es g d := by
  intro x k
  rw [← product_action]
  exact dot_zero_left vs (h k) _

theorem adjoint_nilpotent (h : ∀ k i, prod es d g k i = 0) :
    Complex fs es (tr d) (tr g) := by
  apply nilpotent_of_entries
  intro i k
  rw [← transpose_prod]
  exact h k i

theorem green (x y : Form I) : dot vs x (gram vs es g y) = dot es (mv vs g x) (mv vs g y) :=
  (matrix_stokes vs es g x (mv vs g y)).symm

theorem gram_self_adjoint (x y : Form I) : dot vs x (gram vs es g y) = dot vs (gram vs es g x) y := by
  rw [dot_comm vs _ y, green, green, dot_comm]

theorem gram_energy (x : Form I) : 0 ≤ dot vs x (gram vs es g x) := by
  rw [green, ← inner_unit]
  exact energy_nonnegative es _ (fun _ => by decide) _

theorem gram_annihilation {x : Form I} (h : ∀ j, mv vs g x j = 0) (i : I) : gram vs es g x i = 0 :=
  mv_vanish es (tr g) h i

theorem exact_coexact (h : Complex vs es g d) (x : Form I) (y : Form K) :
    dot es (mv vs g x) (mv fs (tr d) y) = 0 := by
  rw [← matrix_stokes es fs d]
  exact dot_zero_left fs (h x) _

theorem exact_harmonic {z : Form J} (h : ∀ i, mv es (tr g) z i = 0) (x : Form I) :
    dot es (mv vs g x) z = 0 := by
  rw [matrix_stokes, dot_comm]
  exact dot_zero_left vs h _

theorem harmonic_split {z : Form J} (hc : Complex vs es g d) (hz : Harmonic es g d z)
    (x : Form I) (y : Form K) :
    let a := mv vs g x
    let b := mv fs (tr d) y
    dot es (plus (plus a b) z) (plus (plus a b) z) = dot es a a + dot es b b + dot es z z := by
  intro a b
  have ab := exact_coexact vs es fs g d hc x y
  have az := exact_harmonic vs es g hz.1 x
  have bz := exact_harmonic fs es (tr d) hz.2 y
  rw [← inner_unit] at ab az bz
  have e := weighted_three es (fun _ => 1) ab az bz
  unfold energy at e
  rw [inner_unit, inner_unit, inner_unit, inner_unit] at e
  exact e

theorem laplacian_green (x y : Form J) :
    dot es x (lap vs es fs g d y) =
      dot vs (mv es (tr g) x) (mv es (tr g) y) + dot fs (mv es d x) (mv es d y) := by
  unfold lap
  rw [dot_sum, green, green]

theorem laplacian_symmetric (x y : Form J) :
    dot es x (lap vs es fs g d y) = dot es (lap vs es fs g d x) y := by
  rw [dot_comm es _ y, laplacian_green, laplacian_green, dot_comm vs, dot_comm fs]

theorem laplacian_nonnegative (x : Form J) : 0 ≤ dot es x (lap vs es fs g d x) := by
  unfold lap
  rw [dot_sum]
  exact ile_add_nonneg (gram_energy es vs _ _) (gram_energy es fs _ _)

theorem laplacian_harmonic {x : Form J} (h : Harmonic es g d x) (j : J) :
    lap vs es fs g d x j = 0 := by
  unfold lap plus
  rw [gram_annihilation es vs _ h.1, gram_annihilation es fs _ h.2, izero_add]

theorem laplacian_orthogonal {x : Form J} (h : Harmonic es g d x) (y : Form J) :
    dot es x (lap vs es fs g d y) = 0 := by
  rw [laplacian_symmetric]
  exact dot_zero_left es (laplacian_harmonic vs es fs g d h) _

theorem poisson_obstruction {x y : Form J} (h : Harmonic es g d x) (p : dot es x y ≠ 0) :
    ¬ ∃ z, ∀ j, y j = lap vs es fs g d z j := by
  rintro ⟨z,hz⟩
  apply p
  exact (total_congr es (fun j => congrArg (x j * ·) (hz j))).trans
    (laplacian_orthogonal vs es fs g d h z)

theorem laplacian_gradient (h : Complex vs es g d) (x : Form I) (j : J) :
    lap vs es fs g d (mv vs g x) j = mv vs g (gram vs es g x) j := by
  unfold lap plus
  rw [gram_annihilation es fs _ (h x), iadd_zero]
  rfl

theorem laplacian_curl (h : Complex fs es (tr d) (tr g)) (x : Form K) (j : J) :
    lap vs es fs g d (mv fs (tr d) x) j = mv fs (tr d) (gram fs es (tr d) x) j := by
  unfold lap plus
  rw [gram_annihilation es vs _ (h x), izero_add]
  rfl

/-! ## Sparse incidence certificates

Each pair (i,j) selects a column i and a pivot row j. The entries in
row j of all later selected columns must vanish. Thus a vanishing
combination of selected columns has zero coefficients by substitution.
For a connected surface the vertex matrix omits one column. The face
matrix omits either none or one. In the latter case an integral relation
with leading coefficient one expresses that column in the selected span.
-/

private theorem split_check {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl,h⟩

def check (p : I → Bool) : List I → Bool
  | [] => true
  | i :: is => p i && check p is

private theorem check_all {p : I → Bool} {xs : List I} (h : check p xs = true) :
    All (fun i => p i = true) xs := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    have c := split_check (a := p i) (b := check p xs) h
    exact ⟨c.1,ih c.2⟩

private theorem all_mem {p : I → Prop} {xs : List I} (h : All p xs) {i : I} (m : i ∈ xs) :
    p i := by
  induction m with
  | head => exact h.1
  | tail _ _ ih => exact ih h.2

private theorem checked_zero {f : Form I} {xs : List I}
    (h : check (fun i => decide (f i = 0)) xs = true) : All (fun i => f i = 0) xs := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    have c := split_check (a := decide (f i = 0)) (b := check (fun i => decide (f i = 0)) xs) h
    exact ⟨of_decide_eq_true c.1,ih c.2⟩

def present [DecidableEq I] (i : I) : List I → Bool
  | [] => false
  | j :: js => decide (i = j) || present i js

private theorem mem_present [DecidableEq I] {i : I} {xs : List I}
    (h : present i xs = true) : i ∈ xs := by
  induction xs with
  | nil => cases h
  | cons j xs ih =>
    change (decide (i = j) || present i xs) = true at h
    cases e : decide (i = j) with
    | true =>
      have u := of_decide_eq_true e
      rw [u]
      exact List.Mem.head _
    | false =>
      rw [e] at h
      exact List.Mem.tail _ (ih h)

def triangular [DecidableEq J] (rows : List J) (a : Matrix J I) : List (I × J) → Bool
  | [] => true
  | (i,j) :: p =>
    (present j rows && decide (a j i ≠ 0)) &&
    (check (fun z => decide (a j z.1 = 0)) p && triangular rows a p)

def columns (a : Matrix J I) (p : List (I × J)) (x : Form I) (j : J) :=
  total p fun z => a j z.1 * x z.1

def Independent (rows : List J) (a : Matrix J I) (p : List (I × J)) :=
  ∀ x, (∀ j, j ∈ rows → columns a p x j = 0) → All (fun z => x z.1 = 0) p

private theorem zero_columns {a : Matrix J I} {p : List (I × J)} {j : J}
    (h : All (fun z => a j z.1 = 0) p) (x : Form I) : columns a p x j = 0 := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    change a j z.1 * x z.1 + columns a p x j = 0
    rw [h.1, izero_mul, izero_add, ih h.2]

theorem triangular_independent [DecidableEq J] {rows : List J} {a : Matrix J I}
    {p : List (I × J)} (h : triangular rows a p = true) : Independent rows a p := by
  induction p with
  | nil => exact fun _ _ => True.intro
  | cons z p ih =>
    obtain ⟨i,j⟩ := z
    change ((present j rows && decide (a j i ≠ 0)) &&
      (check (fun z => decide (a j z.1 = 0)) p && triangular rows a p)) = true at h
    obtain ⟨u,v⟩ := split_check h
    obtain ⟨m,b⟩ := split_check u
    obtain ⟨n,t⟩ := split_check v
    intro x hx
    have zero := zero_columns (a := a) (j := j) (p := p) (checked_zero n) x
    have pivot := hx j (mem_present m)
    change a j i * x i + columns a p x j = 0 at pivot
    rw [zero, iadd_zero] at pivot
    have xi := imul_cancel_ne_zero_af (of_decide_eq_true b) (pivot.trans (imul_zero (a j i)).symm)
    refine ⟨xi,ih t x ?_⟩
    intro k hk
    have r := hx k hk
    change a k i * x i + columns a p x k = 0 at r
    rw [xi, imul_zero, izero_add] at r
    exact r

def Basis (rows : List J) (a : Matrix J I) (p : List (I × J)) (rest : Option I) :=
  Independent rows a p ∧
    match rest with
    | none => True
    | some i => ∃ x, ∀ j, j ∈ rows → a j i + columns a p x j = 0

theorem basis_full [DecidableEq J] {rows : List J} {a : Matrix J I} {p : List (I × J)}
    (h : triangular rows a p = true) : Basis rows a p none :=
  ⟨triangular_independent h,True.intro⟩

theorem basis_relation [DecidableEq J] {rows : List J} {a : Matrix J I}
    {p : List (I × J)} {i : I} (x : Form I) (h : triangular rows a p = true)
    (e : check (fun j => decide (a j i + columns a p x j = 0)) rows = true) :
    Basis rows a p (some i) :=
  ⟨triangular_independent h,x,fun _ m => all_mem (checked_zero e) m⟩

def unitV (v : Nat) (i : Nat) : Int := if v = i then 1 else 0
def unitE (e : Edge) (i : Edge) : Int := if e = i then 1 else 0

def gradient (e : Edge) (v : Nat) := d0 (unitV v) e
def incidence (e : Edge) (f : Face) := d1 (unitE e) f

structure Mesh where
  edges : List Edge
  tree : List (Nat × Edge)
  dual : List (Face × Edge)
  root : Option Face

def Mesh.vertices (m : Mesh) := 0 :: m.tree.map Prod.fst
def Mesh.faces (m : Mesh) := m.root.toList ++ m.dual.map Prod.fst

def uniqueCells [DecidableEq I] : List I → Bool
  | [] => true
  | i :: is => !present i is && uniqueCells is

def Mesh.valid (m : Mesh) :=
  uniqueCells m.vertices && uniqueCells m.edges && uniqueCells m.faces &&
  check (fun e => decide (e.1 < e.2) && present e.1 m.vertices && present e.2 m.vertices) m.edges &&
  check (fun f => present (f.1,f.2.1) m.edges && present (f.2.1,f.2.2) m.edges &&
    present (f.1,f.2.2) m.edges) m.faces

def Mesh.vertexBasis (m : Mesh) := Basis m.edges gradient m.tree (some 0)
def Mesh.faceBasis (m : Mesh) := Basis m.edges incidence m.dual m.root

def Mesh.squareZero (m : Mesh) :=
  ∀ f, f ∈ m.faces → ∀ v, v ∈ m.vertices → prod m.edges (tr incidence) gradient f v = 0

theorem incidence_nilpotent (m : Mesh)
    (h : check (fun f => check (fun v =>
      decide (prod m.edges (tr incidence) gradient f v = 0)) m.vertices) m.faces = true) :
    m.squareZero := by
  intro f hf v hv
  exact all_mem (checked_zero (all_mem (check_all h) hf)) hv

theorem boundary_nilpotent_entries {m : Mesh} (h : m.squareZero)
    (v : Nat) (hv : v ∈ m.vertices) (f : Face) (hf : f ∈ m.faces) :
    prod m.edges (tr gradient) incidence v f = 0 := by
  refine Eq.trans (transpose_prod m.edges gradient (tr incidence) f v).symm ?_
  exact h f hf v hv

def betti (v e f r s : Int) := (v-r,e-r-s,f-s)
def alternating (b : Int × Int × Int) := b.1 - b.2.1 + b.2.2

theorem euler_poincare (v e f r s : Int) :
    v - e + f = alternating (betti v e f r s) :=
  poly_eq_of_norm (values [v,e,f,r,s]) (var 0-var 1+var 2)
    ((var 0-var 3)-(var 1-var 3-var 4)+(var 2-var 4)) rfl

def Mesh.bettiNumbers (m : Mesh) :=
  betti m.vertices.length m.edges.length m.faces.length m.tree.length m.dual.length

def Mesh.euler (m : Mesh) : Int :=
  Int.ofNat m.vertices.length - Int.ofNat m.edges.length + Int.ofNat m.faces.length

theorem mesh_euler (m : Mesh) : m.euler = alternating m.bettiNumbers :=
  euler_poincare _ _ _ _ _

theorem subdivision_euler (v e f : Int) : (v+1)-(e+3)+(f+2) = v-e+f :=
  poly_eq_of_norm (values [v,e,f]) ((var 0+1)-(var 1+3)+(var 2+2)) (var 0-var 1+var 2) rfl

theorem glue_euler (v e f x y z a b c : Int) :
    (v+x-a)-(e+y-b)+(f+z-c) = (v-e+f) + (x-y+z) - (a-b+c) :=
  poly_eq_of_norm (values [v,e,f,x,y,z,a,b,c])
    ((var 0+var 3-var 6)-(var 1+var 4-var 7)+(var 2+var 5-var 8))
    ((var 0-var 1+var 2)+(var 3-var 4+var 5)-(var 6-var 7+var 8)) rfl

theorem all_curls (fs : List Face) (u : Form Nat) :
    All (fun f => d1 (d0 u) f = 0) fs := by
  induction fs with
  | nil => exact True.intro
  | cons f fs ih => exact ⟨cochain_nilpotent u f,ih⟩

private theorem dot_zero_on {xs : List I} {x : Form I} (h : ∀ i, i ∈ xs → x i = 0)
    (y : Form I) : dot xs x y = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change x i*y i+dot xs x y = 0
    rw [h i (List.Mem.head _),izero_mul,izero_add]
    exact ih (fun j hj => h j (List.Mem.tail _ hj))

theorem mesh_chains {m : Mesh} (h : m.squareZero) (s : Form Face)
    (v : Nat) (hv : v ∈ m.vertices) :
    mv m.edges (tr gradient) (mv m.faces incidence s) v = 0 := by
  rw [← product_action]
  exact dot_zero_on (boundary_nilpotent_entries h v hv) s

theorem mesh_cochains {m : Mesh} (h : m.squareZero) (u : Form Nat)
    (f : Face) (hf : f ∈ m.faces) :
    mv m.edges (tr incidence) (mv m.vertices gradient u) f = 0 := by
  rw [← product_action]
  exact dot_zero_on (h f hf) u

theorem mesh_orthogonal {m : Mesh} (h : m.squareZero) (u : Form Nat) (s : Form Face) :
    dot m.edges (mv m.vertices gradient u) (mv m.faces incidence s) = 0 := by
  rw [matrix_stokes, dot_comm]
  exact dot_zero_on (mesh_chains h s) u

structure Certified (m : Mesh) (b : Int × Int × Int) : Prop where
  simplicial : m.valid = true
  complex : m.squareZero
  vertex : m.vertexBasis
  face : m.faceBasis
  ranks : m.bettiNumbers = b

/-! ## Five triangulations

On the octahedron the antipodal pairs are 01, 23 and 45.
The annulus has two rings of three vertices. The torus identifies
both directions of a 3 by 3 square grid with one diagonal per square.
-/

def triangle : Mesh where
  edges := [(0,1),(0,2),(1,2)]
  tree := [(1,(0,1)),(2,(0,2))]
  dual := [((0,1,2),(0,1))]
  root := none

theorem triangle_simplicial : triangle.valid = true := rfl

theorem triangle_gradient_basis : triangle.vertexBasis :=
  basis_relation (fun _ => 1) rfl rfl

theorem triangle_boundary_basis : triangle.faceBasis := basis_full rfl

theorem triangle_incidence : triangle.squareZero :=
  incidence_nilpotent triangle rfl

theorem triangle_euler :
    Certified triangle (1,0,0) ∧ triangle.euler = alternating (1,0,0) :=
  ⟨⟨triangle_simplicial,triangle_incidence,triangle_gradient_basis,
    triangle_boundary_basis,rfl⟩,mesh_euler triangle⟩

def tetrahedron : Mesh where
  edges := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
  tree := [(1,(0,1)),(2,(0,2)),(3,(0,3))]
  dual := [((0,1,3),(0,1)),((0,2,3),(0,2)),((1,2,3),(1,2))]
  root := some (0,1,2)

theorem tetrahedron_simplicial : tetrahedron.valid = true := rfl

theorem tetrahedron_gradient_basis : tetrahedron.vertexBasis :=
  basis_relation (fun _ => 1) rfl rfl

def tetrahedronSign (t : Face) : Int :=
  if present t [(0,1,3),(1,2,3)] then -1 else 1

theorem tetrahedron_boundary_basis : tetrahedron.faceBasis :=
  basis_relation tetrahedronSign rfl rfl

theorem tetrahedron_incidence : tetrahedron.squareZero :=
  incidence_nilpotent tetrahedron rfl

theorem tetrahedron_euler :
    Certified tetrahedron (1,0,1) ∧ tetrahedron.euler = alternating (1,0,1) :=
  ⟨⟨tetrahedron_simplicial,tetrahedron_incidence,tetrahedron_gradient_basis,
    tetrahedron_boundary_basis,rfl⟩,mesh_euler tetrahedron⟩

def octahedron : Mesh where
  edges := [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]
  tree := [(2,(0,2)),(3,(0,3)),(4,(0,4)),(5,(0,5)),(1,(1,2))]
  dual := [((0,2,5),(0,2)),((0,3,4),(0,4)),((0,3,5),(0,3)),((1,2,4),(2,4)),((1,2,5),(1,2)),
    ((1,3,4),(1,4)),((1,3,5),(1,3))]
  root := some (0,2,4)

theorem octahedron_simplicial : octahedron.valid = true := rfl

theorem octahedron_gradient_basis : octahedron.vertexBasis :=
  basis_relation (fun _ => 1) rfl rfl

def octahedronSign (t : Face) : Int :=
  if present t [(0,2,5),(0,3,4),(1,2,4),(1,3,5)] then -1 else 1

theorem octahedron_boundary_basis : octahedron.faceBasis :=
  basis_relation octahedronSign rfl rfl

theorem octahedron_incidence : octahedron.squareZero :=
  incidence_nilpotent octahedron rfl

theorem octahedron_euler :
    Certified octahedron (1,0,1) ∧ octahedron.euler = alternating (1,0,1) :=
  ⟨⟨octahedron_simplicial,octahedron_incidence,octahedron_gradient_basis,
    octahedron_boundary_basis,rfl⟩,mesh_euler octahedron⟩

def annulus : Mesh where
  edges := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(1,5),(2,3),(2,5),(3,4),(3,5),(4,5)]
  tree := [(1,(0,1)),(2,(0,2)),(3,(0,3)),(4,(0,4)),(5,(1,5))]
  dual := [((0,1,4),(0,1)),((0,2,3),(0,2)),((0,3,4),(0,3)),((1,2,5),(1,2)),((1,4,5),(1,4)),
    ((2,3,5),(2,3))]
  root := none

theorem annulus_simplicial : annulus.valid = true := rfl

theorem annulus_gradient_basis : annulus.vertexBasis :=
  basis_relation (fun _ => 1) rfl rfl

theorem annulus_boundary_basis : annulus.faceBasis := basis_full rfl

theorem annulus_incidence : annulus.squareZero :=
  incidence_nilpotent annulus rfl

theorem annulus_euler :
    Certified annulus (1,1,0) ∧ annulus.euler = alternating (1,1,0) :=
  ⟨⟨annulus_simplicial,annulus_incidence,annulus_gradient_basis,
    annulus_boundary_basis,rfl⟩,mesh_euler annulus⟩

def torus : Mesh where
  edges := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,4),(1,5),(1,6),(1,7),(2,3),(2,5),
    (2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(4,5),(4,7),(4,8),(5,6),(5,8),(6,7),
    (6,8),(7,8)]
  tree := [(1,(0,1)),(2,(0,2)),(3,(0,3)),(4,(0,4)),(6,(0,6)),(8,(0,8)),(5,(1,5)),(7,(1,7))]
  dual := [((0,1,6),(0,1)),((0,3,4),(0,4)),((0,2,3),(0,3)),((0,2,8),(0,2)),((0,6,8),(0,6)),
    ((1,4,5),(1,4)),((1,2,5),(1,5)),((1,2,7),(1,2)),((1,6,7),(1,6)),((2,3,5),(2,3)),
    ((2,7,8),(2,7)),((3,4,7),(3,4)),((3,5,6),(3,5)),((3,6,7),(3,6)),((4,5,8),(4,5)),
    ((4,7,8),(4,7)),((5,6,8),(5,6))]
  root := some (0,1,4)

theorem torus_simplicial : torus.valid = true := rfl

theorem torus_gradient_basis : torus.vertexBasis :=
  basis_relation (fun _ => 1) rfl rfl

def torusSign (t : Face) : Int :=
  if present t [(0,3,4),(1,4,5),(0,2,3),(3,6,7),(4,7,8),(3,5,6),(0,1,6),(1,2,7),(0,6,8)] then -1 else 1

theorem torus_boundary_basis : torus.faceBasis :=
  basis_relation torusSign rfl rfl

theorem torus_incidence : torus.squareZero :=
  incidence_nilpotent torus rfl

theorem torus_euler :
    Certified torus (1,2,1) ∧ torus.euler = alternating (1,2,1) :=
  ⟨⟨torus_simplicial,torus_incidence,torus_gradient_basis,
    torus_boundary_basis,rfl⟩,mesh_euler torus⟩

theorem tetrahedron_surface : SurfaceCycle (loads tetrahedron.faces tetrahedronSign) := by
  intro h
  rw [← stokes1, pair_loads]
  exact poly_eq_of_norm
    (values [h (0,1),h (0,2),h (0,3),h (1,2),h (1,3),h (2,3)])
    (1*(var 0+var 3-var 1)+
      (-1*(var 0+var 4-var 2)+
      (1*(var 1+var 5-var 2)+
      (-1*(var 3+var 5-var 4)+0)))) 0 rfl

theorem octahedron_surface : SurfaceCycle (loads octahedron.faces octahedronSign) := by
  intro h
  rw [← stokes1, pair_loads]
  exact poly_eq_of_norm
    (values [h (0,2),h (0,3),h (0,4),h (0,5),h (1,2),h (1,3),h (1,4),h (1,5),h (2,4),
      h (2,5),h (3,4),h (3,5)])
    (1*(var 0+var 8-var 2)+
      (-1*(var 0+var 9-var 3)+
      (-1*(var 1+var 10-var 2)+
      (1*(var 1+var 11-var 3)+
      (-1*(var 4+var 8-var 6)+
      (1*(var 4+var 9-var 7)+
      (1*(var 5+var 10-var 6)+
      (-1*(var 5+var 11-var 7)+0)))))))) 0 rfl

theorem torus_surface : SurfaceCycle (loads torus.faces torusSign) := by
  intro h
  rw [← stokes1, pair_loads]
  exact poly_eq_of_norm
    (values [h (0,1),h (0,2),h (0,3),h (0,4),h (0,6),h (0,8),h (1,2),h (1,4),h (1,5),
      h (1,6),h (1,7),h (2,3),h (2,5),h (2,7),h (2,8),h (3,4),h (3,5),h (3,6),h (3,7),
      h (4,5),h (4,7),h (4,8),h (5,6),h (5,8),h (6,7),h (6,8),h (7,8)])
    (1*(var 0+var 7-var 3)+
      (-1*(var 0+var 9-var 4)+
      (-1*(var 2+var 15-var 3)+
      (-1*(var 1+var 11-var 2)+
      (1*(var 1+var 14-var 5)+
      (-1*(var 4+var 25-var 5)+
      (-1*(var 7+var 19-var 8)+
      (1*(var 6+var 12-var 8)+
      (-1*(var 6+var 13-var 10)+
      (1*(var 9+var 24-var 10)+
      (1*(var 11+var 16-var 12)+
      (1*(var 13+var 26-var 14)+
      (1*(var 15+var 20-var 18)+
      (-1*(var 16+var 22-var 17)+
      (-1*(var 17+var 24-var 18)+
      (1*(var 19+var 23-var 21)+
      (-1*(var 20+var 26-var 21)+
      (1*(var 22+var 25-var 23)+0)))))))))))))))))) 0 rfl

/-! ## Periods on the annulus and the torus

The three edges surrounding a missing triangle form a cycle even when
the triangle itself is absent from the face list. Support matters for
the non-filling assertion.
-/

def Supported (c : Chain I) (cells : List I) := OnChain (fun i => i ∈ cells) c

def Closed (faces : List Face) (h : Form Edge) := All (fun t => d1 h t = 0) faces

def CoClosed (m : Mesh) (h : Form Edge) :=
  All (fun v => mv m.edges (tr gradient) h v = 0) m.vertices

def ExactOn (edges : List Edge) (h : Form Edge) :=
  ∃ u, ∀ e, e ∈ edges → h e = d0 u e

def Bounds (faces : List Face) (c : Chain Edge) :=
  ∃ s, Supported s faces ∧ Equivalent (b2 s) c

def loop3 (a b c : Nat) := b2 [((a,b,c),1)]

theorem loop_period (a b c : Nat) (h : Form Edge) :
    pair (loop3 a b c) h = d1 h (a,b,c) :=
  (stokes1 _ h).symm.trans (pair_single _ _)

theorem loop_cycle (a b c : Nat) : Cycle (loop3 a b c) := chain_nilpotent _

theorem supported_restriction {c : Chain I} {cells : List I} {p : I → Prop}
    (s : Supported c cells) (h : ∀ i, i ∈ cells → p i) : OnChain p c := by
  induction c with
  | nil => exact True.intro
  | cons t c ih => exact ⟨h t.1 s.1,ih s.2⟩

theorem exact_zero_period {c : Chain Edge} {h : Form Edge} {edges : List Edge}
    (s : Supported c edges) (z : Cycle c) (e : ExactOn edges h) : pair c h = 0 := by
  obtain ⟨u,hu⟩ := e
  exact (pair_agree (supported_restriction s hu)).trans (potential_period z u)

theorem closed_zero_flux {faces : List Face} {c : Chain Edge} {h : Form Edge}
    (cl : Closed faces h) (b : Bounds faces c) : pair c h = 0 := by
  obtain ⟨s,hs,e⟩ := b
  rw [← e, ← stokes1]
  exact pair_vanish (supported_restriction hs (fun _ m => all_mem cl m))

theorem de_rham_obstruction {m : Mesh} {c : Chain Edge} {h : Form Edge}
    (s : Supported c m.edges) (z : Cycle c) (cl : Closed m.faces h) (p : pair c h ≠ 0) :
    ¬ ExactOn m.edges h ∧ ¬ Bounds m.faces c :=
  ⟨fun e => p (exact_zero_period s z e),fun b => p (closed_zero_flux cl b)⟩

private theorem support_test [DecidableEq I] {c : Chain I} {cells : List I}
    (h : check (fun t => present t.1 cells) c = true) : Supported c cells := by
  induction c with
  | nil => exact True.intro
  | cons t c ih =>
    have u := split_check (a := present t.1 cells) (b := check (fun t : I × Int => present t.1 cells) c) h
    exact ⟨mem_present u.1,ih u.2⟩

def step3 (a b : Nat) : Int := if a = b then 0 else if (a+1)%3 = b then 1 else -1
def along (e : Edge) := step3 (e.1%3) (e.2%3)
def across (e : Edge) := step3 (e.1/3) (e.2/3)

def meridian := loop3 0 1 2
def longitude := loop3 0 3 6

def cylinder : Chain Face :=
  [((0,1,4),1),((0,3,4),-1),((1,2,5),1),((1,4,5),-1),((0,2,3),-1),((2,3,5),1)]

def outerRim := loop3 3 4 5

theorem annulus_sheet : Supported cylinder annulus.faces := support_test rfl

theorem annulus_boundary : Equivalent (b2 cylinder ++ outerRim) meridian := by
  intro h
  rw [pair_join, ← stokes1]
  unfold outerRim meridian
  rw [loop_period, loop_period]
  exact poly_eq_of_norm
    (values [h (0,1),h (0,2),h (0,3),h (0,4),h (1,2),h (1,4),h (1,5),
      h (2,3),h (2,5),h (3,4),h (3,5),h (4,5)])
    ((1*(var 0+var 5-var 3)+(-1*(var 2+var 9-var 3)+
      (1*(var 4+var 8-var 6)+(-1*(var 5+var 11-var 6)+
      (-1*(var 1+var 7-var 2)+(1*(var 7+var 10-var 8)+0))))))+(var 9+var 11-var 10))
    (var 0+var 4-var 1) rfl

theorem rim_transport {h : Form Edge} (cl : Closed annulus.faces h) :
    pair meridian h = pair outerRim h := by
  have z : pair (b2 cylinder) h = 0 :=
    closed_zero_flux cl ⟨cylinder,annulus_sheet,fun _ => rfl⟩
  rw [← annulus_boundary, pair_join, z, izero_add]

def winding := gap (times 2 along) across

theorem annulus_harmonic : Closed annulus.faces winding ∧ CoClosed annulus winding :=
  ⟨checked_zero rfl,checked_zero rfl⟩

theorem annulus_periods : pair meridian winding = 6 ∧ pair outerRim winding = 6 :=
  ⟨rfl,(rim_transport annulus_harmonic.1).symm.trans rfl⟩

theorem annulus_obstruction : ¬ ExactOn annulus.edges winding ∧ ¬ Bounds annulus.faces meridian :=
  de_rham_obstruction (m := annulus) (c := meridian) (support_test rfl)
    (loop_cycle _ _ _) annulus_harmonic.1 (by decide)

theorem annulus_energy : dot annulus.edges winding winding = 30 := rfl

theorem torus_meridian_harmonic : Closed torus.faces along ∧ CoClosed torus along :=
  ⟨checked_zero rfl,checked_zero rfl⟩

theorem torus_longitude_harmonic : Closed torus.faces across ∧ CoClosed torus across :=
  ⟨checked_zero rfl,checked_zero rfl⟩

theorem torus_period_matrix :
    (pair meridian along,pair meridian across,pair longitude along,pair longitude across) =
    (3,0,0,3) := rfl

theorem torus_meridian_obstruction : ¬ ExactOn torus.edges along ∧ ¬ Bounds torus.faces meridian :=
  de_rham_obstruction (m := torus) (c := meridian) (support_test rfl)
    (loop_cycle _ _ _) torus_meridian_harmonic.1 (by decide)

theorem torus_longitude_obstruction : ¬ ExactOn torus.edges across ∧ ¬ Bounds torus.faces longitude :=
  de_rham_obstruction (m := torus) (c := longitude) (support_test rfl)
    (loop_cycle _ _ _) torus_longitude_harmonic.1 (by decide)

def torusField (a b : Int) := plus (times a along) (times b across)

theorem meridian_reads (a b : Int) : pair meridian (torusField a b) = 3*a := by
  unfold torusField plus times
  rw [pair_sum, pair_weight, pair_weight]
  change a*3+b*0 = 3*a
  rw [imul_zero, iadd_zero, imul_comm]

theorem longitude_reads (a b : Int) : pair longitude (torusField a b) = 3*b := by
  unfold torusField plus times
  rw [pair_sum, pair_weight, pair_weight]
  change a*0+b*3 = 3*b
  rw [imul_zero, izero_add, imul_comm]

theorem torus_classes_independent {a b : Int} (h : ExactOn torus.edges (torusField a b)) :
    a = 0 ∧ b = 0 := by
  have u := exact_zero_period (c := meridian) (support_test rfl) (loop_cycle _ _ _) h
  have v := exact_zero_period (c := longitude) (support_test rfl) (loop_cycle _ _ _) h
  rw [meridian_reads] at u
  rw [longitude_reads] at v
  have k : (3 : Int) ≠ 0 := by decide
  exact ⟨imul_cancel_ne_zero_af k (u.trans (imul_zero _).symm),
    imul_cancel_ne_zero_af k (v.trans (imul_zero _).symm)⟩

theorem torus_cycles_independent {a b : Int}
    (h : Bounds torus.faces (scale a meridian ++ scale b longitude)) :
    a = 0 ∧ b = 0 := by
  have u := closed_zero_flux torus_meridian_harmonic.1 h
  have v := closed_zero_flux torus_longitude_harmonic.1 h
  rw [pair_join, pair_scale, pair_scale] at u v
  change a*3+b*0 = 0 at u
  change a*0+b*3 = 0 at v
  rw [imul_zero, iadd_zero, imul_comm] at u
  rw [imul_zero, izero_add, imul_comm] at v
  have k : (3 : Int) ≠ 0 := by decide
  exact ⟨imul_cancel_ne_zero_af k (u.trans (imul_zero _).symm),
    imul_cancel_ne_zero_af k (v.trans (imul_zero _).symm)⟩

theorem torus_gram :
    (dot torus.edges along along,dot torus.edges across across,dot torus.edges along across) =
      (18,18,9) := rfl

theorem torus_metric (a b : Int) :
    dot torus.edges (torusField a b) (torusField a b) = 18*(a*a+a*b+b*b) := by
  rw [← inner_unit]
  change energy torus.edges (fun _ => 1) (plus (times a along) (times b across)) = _
  rw [energy_sum, energy_scale, energy_scale, inner_scale, inner_flip, inner_scale]
  unfold energy
  rw [inner_unit, inner_unit, inner_unit]
  change a*a*18 + b*b*18 + 2*(b*(a*9)) = _
  exact poly_eq_of_norm (values [a,b]) (var 0*var 0*18+var 1*var 1*18+2*(var 1*(var 0*9)))
    (18*(var 0*var 0+var 0*var 1+var 1*var 1)) rfl

/-! ## The six-vertex projective plane

The loop 013 does not bound a face. A signed sum of all ten triangles
fills it twice. The test cochain has curl two on 135 and zero elsewhere,
so every integral boundary has even period, whereas 013 has period one.
-/

def projectiveSheet : Chain Face :=
  [((0,1,2),1),((0,2,3),1),((0,3,4),-1),((0,4,5),-1),((0,1,5),1),
   ((1,2,4),-1),((1,3,4),1),((1,3,5),1),((2,3,5),-1),((2,4,5),1)]

def projectiveFaces := projectiveSheet.map Prod.fst

def projectiveEdges : List Edge :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),
   (3,4),(3,5),(4,5)]

def crosscap := loop3 0 1 3

def parityTest (e : Edge) : Int :=
  if present e [(1,3),(1,4),(2,4),(2,5),(3,5)] then 1 else 0

def exceptional (t : Face) : Int := if t = (1,3,5) then 1 else 0

theorem projective_incidence :
    All (fun e => total projectiveFaces (fun t => incidence e t * incidence e t) = 2)
      projectiveEdges := by
  repeat' first | exact True.intro | rfl | constructor

theorem projective_euler :
    (6 : Int) - projectiveEdges.length + projectiveFaces.length = 1 := rfl

theorem projective_loop : Cycle crosscap ∧ Supported crosscap projectiveEdges :=
  ⟨loop_cycle _ _ _,support_test rfl⟩

theorem projective_double : Equivalent (b2 projectiveSheet) (scale 2 crosscap) := by
  intro h
  unfold crosscap
  rw [← stokes1, pair_scale, loop_period]
  exact poly_eq_of_norm
    (values [h (0,1),h (0,2),h (0,3),h (0,4),h (0,5),h (1,2),h (1,3),h (1,4),h (1,5),
      h (2,3),h (2,4),h (2,5),h (3,4),h (3,5),h (4,5)])
    (1*(var 0+var 5-var 1)+
      (1*(var 1+var 9-var 2)+
      (-1*(var 2+var 12-var 3)+
      (-1*(var 3+var 14-var 4)+
      (1*(var 0+var 8-var 4)+
      (-1*(var 5+var 10-var 7)+
      (1*(var 6+var 12-var 7)+
      (1*(var 6+var 13-var 8)+
      (-1*(var 9+var 13-var 11)+
      (1*(var 10+var 14-var 11)+0))))))))))
    (2*(var 0+var 6-var 2)) rfl

theorem projective_double_bounds : Bounds projectiveFaces (scale 2 crosscap) :=
  ⟨projectiveSheet,support_test rfl,projective_double⟩

theorem projective_even_curl :
    All (fun t => d1 parityTest t = 2*exceptional t) projectiveFaces := by
  repeat' first | exact True.intro | rfl | constructor

theorem projective_odd_period : pair crosscap parityTest = 1 := rfl

theorem even_stokes {s : Chain Face} {h : Form Edge} {f : Form Face}
    (p : OnChain (fun t => d1 h t = 2*f t) s) :
    pair (b2 s) h = 2 * pair s f := by
  rw [← stokes1]
  exact (pair_agree p).trans (pair_weight _ _ _)

theorem projective_period {c : Chain Edge} (h : Bounds projectiveFaces c) :
    ∃ k : Int, pair c parityTest = 2*k := by
  obtain ⟨s,hs,e⟩ := h
  refine ⟨pair s exceptional,?_⟩
  rw [← e]
  exact even_stokes (supported_restriction hs (fun _ m => all_mem projective_even_curl m))

private theorem twice_ne_one (k : Int) : 2*k ≠ 1 := by
  rw [itwo_mul]
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact Int.zero_ne_one
    | succ n =>
      intro h
      have r : n.succ+n.succ = 1 := Int.ofNat.inj h
      have u : n.succ+n = 0 := Nat.succ.inj r
      rw [Nat.succ_add] at u
      cases u
  | negSucc n =>
    intro h
    cases h

theorem projective_nonboundary : ¬ Bounds projectiveFaces crosscap := by
  intro h
  obtain ⟨k,hk⟩ := projective_period h
  exact twice_ne_one k (hk.symm.trans projective_odd_period)

theorem projective_odd_multiple (n : Int) :
    ¬ Bounds projectiveFaces (scale (2*n+1) crosscap) := by
  intro h
  obtain ⟨k,hk⟩ := projective_period h
  rw [pair_scale, projective_odd_period, imul_one] at hk
  apply twice_ne_one (k-n)
  rw [imul_sub, ← hk, iadd_comm (2*n), Int.sub_eq_add_neg, iadd_assoc, iadd_neg_right, iadd_zero]

theorem projective_even_multiple (n : Int) :
    Equivalent (b2 (scale n projectiveSheet)) (scale (2*n) crosscap) := by
  intro h
  rw [boundary_scale n projectiveSheet, pair_scale, projective_double, pair_scale, pair_scale,
    ← imul_assoc, imul_comm n]

theorem torsion_invisible {faces : List Face} {c : Chain Edge} {h : Form Edge}
    (b : Bounds faces (scale 2 c)) (cl : Closed faces h) : pair c h = 0 := by
  have t := closed_zero_flux cl b
  rw [pair_scale] at t
  exact imul_cancel_ne_zero_af (by decide : (2 : Int) ≠ 0) (t.trans (imul_zero _).symm)

theorem projective_integral_period {h : Form Edge} (cl : Closed projectiveFaces h) :
    pair crosscap h = 0 := torsion_invisible projective_double_bounds cl

theorem projective_no_lift :
    ¬ ∃ h f : Form Edge, Closed projectiveFaces h ∧
      (∀ e, e ∈ projectiveEdges → parityTest e = h e + 2*f e) := by
  rintro ⟨h,f,cl,hf⟩
  have p := pair_agree (f := parityTest) (g := plus h (times 2 f))
    (supported_restriction projective_loop.2 hf)
  unfold plus times at p
  rw [pair_sum, projective_integral_period cl, izero_add, pair_weight] at p
  exact twice_ne_one _ (p.symm.trans projective_odd_period)

theorem projective_no_half_filling :
    ¬ ∃ s, Supported s projectiveFaces ∧ Equivalent (scale 2 (b2 s)) (b2 projectiveSheet) := by
  rintro ⟨s,hs,e⟩
  apply projective_nonboundary
  exact ⟨s,hs,cancel_double (fun h => (e h).trans (projective_double h))⟩

end ExactCert6.Hodge
