-- SPDX-License-Identifier: Apache-2.0
import MixedPrecisionBitnetQloraCore

/-!
# Crystallographic reflections, spinors, Bell bounds and sums of powers

Reflections act on simple-root coordinates. The two unchanged input
coordinates of a local diagram computation carry all contributions
from the other nodes. The spinor matrices use Gaussian integers, with
factors of two cleared for the chiral projectors.
-/

namespace ExactCert9.Weyl
open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Local Coxeter relations inside an arbitrary diagram

Write a = −Cᵢⱼ and b = −Cⱼᵢ. The changes to the i,j coordinates
are x ↦ −x+ay+u and y ↦ bx−y+v. The offsets u and v depend only
on coordinates outside this pair. We store the first two rows of
the resulting four-by-four matrix, leaving u and v fixed.
-/

structure Row where
  x : Int
  y : Int
  u : Int
  v : Int

structure Action where
  fst : Row
  snd : Row

def rowAction (r : Row) (x y u v : Int) := r.x*x + r.y*y + r.u*u + r.v*v

def composeRow (r : Row) (s : Action) : Row :=
  ⟨r.x*s.fst.x + r.y*s.snd.x, r.x*s.fst.y + r.y*s.snd.y,
   r.x*s.fst.u + r.y*s.snd.u + r.u, r.x*s.fst.v + r.y*s.snd.v + r.v⟩

def comp (s t : Action) : Action := ⟨composeRow s.fst t, composeRow s.snd t⟩

def diag : Action := ⟨⟨1,0,0,0⟩, ⟨0,1,0,0⟩⟩
def left (a : Int) : Action := ⟨⟨-1,a,1,0⟩, ⟨0,1,0,0⟩⟩
def right (b : Int) : Action := ⟨⟨1,0,0,0⟩, ⟨b,-1,0,1⟩⟩

def power (s : Action) : Nat → Action
  | 0 => diag
  | n+1 => comp s (power s n)

def alternating (s t : Action) : Nat → Action
  | 0 => diag
  | n+1 => comp s (alternating t s n)

def determinant (s : Action) := s.fst.x*s.snd.y - s.fst.y*s.snd.x

theorem row_composition (r : Row) (s : Action) (x y u v : Int) :
    rowAction (composeRow r s) x y u v =
      rowAction r (rowAction s.fst x y u v) (rowAction s.snd x y u v) u v := by
  rcases r with ⟨a,b,c,d⟩
  rcases s with ⟨⟨e,f,g,h⟩, ⟨i,j,k,l⟩⟩
  exact poly_eq_of_norm (values [a, b, c, d, e, f, g, h, i, j, k, l, x, y, u, v])
      ((var 0*var 4 + var 1*var 8)*var 12 + (var 0*var 5 + var 1*var 9)*var 13 + (var 0*var 6 + var
        1*var 10 + var 2)*var 14 + (var 0*var 7 + var 1*var 11 + var 3)*var 15)
      (var 0*(var 4*var 12 + var 5*var 13 + var 6*var 14 + var 7*var 15) + var 1*(var 8*var 12 + var
        9*var 13 + var 10*var 14 + var 11*var 15) + var 2*var 14 + var 3*var 15) rfl

theorem comp_det (s t : Action) :
    determinant (comp s t) = determinant s * determinant t := by
  rcases s with ⟨⟨a,b,_,_⟩, ⟨c,d,_,_⟩⟩
  rcases t with ⟨⟨e,f,_,_⟩, ⟨g,h,_,_⟩⟩
  exact poly_eq_of_norm (values [a,b,c,d,e,f,g,h])
    ((var 0*var 4 + var 1*var 6)*(var 2*var 5 + var 3*var 7) -
      (var 0*var 5 + var 1*var 7)*(var 2*var 4 + var 3*var 6))
    ((var 0*var 3 - var 1*var 2)*(var 4*var 7 - var 5*var 6)) rfl

theorem left_involution (a : Int) : comp (left a) (left a) = diag := by
  change Action.mk ⟨(-1)*(-1)+a*0, (-1)*a+a*1, (-1)*1+a*0+1, (-1)*0+a*0+0⟩
    ⟨0*(-1)+1*0, 0*a+1*1, 0*1+1*0+0, 0*0+1*0+0⟩ = diag
  rw [imul_zero a, imul_one a, ineg_mul 1 a, ione_mul a, iadd_neg_left, izero_mul a]
  rfl

theorem right_involution (b : Int) : comp (right b) (right b) = diag := by
  change Action.mk ⟨1*1+0*b, 1*0+0*(-1), 1*0+0*0+0, 1*0+0*1+0⟩
    ⟨b*1+(-1)*b, b*0+(-1)*(-1), b*0+(-1)*0+0, b*0+(-1)*1+1⟩ = diag
  rw [izero_mul b, imul_one b, ineg_mul 1 b, ione_mul b, iadd_neg_right, imul_zero b]
  rfl

theorem left_reverses_orientation (a : Int) :
    determinant (left a) = -1 :=
  poly_eq_of_norm (values [a])
    ((-1)*1 - var 0*0)
    (-1) rfl

theorem right_reverses_orientation (b : Int) :
    determinant (right b) = -1 :=
  poly_eq_of_norm (values [b])
    (1*(-1) - 0*var 0)
    (-1) rfl

theorem rotation_preserves_orientation (a b : Int) :
    determinant (comp (left a) (right b)) = 1 := by
  rw [comp_det, left_reverses_orientation, right_reverses_orientation]
  rfl

theorem rotation_trace (a b : Int) :
    (comp (left a) (right b)).fst.x + (comp (left a) (right b)).snd.y = a*b - 2 :=
  poly_eq_of_norm (values [a, b])
    ((-1)*1 + var 0*var 1 + (0*0 + 1*(-1)))
    (var 0*var 1 - 2) rfl

/-! The empty edge occurs at nonadjacent vertices. A single edge
covers A, D, E and the single bonds in B, C and F. A double edge
covers both orientations in B, C and F. The triple bond is G₂. -/

theorem unlinked_period : power (comp (left 0) (right 0)) 2 = diag := rfl

theorem unlinked_braid :
    alternating (left 0) (right 0) 2 = alternating (right 0) (left 0) 2 := rfl

theorem unlinked_exact_order :
    power (comp (left 0) (right 0)) 1 ≠ diag :=
  (fun h => (show (power (comp (left 0) (right 0)) 1).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h))

theorem single_period : power (comp (left 1) (right 1)) 3 = diag := rfl

theorem single_braid :
    alternating (left 1) (right 1) 3 = alternating (right 1) (left 1) 3 := rfl

theorem single_exact_order :
    power (comp (left 1) (right 1)) 1 ≠ diag ∧
    power (comp (left 1) (right 1)) 2 ≠ diag :=
  ⟨(fun h => (show (power (comp (left 1) (right 1)) 1).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h)),
   (fun h => (show (power (comp (left 1) (right 1)) 2).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h))⟩

theorem double_period : power (comp (left 2) (right 1)) 4 = diag := rfl

theorem double_braid :
    alternating (left 2) (right 1) 4 = alternating (right 1) (left 2) 4 := rfl

theorem double_exact_order :
    power (comp (left 2) (right 1)) 1 ≠ diag ∧
    power (comp (left 2) (right 1)) 2 ≠ diag ∧
    power (comp (left 2) (right 1)) 3 ≠ diag :=
  ⟨(fun h => (show (power (comp (left 2) (right 1)) 1).fst.y ≠ diag.fst.y by decide)
      (congrArg (fun s => s.fst.y) h)),
   (fun h => (show (power (comp (left 2) (right 1)) 2).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h)),
   (fun h => (show (power (comp (left 2) (right 1)) 3).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h))⟩

theorem double_dual :
    power (comp (left 1) (right 2)) 4 = diag ∧
    alternating (left 1) (right 2) 4 = alternating (right 2) (left 1) 4 := ⟨rfl, rfl⟩

theorem triple_period : power (comp (left 3) (right 1)) 6 = diag := rfl

theorem triple_braid :
    alternating (left 3) (right 1) 6 = alternating (right 1) (left 3) 6 := rfl

theorem triple_exact_order :
    power (comp (left 3) (right 1)) 1 ≠ diag ∧
    power (comp (left 3) (right 1)) 2 ≠ diag ∧
    power (comp (left 3) (right 1)) 3 ≠ diag ∧
    power (comp (left 3) (right 1)) 4 ≠ diag ∧
    power (comp (left 3) (right 1)) 5 ≠ diag :=
  ⟨(fun h => (show (power (comp (left 3) (right 1)) 1).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h)),
   (fun h => (show (power (comp (left 3) (right 1)) 2).fst.y ≠ diag.fst.y by decide)
      (congrArg (fun s => s.fst.y) h)),
   (fun h => (show (power (comp (left 3) (right 1)) 3).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h)),
   (fun h => (show (power (comp (left 3) (right 1)) 4).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h)),
   (fun h => (show (power (comp (left 3) (right 1)) 5).fst.x ≠ diag.fst.x by decide)
      (congrArg (fun s => s.fst.x) h))⟩

theorem triple_dual :
    power (comp (left 1) (right 3)) 6 = diag ∧
    alternating (left 1) (right 3) 6 = alternating (right 3) (left 1) 6 := ⟨rfl, rfl⟩

/-! ## Root lengths and rank-two forms

The form assigns squared lengths b and a to the simple roots.
The long to short squared-length ratio is the edge multiplicity
when the short root is normalized to one. -/

def form (a b x y : Int) := b*x*x - a*b*x*y + a*y*y

def pair (a b x y z w : Int) := 2*b*x*z - a*b*(x*w+y*z) + 2*a*y*w

def cartan2 (a b : Int) := 2*2 - a*b

theorem simple_lengths_left (a b : Int) :
    form a b 1 0 = b :=
  poly_eq_of_norm (values [a, b])
    (var 1*(1)*(1) - var 0*var 1*(1)*(0) + var 0*(0)*(0))
    (var 1) rfl

theorem simple_lengths_right (a b : Int) :
    form a b 0 1 = a :=
  poly_eq_of_norm (values [a, b])
    (var 1*(0)*(0) - var 0*var 1*(0)*(1) + var 0*(1)*(1))
    (var 0) rfl

theorem obtuse_pairing (a b : Int) :
    pair a b 1 0 0 1 = -(a*b) :=
  poly_eq_of_norm (values [a, b])
    (2*var 1*(1)*(0) - var 0*var 1*((1)*(1)+(0)*(0)) + 2*var 0*(0)*(1))
    (-(var 0*var 1)) rfl

theorem pair_symmetric (a b x y z w : Int) :
    pair a b x y z w = pair a b z w x y :=
  poly_eq_of_norm (values [a, b, x, y, z, w])
    (2*var 1*(var 2)*(var 4) - var 0*var 1*((var 2)*(var 5)+(var 3)*(var 4)) + 2*var 0*(var 3)*(var
      5))
    (2*var 1*(var 4)*(var 2) - var 0*var 1*((var 4)*(var 3)+(var 5)*(var 2)) + 2*var 0*(var 5)*(var
      3)) rfl

theorem polarization (a b x y z w : Int) :
    form a b (x+z) (y+w) - form a b x y - form a b z w = pair a b x y z w :=
  poly_eq_of_norm (values [a, b, x, y, z, w])
    (var 1*(var 2+var 4)*(var 2+var 4) - var 0*var 1*(var 2+var 4)*(var 3+var 5) + var 0*(var 3+var
      5)*(var 3+var 5) - (var 1*(var 2)*(var 2) - var 0*var 1*(var 2)*(var 3) + var 0*(var 3)*(var
      3)) - (var 1*(var 4)*(var 4) - var 0*var 1*(var 4)*(var 5) + var 0*(var 5)*(var 5)))
    (2*var 1*(var 2)*(var 4) - var 0*var 1*((var 2)*(var 5)+(var 3)*(var 4)) + 2*var 0*(var 3)*(var
      5)) rfl

theorem left_isometry (a b x y : Int) :
    form a b (a*y-x) y = form a b x y :=
  poly_eq_of_norm (values [a, b, x, y])
    (var 1*(var 0*var 3-var 2)*(var 0*var 3-var 2) - var 0*var 1*(var 0*var 3-var 2)*(var 3) + var
      0*(var 3)*(var 3))
    (var 1*(var 2)*(var 2) - var 0*var 1*(var 2)*(var 3) + var 0*(var 3)*(var 3)) rfl

theorem right_isometry (a b x y : Int) :
    form a b x (b*x-y) = form a b x y :=
  poly_eq_of_norm (values [a, b, x, y])
    (var 1*(var 2)*(var 2) - var 0*var 1*(var 2)*(var 1*var 2-var 3) + var 0*(var 1*var 2-var 3)*(var
      1*var 2-var 3))
    (var 1*(var 2)*(var 2) - var 0*var 1*(var 2)*(var 3) + var 0*(var 3)*(var 3)) rfl

theorem coroot_projection_left (a b x y : Int) :
    pair a b x y 1 0 = b*(2*x-a*y) :=
  poly_eq_of_norm (values [a, b, x, y])
    (2*var 1*(var 2)*(1) - var 0*var 1*((var 2)*(0)+(var 3)*(1)) + 2*var 0*(var 3)*(0))
    (var 1*(2*var 2-var 0*var 3)) rfl

theorem coroot_projection_right (a b x y : Int) :
    pair a b x y 0 1 = a*(2*y-b*x) :=
  poly_eq_of_norm (values [a, b, x, y])
    (2*var 1*(var 2)*(0) - var 0*var 1*((var 2)*(1)+(var 3)*(0)) + 2*var 0*(var 3)*(1))
    (var 0*(2*var 3-var 1*var 2)) rfl

theorem gram_determinant (a b : Int) :
    (2*b)*(2*a) - (a*b)*(a*b) = a*b*cartan2 a b :=
  poly_eq_of_norm (values [a, b])
    ((2*var 1)*(2*var 0) - (var 0*var 1)*(var 0*var 1))
    (var 0*var 1*(2*2-var 0*var 1)) rfl

theorem complete_square (a b x y : Int) :
    4*form a b x y = b*sq (2*x-a*y) + a*cartan2 a b*y*y :=
  poly_eq_of_norm (values [a, b, x, y])
    (4*(var 1*(var 2)*(var 2) - var 0*var 1*(var 2)*(var 3) + var 0*(var 3)*(var 3)))
    (var 1*((2*var 2-var 0*var 3)*(2*var 2-var 0*var 3)) + var 0*(2*2-var 0*var 1)*var 3*var 3) rfl

theorem area_identity (a b x y z w : Int) :
    4*form a b x y*form a b z w - sq (pair a b x y z w) =
      a*b*cartan2 a b*sq (x*w-y*z) :=
  poly_eq_of_norm (values [a, b, x, y, z, w])
    (4*(var 1*(var 2)*(var 2) - var 0*var 1*(var 2)*(var 3) + var 0*(var 3)*(var 3))*(var 1*(var
      4)*(var 4) - var 0*var 1*(var 4)*(var 5) + var 0*(var 5)*(var 5)) - (2*var 1*(var 2)*(var 4) -
      var 0*var 1*((var 2)*(var 5)+(var 3)*(var 4)) + 2*var 0*(var 3)*(var 5))*(2*var 1*(var 2)*(var
      4) - var 0*var 1*((var 2)*(var 5)+(var 3)*(var 4)) + 2*var 0*(var 3)*(var 5)))
    (var 0*var 1*(2*2-var 0*var 1)*((var 2*var 5-var 3*var 4)*(var 2*var 5-var 3*var 4))) rfl

theorem form_nonnegative {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 ≤ cartan2 a b) (x y : Int) : 0 ≤ form a b x y := by
  have g : 0 ≤ 4*form a b x y := by
    rw [complete_square, imul_assoc (a*cartan2 a b)]
    exact ile_add_nonneg (imul_nonneg_af hb (isq_nonneg_af _))
      (imul_nonneg_af (imul_nonneg_af ha h) (isq_nonneg_af _))
  rcases ile_total 0 (form a b x y) with e|e
  · exact e
  · have h0 := imul_le_left (show (0 : Int) ≤ 4 by decide) e
    have z := imul_cancel_ne_zero_af (show (4 : Int) ≠ 0 by decide)
      (ile_antisymm h0 (by rw [imul_zero]; exact g))
    rw [z]
    exact ile_refl_af _

theorem A2_highest_root : form 1 1 1 1 = 1*form 1 1 1 0 := rfl

theorem B2_highest_root : form 2 1 2 1 = 2*form 2 1 1 0 := rfl

theorem G2_highest_root : form 3 1 3 2 = 3*form 3 1 1 0 := rfl

theorem affine_norm (x y : Int) :
    form 2 2 x y = 2*sq (x-y) :=
  poly_eq_of_norm (values [x, y])
    (2*var 0*var 0 - 2*2*var 0*var 1 + 2*var 1*var 1)
    (2*((var 0-var 1)*(var 0-var 1))) rfl

theorem indefinite_root : form 5 1 2 1 < 0 := by decide

/-! ## Cartan determinants on trees

A node has diagonal 2. Each edge carries Cᵢⱼ Cⱼᵢ. In the
Leibniz expansion on a tree, every contributing cycle has length
one or two. Splitting matchings according to the presence of the
joining edge gives the determinant and its root-deleted minor.
The empty diagram has determinant one and deleted minor zero.
-/

inductive Diagram where
  | empty
  | node
  | join (weight : Int) (base branch : Diagram)

open Diagram

def minors : Diagram → Int × Int
  | empty => (1,0)
  | node => (2,1)
  | join w r s =>
    let (d,u) := minors r
    let (e,v) := minors s
    (d*e - w*u*v, u*e)

def det (d : Diagram) := (minors d).1
def cut (d : Diagram) := (minors d).2

theorem join_symmetry (w : Int) (r s : Diagram) :
    det (join w r s) = det (join w s r) := by
  change det r*det s - w*cut r*cut s = det s*det r - w*cut s*cut r
  rw [imul_comm (det r), imul_assoc, imul_assoc w (cut s), imul_comm (cut r)]

theorem disconnected_product (r s : Diagram) :
    det (join 0 r s) = det r * det s := by
  change det r * det s - 0*cut r*cut s = _
  rw [izero_mul, izero_mul]
  exact iadd_zero _

theorem leaf_expansion (w : Int) (r : Diagram) :
    det (join w node r) = 2*det r - w*cut r := by
  change 2*det r - w*1*cut r = _
  rw [imul_one]

theorem prune_leaf (w : Int) (r : Diagram) :
    cut (join w node r) = det r := ione_mul _

def chain : Nat → Diagram
  | 0 => empty
  | n+1 => join 1 node (chain n)

theorem chain_recurrence (n : Nat) :
    det (chain (n+2)) = 2*det (chain (n+1)) - det (chain n) := by
  change det (join 1 node (join 1 node (chain n))) = _
  rw [leaf_expansion, ione_mul, prune_leaf]
  rfl

theorem chain_minors (n : Nat) :
    minors (chain n) = (Int.ofNat n + 1, Int.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (2*(minors (chain n)).1 - 1*1*(minors (chain n)).2,
      1*(minors (chain n)).1) = _
    rw [ih]
    apply Prod.ext
    · exact poly_eq_of_norm (values [Int.ofNat n])
        (2*(var 0+1) - 1*1*var 0) (var 0+1+1) rfl
    · exact ione_mul _

theorem det_A (n : Nat) : det (chain n) = Int.ofNat n + 1 :=
  congrArg Prod.fst (chain_minors n)

theorem endpoint_minor (n : Nat) : cut (chain n) = Int.ofNat n :=
  congrArg Prod.snd (chain_minors n)

theorem weighted_chain (w : Int) (n : Nat) :
    det (join w node (chain n)) = 2 + (2-w)*Int.ofNat n := by
  rw [leaf_expansion, det_A, endpoint_minor]
  exact poly_eq_of_norm (values [w, Int.ofNat n]) (2*(var 1+1)-var 0*var 1)
    (2+(2-var 0)*var 1) rfl

theorem det_BC (n : Nat) : det (join 2 node (chain n)) = 2 := by
  rw [weighted_chain, isub_self, izero_mul, iadd_zero]

theorem central_bond (w : Int) (m n : Nat) :
    det (join w (chain m) (chain n)) =
      (Int.ofNat m+1)*(Int.ofNat n+1) - w*Int.ofNat m*Int.ofNat n := by
  change det (chain m)*det (chain n) - w*cut (chain m)*cut (chain n) = _
  rw [det_A, det_A, endpoint_minor, endpoint_minor]

theorem det_F4 : det (join 2 (chain 2) (chain 2)) = 1 := rfl

theorem det_G2 : det (join 3 node node) = 1 := rfl

theorem adjacent_double_bonds (n : Nat) : det (join 2 node (join 2 node (chain n))) =
    4 - 2*(Int.ofNat n+1) := by
  rw [leaf_expansion, det_BC, prune_leaf, det_A]
  rfl

def star (p q r : Nat) : Diagram :=
  join 1 (join 1 (join 1 node (chain p)) (chain q)) (chain r)

theorem star_determinant (p q r : Nat) :
    det (star p q r) = 2 + Int.ofNat p + Int.ofNat q + Int.ofNat r -
      Int.ofNat p*Int.ofNat q*Int.ofNat r := by
  change ((2*det (chain p) - 1*1*cut (chain p))*det (chain q) -
    1*(1*det (chain p))*cut (chain q))*det (chain r) -
    1*(1*det (chain p)*det (chain q))*cut (chain r) = _
  rw [det_A, det_A, det_A, endpoint_minor, endpoint_minor, endpoint_minor]
  exact poly_eq_of_norm (values [Int.ofNat p, Int.ofNat q, Int.ofNat r])
    (((2*(var 0+1) - 1*1*var 0)*(var 1+1) - 1*(1*(var 0+1))*var 1)*(var 2+1)
      - 1*(1*(var 0+1)*(var 1+1))*var 2) (2+var 0+var 1+var 2-var 0*var 1*var 2) rfl

theorem star_minor (p q r : Nat) :
    cut (star p q r) = (Int.ofNat p+1)*(Int.ofNat q+1)*(Int.ofNat r+1) := by
  change 1*det (chain p)*det (chain q)*det (chain r) = _
  rw [ione_mul, det_A, det_A, det_A]

theorem star_symmetry (p q r : Nat) : det (star p q r) = det (star q p r) := by
  rw [star_determinant, star_determinant, iadd_assoc 2, iadd_assoc 2 (Int.ofNat q),
    iadd_comm (Int.ofNat p) (Int.ofNat q), imul_comm (Int.ofNat p) (Int.ofNat q)]

-- Dₙ has final arm of length n−3. The formula extends down to D₃ = A₃.
theorem det_D (r : Nat) : det (star 1 1 r) = 4 := by
  rw [star_determinant]
  exact poly_eq_of_norm (values [Int.ofNat r]) (2+1+1+var 0 - 1*1*var 0) 4 rfl

-- Eₙ has final arm of length n−4.
theorem det_E (r : Nat) : det (star 1 2 r) = 5 - Int.ofNat r := by
  rw [star_determinant]
  exact poly_eq_of_norm (values [Int.ofNat r]) (2+1+2+var 0 - 1*2*var 0) (5-var 0) rfl

theorem det_E6 : det (star 1 2 2) = 3 := rfl

theorem det_E7 : det (star 1 2 3) = 2 := rfl

theorem det_E8 : det (star 1 2 4) = 1 := rfl

theorem det_E9 : det (star 1 2 5) = 0 := rfl

theorem det_E10 : det (star 1 2 6) = -1 := rfl

theorem affine_E6 : det (star 2 2 2) = 0 := rfl

theorem affine_E7 : det (star 1 3 3) = 0 := rfl

theorem hyperbolic_tail (n : Nat) : det (star 1 2 (n+6)) < 0 := by
  rw [det_E]
  apply lt_of_gap
  have h : 0 - (5 - Int.ofNat (n+6)) = Int.ofNat n + 1 :=
    poly_eq_of_norm (values [Int.ofNat n]) (0 - (5 - (var 0+6))) (var 0+1) rfl
  rw [h]
  exact ilt_add_nonneg_pos (ile_nonneg_ofNat _) (by decide)

-- Coordinates start at the central node. The arms are listed from the center out.
def E9Kernel (o a b c d e f g h : Int) :=
  2*o = a+b+d ∧ 2*a = o ∧ 2*b = o+c ∧ 2*c = b ∧
  2*d = o+e ∧ 2*e = d+f ∧ 2*f = e+g ∧ 2*g = f+h ∧ 2*h = g

theorem primitive_null_root : E9Kernel 6 3 4 2 5 4 3 2 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem affine_nullity_one {o a b c d e f g h : Int} (k : E9Kernel o a b c d e f g h) :
    o = 6*h ∧ a = 3*h ∧ b = 4*h ∧ c = 2*h ∧ d = 5*h ∧ e = 4*h ∧ f = 3*h ∧ g = 2*h := by
  obtain ⟨_,ha,hb,hc,hd,he,hf,hg,hh⟩ := k
  have eg := hh.symm
  have ef : f = 3*h := by
    rw [eg] at hg
    exact iadd_right_cancel (hg.symm.trans (poly_eq_of_norm (values [h])
      (2*(2*var 0)) (3*var 0+var 0) rfl))
  have ee : e = 4*h := by
    rw [ef,eg] at hf
    exact iadd_right_cancel (hf.symm.trans (poly_eq_of_norm (values [h])
      (2*(3*var 0)) (4*var 0+2*var 0) rfl))
  have ed : d = 5*h := by
    rw [ee,ef] at he
    exact iadd_right_cancel (he.symm.trans (poly_eq_of_norm (values [h])
      (2*(4*var 0)) (5*var 0+3*var 0) rfl))
  have eo : o = 6*h := by
    rw [ed,ee] at hd
    exact iadd_right_cancel (hd.symm.trans (poly_eq_of_norm (values [h])
      (2*(5*var 0)) (6*var 0+4*var 0) rfl))
  have ea : a = 3*h := by
    rw [eo] at ha
    exact imul_cancel_ne_zero_af (show (2 : Int) ≠ 0 by decide)
      (ha.trans (poly_eq_of_norm (values [h]) (6*var 0) (2*(3*var 0)) rfl))
  have ec : c = 2*h := by
    rw [← hc,eo] at hb
    apply imul_cancel_ne_zero_af (show (3 : Int) ≠ 0 by decide)
    apply iadd_right_cancel (k := c)
    exact (poly_eq_of_norm (values [c]) (3*var 0+var 0) (2*(2*var 0)) rfl).trans
      (hb.trans (poly_eq_of_norm (values [h,c]) (6*var 0+var 1) (3*(2*var 0)+var 1) rfl))
  exact ⟨eo,ea,by rw [← hc,ec]; exact (imul_assoc 2 2 h).symm,ec,ed,ee,ef,eg⟩

theorem multiples_of_null_root (h : Int) :
    E9Kernel (6*h) (3*h) (4*h) (2*h) (5*h) (4*h) (3*h) (2*h) h := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact poly_eq_of_norm (values [h]) (2*(6*var 0)) (3*var 0+4*var 0+5*var 0) rfl
  · exact (imul_assoc 2 3 h).symm
  · exact poly_eq_of_norm (values [h]) (2*(4*var 0)) (6*var 0+2*var 0) rfl
  · exact (imul_assoc 2 2 h).symm
  · exact poly_eq_of_norm (values [h]) (2*(5*var 0)) (6*var 0+4*var 0) rfl
  · exact poly_eq_of_norm (values [h]) (2*(4*var 0)) (5*var 0+3*var 0) rfl
  · exact poly_eq_of_norm (values [h]) (2*(3*var 0)) (4*var 0+2*var 0) rfl
  · exact poly_eq_of_norm (values [h]) (2*(2*var 0)) (3*var 0+var 0) rfl

end ExactCert9.Weyl

namespace ExactCert9.Dirac

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## Explicit Gaussian integer matrices

For the metric (−,+,+,+), take J⊗I, X⊗I, Z⊗X, Z⊗Z,
where J = ZX, X exchanges coordinates and Z = diag(1,−1).
Multiplication by i on all four generators reverses the signature.
-/

abbrev G := Int × Int

def plus (a b : G) : G := (a.1+b.1, a.2+b.2)
def times (a b : G) : G := (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)
def bar (a : G) : G := (a.1,-a.2)
def ii : G := (0,1)

structure Four (α : Type) where
  a : α
  b : α
  c : α
  d : α

abbrev Vector := Four G
abbrev Matrix := Four Vector

def map {α β : Type} (f : α → β) (p : Four α) : Four β := ⟨f p.a, f p.b, f p.c, f p.d⟩

def vplus (p q : Vector) : Vector :=
  ⟨plus p.a q.a, plus p.b q.b, plus p.c q.c, plus p.d q.d⟩

def inner (p q : Vector) : G :=
  plus (plus (times p.a q.a) (times p.b q.b)) (plus (times p.c q.c) (times p.d q.d))

def add (p q : Matrix) : Matrix :=
  ⟨vplus p.a q.a, vplus p.b q.b, vplus p.c q.c, vplus p.d q.d⟩

def scale (z : G) (p : Matrix) : Matrix := map (map (times z)) p
def mulI := scale ii
def neg := scale (-1,0)
def tr (p : Matrix) := plus (plus p.a.a p.b.b) (plus p.c.c p.d.d)
def transpose (p : Matrix) : Matrix :=
  ⟨map Four.a p, map Four.b p, map Four.c p, map Four.d p⟩
def dagger (p : Matrix) := map (map bar) (transpose p)
def mul (p q : Matrix) : Matrix := map (fun r => map (inner r) (transpose q)) p

def comm (p q : Matrix) := add (mul p q) (neg (mul q p))
def anti (p q : Matrix) := add (mul p q) (mul q p)

def row (a b c d : Int) : Vector := ⟨(a,0),(b,0),(c,0),(d,0)⟩

def id4 : Matrix :=
  ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 1 0, row 0 0 0 1⟩

def zero : Matrix := scale (0,0) id4

inductive Axis where
  | t | x | y | z

inductive Signature where
  | space | time

open Axis Signature

/-! Small tables keep kernel reduction local. The product
identities immediately below certify every entry. -/

def imag (a b c d : Int) : Vector := ⟨(0,a),(0,b),(0,c),(0,d)⟩

def gamma : Signature → Axis → Matrix
  | space, t => ⟨row 0 0 1 0, row 0 0 0 1, row (-1) 0 0 0, row 0 (-1) 0 0⟩
  | space, x => ⟨row 0 0 1 0, row 0 0 0 1, row 1 0 0 0, row 0 1 0 0⟩
  | space, y => ⟨row 0 1 0 0, row 1 0 0 0, row 0 0 0 (-1), row 0 0 (-1) 0⟩
  | space, z => ⟨row 1 0 0 0, row 0 (-1) 0 0, row 0 0 (-1) 0, row 0 0 0 1⟩
  | time, t => ⟨imag 0 0 1 0, imag 0 0 0 1, imag (-1) 0 0 0, imag 0 (-1) 0 0⟩
  | time, x => ⟨imag 0 0 1 0, imag 0 0 0 1, imag 1 0 0 0, imag 0 1 0 0⟩
  | time, y => ⟨imag 0 1 0 0, imag 1 0 0 0, imag 0 0 0 (-1), imag 0 0 (-1) 0⟩
  | time, z => ⟨imag 1 0 0 0, imag 0 (-1) 0 0, imag 0 0 (-1) 0, imag 0 0 0 1⟩

def biv : Signature → Axis → Axis → Matrix
  | space, t, t => ⟨row (-1) 0 0 0, row 0 (-1) 0 0, row 0 0 (-1) 0, row 0 0 0 (-1)⟩
  | space, t, x => ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 (-1) 0, row 0 0 0 (-1)⟩
  | space, t, y => ⟨row 0 0 0 (-1), row 0 0 (-1) 0, row 0 (-1) 0 0, row (-1) 0 0 0⟩
  | space, t, z => ⟨row 0 0 (-1) 0, row 0 0 0 1, row (-1) 0 0 0, row 0 1 0 0⟩
  | space, x, t => ⟨row (-1) 0 0 0, row 0 (-1) 0 0, row 0 0 1 0, row 0 0 0 1⟩
  | space, x, x => ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 1 0, row 0 0 0 1⟩
  | space, x, y => ⟨row 0 0 0 (-1), row 0 0 (-1) 0, row 0 1 0 0, row 1 0 0 0⟩
  | space, x, z => ⟨row 0 0 (-1) 0, row 0 0 0 1, row 1 0 0 0, row 0 (-1) 0 0⟩
  | space, y, t => ⟨row 0 0 0 1, row 0 0 1 0, row 0 1 0 0, row 1 0 0 0⟩
  | space, y, x => ⟨row 0 0 0 1, row 0 0 1 0, row 0 (-1) 0 0, row (-1) 0 0 0⟩
  | space, y, y => ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 1 0, row 0 0 0 1⟩
  | space, y, z => ⟨row 0 (-1) 0 0, row 1 0 0 0, row 0 0 0 (-1), row 0 0 1 0⟩
  | space, z, t => ⟨row 0 0 1 0, row 0 0 0 (-1), row 1 0 0 0, row 0 (-1) 0 0⟩
  | space, z, x => ⟨row 0 0 1 0, row 0 0 0 (-1), row (-1) 0 0 0, row 0 1 0 0⟩
  | space, z, y => ⟨row 0 1 0 0, row (-1) 0 0 0, row 0 0 0 1, row 0 0 (-1) 0⟩
  | space, z, z => ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 1 0, row 0 0 0 1⟩
  | time, t, t => ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 1 0, row 0 0 0 1⟩
  | time, t, x => ⟨row (-1) 0 0 0, row 0 (-1) 0 0, row 0 0 1 0, row 0 0 0 1⟩
  | time, t, y => ⟨row 0 0 0 1, row 0 0 1 0, row 0 1 0 0, row 1 0 0 0⟩
  | time, t, z => ⟨row 0 0 1 0, row 0 0 0 (-1), row 1 0 0 0, row 0 (-1) 0 0⟩
  | time, x, t => ⟨row 1 0 0 0, row 0 1 0 0, row 0 0 (-1) 0, row 0 0 0 (-1)⟩
  | time, x, x => ⟨row (-1) 0 0 0, row 0 (-1) 0 0, row 0 0 (-1) 0, row 0 0 0 (-1)⟩
  | time, x, y => ⟨row 0 0 0 1, row 0 0 1 0, row 0 (-1) 0 0, row (-1) 0 0 0⟩
  | time, x, z => ⟨row 0 0 1 0, row 0 0 0 (-1), row (-1) 0 0 0, row 0 1 0 0⟩
  | time, y, t => ⟨row 0 0 0 (-1), row 0 0 (-1) 0, row 0 (-1) 0 0, row (-1) 0 0 0⟩
  | time, y, x => ⟨row 0 0 0 (-1), row 0 0 (-1) 0, row 0 1 0 0, row 1 0 0 0⟩
  | time, y, y => ⟨row (-1) 0 0 0, row 0 (-1) 0 0, row 0 0 (-1) 0, row 0 0 0 (-1)⟩
  | time, y, z => ⟨row 0 1 0 0, row (-1) 0 0 0, row 0 0 0 1, row 0 0 (-1) 0⟩
  | time, z, t => ⟨row 0 0 (-1) 0, row 0 0 0 1, row (-1) 0 0 0, row 0 1 0 0⟩
  | time, z, x => ⟨row 0 0 (-1) 0, row 0 0 0 1, row 1 0 0 0, row 0 (-1) 0 0⟩
  | time, z, y => ⟨row 0 (-1) 0 0, row 1 0 0 0, row 0 0 0 (-1), row 0 0 1 0⟩
  | time, z, z => ⟨row (-1) 0 0 0, row 0 (-1) 0 0, row 0 0 (-1) 0, row 0 0 0 (-1)⟩

def volume : Matrix := ⟨row 0 (-1) 0 0, row 1 0 0 0, row 0 0 0 1, row 0 0 (-1) 0⟩
def gamma5 : Matrix := ⟨imag 0 (-1) 0 0, imag 1 0 0 0, imag 0 0 0 1, imag 0 0 (-1) 0⟩

def axial : Signature → Axis → Matrix
  | space, t => ⟨imag 0 0 0 (-1), imag 0 0 1 0, imag 0 (-1) 0 0, imag 1 0 0 0⟩
  | space, x => ⟨imag 0 0 0 (-1), imag 0 0 1 0, imag 0 1 0 0, imag (-1) 0 0 0⟩
  | space, y => ⟨imag (-1) 0 0 0, imag 0 1 0 0, imag 0 0 (-1) 0, imag 0 0 0 1⟩
  | space, z => ⟨imag 0 1 0 0, imag 1 0 0 0, imag 0 0 0 1, imag 0 0 1 0⟩
  | time, t => ⟨row 0 0 0 1, row 0 0 (-1) 0, row 0 1 0 0, row (-1) 0 0 0⟩
  | time, x => ⟨row 0 0 0 1, row 0 0 (-1) 0, row 0 (-1) 0 0, row 1 0 0 0⟩
  | time, y => ⟨row 1 0 0 0, row 0 (-1) 0 0, row 0 0 1 0, row 0 0 0 (-1)⟩
  | time, z => ⟨row 0 (-1) 0 0, row (-1) 0 0 0, row 0 0 0 (-1), row 0 0 (-1) 0⟩

-- Twice P₊ or P₋ according to the Boolean argument.
def chiral : Bool → Matrix
  | true =>
     ⟨⟨(1,0),(0,-1),(0,0),(0,0)⟩,
        ⟨(0,1),(1,0),(0,0),(0,0)⟩,
        ⟨(0,0),(0,0),(1,0),(0,1)⟩,
        ⟨(0,0),(0,0),(0,-1),(1,0)⟩⟩
  | false =>
     ⟨⟨(1,0),(0,1),(0,0),(0,0)⟩,
        ⟨(0,-1),(1,0),(0,0),(0,0)⟩,
        ⟨(0,0),(0,0),(1,0),(0,-1)⟩,
        ⟨(0,0),(0,0),(0,1),(1,0)⟩⟩

def sign : Signature → Axis → Int
  | space, t => -1
  | space, x => 1
  | space, y => 1
  | space, z => 1
  | time, t => 1
  | time, x => -1
  | time, y => -1
  | time, z => -1

def eta (s : Signature) : Axis → Axis → Int
  | t, t => sign s t
  | x, x => sign s x
  | y, y => sign s y
  | z, z => sign s z
  | t, x => 0
  | t, y => 0
  | t, z => 0
  | x, t => 0
  | x, y => 0
  | x, z => 0
  | y, t => 0
  | y, x => 0
  | y, z => 0
  | z, t => 0
  | z, x => 0
  | z, y => 0

theorem reverse_signature (μ : Axis) :
    gamma time μ = mulI (gamma space μ) := by
  cases μ <;> rfl

theorem biv_product (s : Signature) (μ ν : Axis) :
    biv s μ ν = mul (gamma s μ) (gamma s ν) := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem volume_product (s : Signature) :
    volume = mul (biv s t x) (biv s y z) := by
  cases s <;> rfl

theorem chirality_product : gamma5 = mulI volume := rfl

theorem axial_product (s : Signature) (μ : Axis) :
    axial s μ = mul gamma5 (gamma s μ) := by
  cases s <;> cases μ <;> rfl

theorem chiral_sum (p : Bool) :
    chiral p = add id4 (if p then gamma5 else neg gamma5) := by
  cases p <;> rfl

theorem metric_symmetric (s : Signature) (μ ν : Axis) :
    eta s μ ν = eta s ν μ := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem metric_reversal (μ ν : Axis) :
    eta time μ ν = -eta space μ ν := by
  cases μ <;> cases ν <;> rfl

theorem metric_inverse (s : Signature) (μ : Axis) :
    sign s μ * sign s μ = 1 := by
  cases s <;> cases μ <;> rfl

theorem clifford (s : Signature) (μ ν : Axis) :
    anti (gamma s μ) (gamma s ν) = scale (2 * eta s μ ν,0) id4 := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem gamma_square (s : Signature) (μ : Axis) :
    biv s μ μ = scale (sign s μ,0) id4 := by
  cases s <;> cases μ <;> rfl

theorem gamma_adjoint (s : Signature) (μ : Axis) :
    dagger (gamma s μ) = scale (sign s μ,0) (gamma s μ) := by
  cases s <;> cases μ <;> rfl

theorem gamma_unitary (s : Signature) (μ : Axis) :
    mul (dagger (gamma s μ)) (gamma s μ) = id4 := by
  cases s <;> cases μ <;> rfl

theorem trace_gamma (s : Signature) (μ : Axis) :
    tr (gamma s μ) = (0,0) := by
  cases s <;> cases μ <;> rfl

theorem trace_pair (s : Signature) (μ ν : Axis) :
    tr (biv s μ ν) = (4*eta s μ ν,0) := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem bivector_reversal (μ ν : Axis) :
    biv time μ ν = neg (biv space μ ν) := by
  cases μ <;> cases ν <;> rfl

theorem bivector_inverse (s : Signature) (μ ν : Axis) :
    mul (biv s μ ν) (biv s ν μ) = scale (sign s μ * sign s ν,0) id4 := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem bivector_square (s : Signature) (μ ν : Axis) :
    mul (biv s μ ν) (biv s μ ν) =
      scale (2*eta s μ ν*eta s μ ν - sign s μ*sign s ν,0) id4 := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem pseudoscalar_square : mul volume volume = neg id4 := rfl

theorem volume_adjoint : dagger volume = neg volume := rfl

theorem chirality_square : mul gamma5 gamma5 = id4 := rfl

theorem chirality_adjoint : dagger gamma5 = gamma5 := rfl

theorem chirality_trace : tr gamma5 = (0,0) := rfl

theorem chirality_anticommutes (s : Signature) (μ : Axis) :
    anti gamma5 (gamma s μ) = zero := by
  cases s <;> cases μ <;> rfl

theorem axial_trace (s : Signature) (μ : Axis) :
    tr (axial s μ) = (0,0) := by
  cases s <;> cases μ <;> rfl

theorem chirality_pair_trace (s : Signature) (μ ν : Axis) :
    tr (mul gamma5 (biv s μ ν)) = (0,0) := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem axial_clifford (s : Signature) (μ ν : Axis) :
    anti (axial s μ) (axial s ν) = scale (-(2*eta s μ ν),0) id4 := by
  cases s <;> cases μ <;> cases ν <;> rfl

theorem projector_idempotence (p : Bool) :
    mul (chiral p) (chiral p) = scale (2,0) (chiral p) := by
  cases p <;> rfl

theorem projector_orthogonality (p : Bool) :
    mul (chiral p) (chiral (!p)) = zero := by
  cases p <;> rfl

theorem projector_resolution : add (chiral true) (chiral false) = scale (2,0) id4 := rfl

theorem projector_trace (p : Bool) :
    tr (chiral p) = (4,0) := by
  cases p <;> rfl

theorem projector_adjoint (p : Bool) :
    dagger (chiral p) = chiral p := by
  cases p <;> rfl

theorem chiral_eigenvalue (p : Bool) :
    mul gamma5 (chiral p) = if p then chiral p else neg (chiral p) := by
  cases p <;> rfl

theorem vector_flips_handedness (s : Signature) (μ : Axis) (p : Bool) :
    mul (gamma s μ) (chiral p) = mul (chiral (!p)) (gamma s μ) := by
  cases s <;> cases μ <;> cases p <;> rfl

/-! ## Spin representation of the Lorentz algebra

Use the mostly negative metric. Rᵢ = γʲγᵏ and Kᵢ = γ⁰γⁱ
are twice the generators, with i,j,k in cyclic order. -/

inductive SpaceAxis where
  | one | two | three

open SpaceAxis

def spatial : SpaceAxis → Axis
  | one => x
  | two => y
  | three => z

def nextAxis : SpaceAxis → SpaceAxis
  | one => two
  | two => three
  | three => one

def prevAxis (i : SpaceAxis) := nextAxis (nextAxis i)

def rotation (i : SpaceAxis) := biv time (spatial (nextAxis i)) (spatial (prevAxis i))
def boost (i : SpaceAxis) := biv time t (spatial i)
def spin (i : SpaceAxis) := mulI (rotation i)
def parity := gamma time t

theorem rotation_square (i : SpaceAxis) :
    mul (rotation i) (rotation i) = neg id4 := by
  cases i <;> rfl

theorem boost_square (i : SpaceAxis) :
    mul (boost i) (boost i) = id4 := by
  cases i <;> rfl

theorem rotation_adjoint (i : SpaceAxis) :
    dagger (rotation i) = neg (rotation i) := by
  cases i <;> rfl

theorem boost_adjoint (i : SpaceAxis) :
    dagger (boost i) = (boost i) := by
  cases i <;> rfl

theorem boost_rotation_dual (i : SpaceAxis) :
    mul (boost i) (rotation i) = volume := by
  cases i <;> rfl

theorem rotation_commutator (i : SpaceAxis) :
    comm (rotation i) (rotation (nextAxis i)) = scale (2,0) (rotation (prevAxis i)) := by
  cases i <;> rfl

theorem boost_commutator (i : SpaceAxis) :
    comm (boost i) (boost (nextAxis i)) = scale (-2,0) (rotation (prevAxis i)) := by
  cases i <;> rfl

theorem mixed_commutator (i : SpaceAxis) :
    comm (rotation i) (boost (nextAxis i)) = scale (2,0) (boost (prevAxis i)) := by
  cases i <;> rfl

theorem collinear_generators_commute (i : SpaceAxis) :
    comm (rotation i) (boost i) = zero := by
  cases i <;> rfl

theorem rotation_transverse_action (i : SpaceAxis) :
    comm (rotation i) (gamma time (spatial (nextAxis i))) = scale (2,0) (gamma time (spatial (prevAxis i))) := by
  cases i <;> rfl

theorem rotation_axis_invariant (i : SpaceAxis) :
    comm (rotation i) (gamma time (spatial i)) = zero := by
  cases i <;> rfl

theorem rotation_time_invariant (i : SpaceAxis) :
    comm (rotation i) parity = zero := by
  cases i <;> rfl

theorem boost_time_action (i : SpaceAxis) :
    comm (boost i) parity = scale (-2,0) (gamma time (spatial i)) := by
  cases i <;> rfl

theorem boost_axis_action (i : SpaceAxis) :
    comm (boost i) (gamma time (spatial i)) = scale (-2,0) parity := by
  cases i <;> rfl

theorem boost_transverse_invariant (i : SpaceAxis) :
    comm (boost i) (gamma time (spatial (nextAxis i))) = zero := by
  cases i <;> rfl

theorem parity_reverses_space (i : SpaceAxis) :
    anti parity (gamma time (spatial i)) = zero := by
  cases i <;> rfl

theorem parity_reverses_boost (i : SpaceAxis) :
    anti parity (boost i) = zero := by
  cases i <;> rfl

theorem pauli_square (i : SpaceAxis) :
    mul (spin i) (spin i) = id4 := by
  cases i <;> rfl

theorem pauli_product (i : SpaceAxis) :
    mul (spin i) (spin (nextAxis i)) = mulI (spin (prevAxis i)) := by
  cases i <;> rfl

theorem spin_hermitian (i : SpaceAxis) :
    dagger (spin i) = (spin i) := by
  cases i <;> rfl

theorem spin_trace (i : SpaceAxis) :
    tr (spin i) = (0,0) := by
  cases i <;> rfl

theorem spin_chirality (i : SpaceAxis) :
    mul gamma5 (boost i) = (spin i) := by
  cases i <;> rfl

theorem helicity_chirality (i : SpaceAxis) :
    mul (boost i) (spin i) = gamma5 := by
  cases i <;> rfl

theorem spin_transverse_trace (i : SpaceAxis) :
    tr (mul (spin i) (boost (nextAxis i))) = (0,0) := by
  cases i <;> rfl

theorem spin_is_axial (i : SpaceAxis) :
    comm parity (spin i) = zero := by
  cases i <;> rfl

end ExactCert9.Dirac

namespace ExactCert9.Bell
open PExpr Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Deterministic and mixed local strategies

Each Boolean response represents a spin. The score is the
unnormalized CHSH functional. All bounds on mixtures use the same
total weight as denominator. -/

def spin : Bool → Int
  | false => 1
  | true => -1

def score (a b c d : Int) := a+b+c-d

def localScore (a b x y : Bool) :=
  score (spin a*spin x) (spin a*spin y) (spin b*spin x) (spin b*spin y)

def accepted : Bool → Int
  | true => 1
  | false => 0

def wins (a b x y : Bool) :=
  accepted (a == x) + accepted (a == y) + accepted (b == x) + accepted (b != y)

theorem spin_square (a : Bool) :
    sq (spin a) = 1 := by
  cases a <;> rfl

theorem spin_complement (a : Bool) :
    spin (!a) = -spin a := by
  cases a <;> rfl

theorem spin_parity (a b : Bool) :
    spin (a ^^ b) = spin a * spin b := by
  cases a <;> cases b <;> rfl

theorem spin_complete (a : Bool) :
    spin a = 1 ∨ spin a = -1 := by
  cases a <;> decide

theorem vertex_factorization (a b x y : Bool) :
    localScore a b x y = spin a*(spin x+spin y) + spin b*(spin x-spin y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem vertex_product (a b x y : Bool) :
    (spin a*spin x)*(spin a*spin y)*(spin b*spin x)*(spin b*spin y) = 1 := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem vertex_saturation (a b x y : Bool) :
    sq (localScore a b x y) = 4 := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem local_bound (a b x y : Bool) :
    -2 ≤ localScore a b x y ∧ localScore a b x y ≤ 2 := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem chsh_signs {a b x y : Int} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    -2 ≤ score (a*x) (a*y) (b*x) (b*y) ∧ score (a*x) (a*y) (b*x) (b*y) ≤ 2 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

theorem score_flips_A (a b x y : Bool) :
    localScore (!a) (!b) x y = -localScore a b x y := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem score_exchange (a b x y : Bool) :
    localScore x y a b = localScore a b x y := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem score_swap_settings (a b x y : Bool) :
    localScore b a x (!y) = localScore a b x y := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem win_score (a b x y : Bool) :
    4*wins a b x y = 8 + 2*localScore a b x y := by
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem local_game_ceiling (a b x y : Bool) :
    wins a b x y ≤ 3 := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

theorem optimal_local_strategy : wins false false false false = 3 := rfl

theorem perfect_parity_impossible (a b x y : Bool) :
    ¬ (a = x ∧ a = y ∧ b = x ∧ b ≠ y) := by
  cases a <;> cases b <;> cases x <;> cases y <;> decide

variable {I : Type}

def mass (is : List I) (w : I → Int) := total is w
def moment (is : List I) (w : I → Int) (a b : I → Bool) :=
  total is (fun i => w i * (spin (a i)*spin (b i)))

theorem moment_symmetry (is : List I) (w : I → Int) (a b : I → Bool) :
    moment is w a b = moment is w b a :=
  total_congr is (fun i => congrArg (w i * ·) (imul_comm (spin (a i)) (spin (b i))))

theorem perfect_correlation (is : List I) (w : I → Int) (a : I → Bool) :
    moment is w a a = mass is w := by
  apply total_congr
  intro i
  change w i * sq (spin (a i)) = w i
  rw [spin_square, imul_one]

theorem correlations_flip (is : List I) (w : I → Int) (a b : I → Bool) :
    moment is w (fun i => !(a i)) b = -moment is w a b := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change w i * (spin (!(a i))*spin (b i)) + moment is w (fun j => !(a j)) b =
      -(w i * (spin (a i)*spin (b i)) + moment is w a b)
    rw [spin_complement, ineg_mul, imul_neg, ih, ineg_add]

theorem correlation_upper (is : List I) {w : I → Int} (hw : ∀ i, 0 ≤ w i)
    (a b : I → Bool) : moment is w a b ≤ mass is w := by
  apply total_mono
  intro i
  have h : spin (a i)*spin (b i) ≤ 1 := by cases a i <;> cases b i <;> decide
  have e := imul_le_left (hw i) h
  rw [imul_one] at e
  exact e

theorem correlation_lower (is : List I) {w : I → Int} (hw : ∀ i, 0 ≤ w i)
    (a b : I → Bool) : -mass is w ≤ moment is w a b := by
  have g := correlation_upper is hw (fun i => !(a i)) b
  rw [correlations_flip] at g
  apply ile_of_sub_nonneg
  have h := isub_nonneg_of_le g
  rw [Int.sub_eq_add_neg, ineg_neg, iadd_comm] at h
  rw [Int.sub_eq_add_neg, ineg_neg]
  exact h

def localMean (is : List I) (w : I → Int) (a b x y : I → Bool) :=
  score (moment is w a x) (moment is w a y) (moment is w b x) (moment is w b y)

theorem score_affine (w a b c d e f g h : Int) :
    score (w*a+e) (w*b+f) (w*c+g) (w*d+h) = w*score a b c d + score e f g h :=
  poly_eq_of_norm (values [w, a, b, c, d, e, f, g, h])
    (var 0*var 1+var 5+(var 0*var 2+var 6)+(var 0*var 3+var 7)-(var 0*var 4+var 8))
    (var 0*(var 1+var 2+var 3-var 4)+(var 5+var 6+var 7-var 8)) rfl

theorem local_mean_expansion (is : List I) (w : I → Int) (a b x y : I → Bool) :
    localMean is w a b x y = total is (fun i => w i*localScore (a i) (b i) (x i) (y i)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    exact (score_affine (w i) (spin (a i)*spin (x i)) (spin (a i)*spin (y i))
      (spin (b i)*spin (x i)) (spin (b i)*spin (y i))
      (moment is w a x) (moment is w a y) (moment is w b x) (moment is w b y)).trans
      (congrArg (w i * localScore (a i) (b i) (x i) (y i) + ·) ih)

theorem local_hidden_bound (is : List I) {w : I → Int} (hw : ∀ i, 0 ≤ w i)
    (a b x y : I → Bool) :
    (-2)*mass is w ≤ localMean is w a b x y ∧ localMean is w a b x y ≤ 2*mass is w := by
  rw [local_mean_expansion]
  unfold mass
  rw [← total_scale, ← total_scale is 2]
  constructor
  · apply total_mono
    intro i
    rw [imul_comm (-2)]
    exact imul_le_left (hw i) (local_bound _ _ _ _).1
  · apply total_mono
    intro i
    rw [imul_comm 2]
    exact imul_le_left (hw i) (local_bound _ _ _ _).2

theorem local_game_bound (is : List I) {w : I → Int} (hw : ∀ i, 0 ≤ w i)
    (a b x y : I → Bool) :
    total is (fun i => w i*wins (a i) (b i) (x i) (y i)) ≤ 3*mass is w := by
  unfold mass
  rw [← total_scale]
  apply total_mono
  intro i
  rw [imul_comm 3]
  exact imul_le_left (hw i) (local_game_ceiling _ _ _ _)

/-! ## Algebraic ceiling and the Popescu–Rohrlich box

Each entry of the box is a numerator over two. Uniform one-site
marginals certify both no-signalling constraints. -/

def box (u v a b : Bool) := accepted ((a ^^ b) == (u && v))

def corr (u v : Bool) :=
  box u v false false + box u v true true - box u v false true - box u v true false

theorem box_normalized (u v : Bool) :
    box u v true true + box u v true false + box u v false true + box u v false false = 2 := by
  cases u <;> cases v <;> rfl

theorem alice_uniform (u v a : Bool) :
    box u v a true + box u v a false = 1 := by
  cases u <;> cases v <;> cases a <;> rfl

theorem bob_uniform (u v b : Bool) :
    box u v true b + box u v false b = 1 := by
  cases u <;> cases v <;> cases b <;> rfl

theorem box_exchange (u v a b : Bool) :
    box u v a b = box v u b a := by
  cases u <;> cases v <;> cases a <;> cases b <;> rfl

theorem box_wins (u v a : Bool) :
    box u v a (a ^^ (u && v)) = 1 := by
  cases u <;> cases v <;> cases a <;> rfl

theorem box_correlation (u v : Bool) :
    corr u v = 2 * spin (u && v) := by
  cases u <;> cases v <;> rfl

theorem pr_score :
    score (corr false false) (corr false true) (corr true false) (corr true true) = 4*2 := rfl

theorem upper_slack (w a b c d : Int) :
    4*w - score a b c d = (w-a)+(w-b)+(w-c)+(w+d) :=
  poly_eq_of_norm (values [w, a, b, c, d])
    (4*var 0-(var 1+var 2+var 3-var 4))
    ((var 0-var 1)+(var 0-var 2)+(var 0-var 3)+(var 0+var 4)) rfl

theorem lower_slack (w a b c d : Int) :
    score a b c d - (-4)*w = (a+w)+(b+w)+(c+w)+(w-d) :=
  poly_eq_of_norm (values [w, a, b, c, d])
    (var 1+var 2+var 3-var 4-(-4)*var 0)
    ((var 1+var 0)+(var 2+var 0)+(var 3+var 0)+(var 0-var 4)) rfl

theorem algebraic_upper {w a b c d : Int} (ha : a ≤ w) (hb : b ≤ w)
    (hc : c ≤ w) (hd : -w ≤ d) : score a b c d ≤ 4*w := by
  apply ile_of_sub_nonneg
  rw [upper_slack]
  have e := isub_nonneg_of_le hd
  rw [Int.sub_eq_add_neg, ineg_neg, iadd_comm] at e
  exact ile_add_nonneg (ile_add_nonneg (ile_add_nonneg (isub_nonneg_of_le ha)
    (isub_nonneg_of_le hb)) (isub_nonneg_of_le hc)) e

theorem algebraic_lower {w a b c d : Int} (ha : -w ≤ a) (hb : -w ≤ b)
    (hc : -w ≤ c) (hd : d ≤ w) : (-4)*w ≤ score a b c d := by
  apply ile_of_sub_nonneg
  rw [lower_slack]
  have e : ∀ z : Int, -w ≤ z → 0 ≤ z+w := by
    intro z h
    have t := isub_nonneg_of_le h
    rw [Int.sub_eq_add_neg, ineg_neg] at t
    exact t
  exact ile_add_nonneg (ile_add_nonneg (ile_add_nonneg (e a ha) (e b hb)) (e c hc))
    (isub_nonneg_of_le hd)

theorem no_local_pr (is : List I) {w : I → Int} (hw : ∀ i, 0 ≤ w i)
    (hm : 0 < mass is w) (a b x y : I → Bool) : localMean is w a b x y ≠ 4*mass is w := by
  intro h
  have g := (local_hidden_bound is hw a b x y).2
  rw [h,imul_comm 4,imul_comm 2] at g
  exact exclude_le (scale_lt hm (show (2 : Int) < 4 by decide)) g

/-! ## Tsirelson's inequality in the vector model

All four vectors have squared norm d. Two squared residuals per
coordinate give a certificate without division or square roots. -/

def quantum (is : List I) (a b x y : I → Int) :=
  score (dot is a x) (dot is a y) (dot is b x) (dot is b y)

def residual (d s a b x y : Int) :=
  sq (2*d*(x+y)-s*a) + sq (2*d*(x-y)-s*b)

theorem residual_nonnegative (d s a b x y : Int) : 0 ≤ residual d s a b x y :=
  ile_add_nonneg (isq_nonneg_af _) (isq_nonneg_af _)

def gram (d s u v w : Int) := 8*d*d*v - 4*d*s*w + sq s*u

theorem residual_gram (d s a b x y : Int) :
    residual d s a b x y = gram d s (a*a+b*b) (x*x+y*y) (score (a*x) (a*y) (b*x) (b*y)) :=
  poly_eq_of_norm (values [d, s, a, b, x, y])
    ((2*var 0*(var 4+var 5)-var 1*var 2)*(2*var 0*(var 4+var 5)-var 1*var 2) + (2*var 0*(var 4-var
      5)-var 1*var 3)*(2*var 0*(var 4-var 5)-var 1*var 3))
    (8*var 0*var 0*(var 4*var 4+var 5*var 5) - 4*var 0*var 1*(var 2*var 4+var 2*var 5+var 3*var 4-var
      3*var 5) + (var 1*var 1)*(var 2*var 2+var 3*var 3)) rfl

theorem gram_add (d s u v w p q r : Int) :
    gram d s (q+r) (u+v) (w+p) = gram d s q u w + gram d s r v p :=
  poly_eq_of_norm (values [d, s, u, v, w, p, q, r])
    (8*var 0*var 0*(var 2+var 3) - 4*var 0*var 1*(var 4+var 5) + (var 1*var 1)*(var 6+var 7))
    ((8*var 0*var 0*var 2 - 4*var 0*var 1*var 4 + (var 1*var 1)*var 6) + (8*var 0*var 0*var 3 - 4*var
      0*var 1*var 5 + (var 1*var 1)*var 7)) rfl

theorem gram_chsh_gap (d s : Int) :
    gram d s (d+d) (d+d) s = 2*d*(8*sq d - sq s) :=
  poly_eq_of_norm (values [d, s])
    (8*var 0*var 0*(var 0+var 0) - 4*var 0*var 1*var 1 + (var 1*var 1)*(var 0+var 0))
    (2*var 0*(8*(var 0*var 0) - (var 1*var 1))) rfl

private theorem score_sum (a b c d e f g h : Int) :
    score (a+e) (b+f) (c+g) (d+h) = score a b c d + score e f g h :=
  poly_eq_of_norm (values [a, b, c, d, e, f, g, h])
    (var 0+var 4+(var 1+var 5)+(var 2+var 6)-(var 3+var 7))
    ((var 0+var 1+var 2-var 3)+(var 4+var 5+var 6-var 7)) rfl

theorem quantum_expansion (is : List I) (a b x y : I → Int) :
    quantum is a b x y = total is (fun i => score (a i*x i) (a i*y i) (b i*x i) (b i*y i)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    exact (score_sum (a i*x i) (a i*y i) (b i*x i) (b i*y i)
      (dot is a x) (dot is a y) (dot is b x) (dot is b y)).trans
      (congrArg (score (a i*x i) (a i*y i) (b i*x i) (b i*y i) + ·) ih)

theorem gram_total (is : List I) (d s : Int) (u v w : I → Int) :
    total is (fun i => gram d s (u i) (v i) (w i)) =
      gram d s (total is u) (total is v) (total is w) := by
  induction is with
  | nil =>
    change 0 = 8*d*d*0 - 4*d*s*0 + sq s*0
    rw [imul_zero, imul_zero, imul_zero]
    rfl
  | cons i is ih =>
    exact (congrArg (gram d s (u i) (v i) (w i) + ·) ih).trans
      (gram_add d s (v i) (total is v) (w i) (total is w) (u i) (total is u)).symm

theorem residual_total (is : List I) (d s : Int) (a b x y : I → Int) :
    total is (fun i => residual d s (a i) (b i) (x i) (y i)) =
      gram d s (dot is a a + dot is b b) (dot is x x + dot is y y) (quantum is a b x y) := by
  rw [quantum_expansion]
  unfold dot
  rw [← total_add, ← total_add, ← gram_total]
  exact total_congr is (fun i => residual_gram d s (a i) (b i) (x i) (y i))

theorem tsirelson_identity (is : List I) (d : Int) (a b x y : I → Int)
    (ha : dot is a a = d) (hb : dot is b b = d) (hx : dot is x x = d) (hy : dot is y y = d) :
    total is (fun i => residual d (quantum is a b x y) (a i) (b i) (x i) (y i)) =
      2*d*(8*sq d - sq (quantum is a b x y)) := by
  rw [residual_total,ha,hb,hx,hy,gram_chsh_gap]

theorem tsirelson (is : List I) {d : Int} (hd : 0 < d) (a b x y : I → Int)
    (ha : dot is a a = d) (hb : dot is b b = d) (hx : dot is x x = d) (hy : dot is y y = d) :
    sq (quantum is a b x y) ≤ 8*sq d := by
  have h := total_mono (f := fun _ => 0)
    (g := fun i => residual d (quantum is a b x y) (a i) (b i) (x i) (y i))
    is (fun _ => residual_nonnegative _ _ _ _ _ _)
  rw [total_zero,tsirelson_identity is d a b x y ha hb hx hy] at h
  apply ile_of_sub_nonneg
  have hp := imul_pos_af (show (0 : Int) < 2 by decide) hd
  rcases ile_total 0 (8*sq d - sq (quantum is a b x y)) with e|e
  · exact e
  · have g := imul_le_left (pos_nonneg hp) e
    have z := imul_cancel_ne_zero_af (pos_ne hp) (ile_antisymm g (by rw [imul_zero]; exact h))
    rw [z]
    exact ile_refl_af _

/-! The same ceiling follows from just two Gram minors, one for
A and X+Y, the other for B and X−Y. Here c is the X,Y moment.
This formulation requires no explicit coordinate representation. -/

theorem gram_slacks (d c u v : Int) :
    8*sq d - sq (u+v) =
      2*((d*(2*d+2*c)-sq u) + (d*(2*d-2*c)-sq v)) + sq (u-v) :=
  poly_eq_of_norm (values [d,c,u,v])
    (8*(var 0*var 0) - (var 2+var 3)*(var 2+var 3))
    (2*((var 0*(2*var 0+2*var 1)-var 2*var 2) +
      (var 0*(2*var 0-2*var 1)-var 3*var 3)) + (var 2-var 3)*(var 2-var 3)) rfl

theorem tsirelson_gram {d c p q r s : Int}
    (plus : sq (p+q) ≤ d*(2*d+2*c)) (minus : sq (r-s) ≤ d*(2*d-2*c)) :
    sq (score p q r s) ≤ 8*sq d := by
  have regroup : score p q r s = (p+q) + (r-s) := iadd_assoc _ _ _
  apply ile_of_sub_nonneg
  rw [regroup, gram_slacks d c]
  exact ile_add_nonneg (imul_nonneg_af (by decide)
    (ile_add_nonneg (isub_nonneg_of_le plus) (isub_nonneg_of_le minus))) (isq_nonneg_af _)

theorem pr_exceeds_quantum {d : Int} (hd : 0 < d) : 8*sq d < sq (4*d) := by
  apply lt_of_gap
  have e : sq (4*d) - 8*sq d = 8*sq d :=
    poly_eq_of_norm (values [d]) ((4*var 0)*(4*var 0) - 8*(var 0*var 0)) (8*(var 0*var 0)) rfl
  rw [e]
  exact imul_pos_af (by decide) (imul_pos_af hd hd)

/-! Sharpness in the quadratic extension. A pair (a,b)
represents a + b√2. The four planar directions below have
length two, so their dot products share denominator four. -/

abbrev Quad := Int × Int
abbrev Plane := Quad × Quad
def add (p q : Quad) : Quad := (p.1+q.1,p.2+q.2)
def sub (p q : Quad) : Quad := (p.1-q.1,p.2-q.2)
def mul (p q : Quad) : Quad := (p.1*q.1+2*p.2*q.2,p.1*q.2+p.2*q.1)
def pair (u v : Plane) := add (mul u.1 v.1) (mul u.2 v.2)
def east : Plane := ((2,0),(0,0))
def north : Plane := ((0,0),(2,0))
def ne : Plane := ((0,1),(0,1))
def se : Plane := ((0,1),(0,-1))
def optimum := sub (add (add (pair east ne) (pair east se)) (pair north ne)) (pair north se)

theorem witness_norms :
    pair east east = (4,0) ∧ pair north north = (4,0) ∧ pair ne ne = (4,0) ∧ pair se se = (4,0) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem witness_perpendicular : pair east north = (0,0) ∧ pair ne se = (0,0) := ⟨rfl,rfl⟩

theorem witness_correlations :
    pair east ne = (0,2) ∧ pair east se = (0,2) ∧ pair north ne = (0,2) ∧ pair north se = (0,-2) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem optimal_score : optimum = mul (4,0) (0,2) := rfl

theorem tsirelson_saturation : mul optimum optimum = (8*4*4,0) := rfl

theorem quantum_exceeds_local : sq (2*4) < (mul optimum optimum).1 := by decide

end ExactCert9.Bell

namespace ExactCert9.Bernoulli
open PExpr

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! ## Bernoulli polynomials through degree six

Bₘ(x,d) = 210 dᵐ Bₘ(x/d) in the convention B₁(0) = −1/2.
The common multiplier 210 clears the denominators 2, 6, 30, 42.
The integer polynomials are evaluations of the displayed expressions.
-/

def e1 (x d : PExpr) :=
  210*x - 105*d
def B1 (x d : Int) := evalExpr (values [x,d]) (e1 (var 0) (var 1))

def e2 (x d : PExpr) :=
  210*x*x - 210*x*d + 35*d*d
def B2 (x d : Int) := evalExpr (values [x,d]) (e2 (var 0) (var 1))

def e3 (x d : PExpr) :=
  210*x*x*x - 315*x*x*d + 105*x*d*d
def B3 (x d : Int) := evalExpr (values [x,d]) (e3 (var 0) (var 1))

def e4 (x d : PExpr) :=
  210*x*x*x*x - 420*x*x*x*d + 210*x*x*d*d - 7*d*d*d*d
def B4 (x d : Int) := evalExpr (values [x,d]) (e4 (var 0) (var 1))

def e5 (x d : PExpr) :=
  210*x*x*x*x*x - 525*x*x*x*x*d + 350*x*x*x*d*d - 35*x*d*d*d*d
def B5 (x d : Int) := evalExpr (values [x,d]) (e5 (var 0) (var 1))

def e6 (x d : PExpr) :=
  210*x*x*x*x*x*x - 630*x*x*x*x*x*d + 525*x*x*x*x*d*d - 105*x*x*d*d*d*d + 5*d*d*d*d*d*d
def B6 (x d : Int) := evalExpr (values [x,d]) (e6 (var 0) (var 1))

theorem bernoulli_values :
    2*B1 0 1 = -210 ∧ 6*B2 0 1 = 210 ∧ B3 0 1 = 0 ∧
    30*B4 0 1 = -210 ∧ B5 0 1 = 0 ∧ 42*B6 0 1 = 210 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- ∑_{k=0}^n binomial(n+1,k) Bₖ = 0.
theorem bernoulli_recurrence :
    210 + 2*B1 0 1 = 0 ∧
    210 + 3*B1 0 1 + 3*B2 0 1 = 0 ∧
    210 + 4*B1 0 1 + 6*B2 0 1 + 4*B3 0 1 = 0 ∧
    210 + 5*B1 0 1 + 10*B2 0 1 + 10*B3 0 1 + 5*B4 0 1 = 0 ∧
    210 + 6*B1 0 1 + 15*B2 0 1 + 20*B3 0 1 + 15*B4 0 1 + 6*B5 0 1 = 0 ∧
    210 + 7*B1 0 1 + 21*B2 0 1 + 35*B3 0 1 + 35*B4 0 1 + 21*B5 0 1 + 7*B6 0 1 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def power (x : Int) : Nat → Int
  | 0 => 1
  | n+1 => x * power x n

def monomial (x : PExpr) : Nat → PExpr
  | 0 => 1
  | n+1 => x * monomial x n

/-! ### Forward differences -/

theorem step_1 (x d : Int) :
    B1 (x+d) d - B1 x d = 210*d*power x 0 :=
  poly_eq_of_norm (values [x, d])
    (e1 ((var 0)+(var 1)) (var 1) - e1 (var 0) (var 1))
    (210*(var 1)*monomial (var 0) 0) rfl

theorem step_2 (x d : Int) :
    B2 (x+d) d - B2 x d = 420*d*power x 1 :=
  poly_eq_of_norm (values [x, d])
    (e2 ((var 0)+(var 1)) (var 1) - e2 (var 0) (var 1))
    (420*(var 1)*monomial (var 0) 1) rfl

theorem step_3 (x d : Int) :
    B3 (x+d) d - B3 x d = 630*d*power x 2 :=
  poly_eq_of_norm (values [x, d])
    (e3 ((var 0)+(var 1)) (var 1) - e3 (var 0) (var 1))
    (630*(var 1)*monomial (var 0) 2) rfl

theorem step_4 (x d : Int) :
    B4 (x+d) d - B4 x d = 840*d*power x 3 :=
  poly_eq_of_norm (values [x, d])
    (e4 ((var 0)+(var 1)) (var 1) - e4 (var 0) (var 1))
    (840*(var 1)*monomial (var 0) 3) rfl

theorem step_5 (x d : Int) :
    B5 (x+d) d - B5 x d = 1050*d*power x 4 :=
  poly_eq_of_norm (values [x, d])
    (e5 ((var 0)+(var 1)) (var 1) - e5 (var 0) (var 1))
    (1050*(var 1)*monomial (var 0) 4) rfl

theorem step_6 (x d : Int) :
    B6 (x+d) d - B6 x d = 1260*d*power x 5 :=
  poly_eq_of_norm (values [x, d])
    (e6 ((var 0)+(var 1)) (var 1) - e6 (var 0) (var 1))
    (1260*(var 1)*monomial (var 0) 5) rfl

/-! ### Reflection about the midpoint -/

theorem reflect_1 (x d : Int) :
    B1 (d-x) d = -B1 x d :=
  poly_eq_of_norm (values [x, d])
    (e1 ((var 1)-(var 0)) (var 1))
    (-e1 (var 0) (var 1)) rfl

theorem reflect_2 (x d : Int) :
    B2 (d-x) d = B2 x d :=
  poly_eq_of_norm (values [x, d])
    (e2 ((var 1)-(var 0)) (var 1))
    (e2 (var 0) (var 1)) rfl

theorem reflect_3 (x d : Int) :
    B3 (d-x) d = -B3 x d :=
  poly_eq_of_norm (values [x, d])
    (e3 ((var 1)-(var 0)) (var 1))
    (-e3 (var 0) (var 1)) rfl

theorem reflect_4 (x d : Int) :
    B4 (d-x) d = B4 x d :=
  poly_eq_of_norm (values [x, d])
    (e4 ((var 1)-(var 0)) (var 1))
    (e4 (var 0) (var 1)) rfl

theorem reflect_5 (x d : Int) :
    B5 (d-x) d = -B5 x d :=
  poly_eq_of_norm (values [x, d])
    (e5 ((var 1)-(var 0)) (var 1))
    (-e5 (var 0) (var 1)) rfl

theorem reflect_6 (x d : Int) :
    B6 (d-x) d = B6 x d :=
  poly_eq_of_norm (values [x, d])
    (e6 ((var 1)-(var 0)) (var 1))
    (e6 (var 0) (var 1)) rfl

/-! ### Distribution over the two residue classes modulo two -/

theorem duplicate_1 (x d : Int) :
    B1 x (2*d) + B1 (x+d) (2*d) = 2*B1 x d :=
  poly_eq_of_norm (values [x, d])
    (e1 (var 0) (2*(var 1)) + e1 ((var 0)+(var 1)) (2*(var 1)))
    (2*e1 (var 0) (var 1)) rfl

theorem duplicate_2 (x d : Int) :
    B2 x (2*d) + B2 (x+d) (2*d) = 2*B2 x d :=
  poly_eq_of_norm (values [x, d])
    (e2 (var 0) (2*(var 1)) + e2 ((var 0)+(var 1)) (2*(var 1)))
    (2*e2 (var 0) (var 1)) rfl

theorem duplicate_3 (x d : Int) :
    B3 x (2*d) + B3 (x+d) (2*d) = 2*B3 x d :=
  poly_eq_of_norm (values [x, d])
    (e3 (var 0) (2*(var 1)) + e3 ((var 0)+(var 1)) (2*(var 1)))
    (2*e3 (var 0) (var 1)) rfl

theorem duplicate_4 (x d : Int) :
    B4 x (2*d) + B4 (x+d) (2*d) = 2*B4 x d :=
  poly_eq_of_norm (values [x, d])
    (e4 (var 0) (2*(var 1)) + e4 ((var 0)+(var 1)) (2*(var 1)))
    (2*e4 (var 0) (var 1)) rfl

theorem duplicate_5 (x d : Int) :
    B5 x (2*d) + B5 (x+d) (2*d) = 2*B5 x d :=
  poly_eq_of_norm (values [x, d])
    (e5 (var 0) (2*(var 1)) + e5 ((var 0)+(var 1)) (2*(var 1)))
    (2*e5 (var 0) (var 1)) rfl

theorem duplicate_6 (x d : Int) :
    B6 x (2*d) + B6 (x+d) (2*d) = 2*B6 x d :=
  poly_eq_of_norm (values [x, d])
    (e6 (var 0) (2*(var 1)) + e6 ((var 0)+(var 1)) (2*(var 1)))
    (2*e6 (var 0) (var 1)) rfl

/-! ### Translation and the binomial basis -/

theorem translate_1 (x d y : Int) :
    B1 (x+y) d = B1 x d + 210*power y 1 :=
  poly_eq_of_norm (values [x, d, y])
    (e1 ((var 0)+(var 2)) (var 1))
    (e1 (var 0) (var 1) + 210*monomial (var 2) 1) rfl

theorem translate_2 (x d y : Int) :
    B2 (x+y) d = B2 x d + 2*B1 x d*power y 1 + 210*power y 2 :=
  poly_eq_of_norm (values [x, d, y])
    (e2 ((var 0)+(var 2)) (var 1))
    (e2 (var 0) (var 1) + 2*e1 (var 0) (var 1)*monomial (var 2) 1 + 210*monomial (var 2) 2) rfl

theorem translate_3 (x d y : Int) :
    B3 (x+y) d = B3 x d + 3*B2 x d*power y 1 + 3*B1 x d*power y 2 + 210*power y 3 :=
  poly_eq_of_norm (values [x, d, y])
    (e3 ((var 0)+(var 2)) (var 1))
    (e3 (var 0) (var 1) + 3*e2 (var 0) (var 1)*monomial (var 2) 1 + 3*e1 (var 0) (var 1)*monomial
      (var 2) 2 + 210*monomial (var 2) 3) rfl

theorem translate_4 (x d y : Int) :
    B4 (x+y) d = B4 x d + 4*B3 x d*power y 1 + 6*B2 x d*power y 2 + 4*B1 x d*power y 3 + 210*power y
      4 :=
  poly_eq_of_norm (values [x, d, y])
    (e4 ((var 0)+(var 2)) (var 1))
    (e4 (var 0) (var 1) + 4*e3 (var 0) (var 1)*monomial (var 2) 1 + 6*e2 (var 0) (var 1)*monomial
      (var 2) 2 + 4*e1 (var 0) (var 1)*monomial (var 2) 3 + 210*monomial (var 2) 4) rfl

theorem translate_5 (x d y : Int) :
    B5 (x+y) d = B5 x d + 5*B4 x d*power y 1 + 10*B3 x d*power y 2 + 10*B2 x d*power y 3 + 5*B1 x
      d*power y 4 + 210*power y 5 :=
  poly_eq_of_norm (values [x, d, y])
    (e5 ((var 0)+(var 2)) (var 1))
    (e5 (var 0) (var 1) + 5*e4 (var 0) (var 1)*monomial (var 2) 1 + 10*e3 (var 0) (var 1)*monomial
      (var 2) 2 + 10*e2 (var 0) (var 1)*monomial (var 2) 3 + 5*e1 (var 0) (var 1)*monomial (var 2) 4
      + 210*monomial (var 2) 5) rfl

theorem translate_6 (x d y : Int) :
    B6 (x+y) d = B6 x d + 6*B5 x d*power y 1 + 15*B4 x d*power y 2 + 20*B3 x d*power y 3 + 15*B2 x
      d*power y 4 + 6*B1 x d*power y 5 + 210*power y 6 :=
  poly_eq_of_norm (values [x, d, y])
    (e6 ((var 0)+(var 2)) (var 1))
    (e6 (var 0) (var 1) + 6*e5 (var 0) (var 1)*monomial (var 2) 1 + 15*e4 (var 0) (var 1)*monomial
      (var 2) 2 + 20*e3 (var 0) (var 1)*monomial (var 2) 3 + 15*e2 (var 0) (var 1)*monomial (var 2)
      4 + 6*e1 (var 0) (var 1)*monomial (var 2) 5 + 210*monomial (var 2) 6) rfl

/-! ## Finite sums along arithmetic progressions -/

def grid (a d : Int) : Nat → Int
  | 0 => a
  | n+1 => grid a d n + d

def series (a d : Int) (p : Nat) : Nat → Int
  | 0 => 0
  | n+1 => series a d p n + power (grid a d n) p

def sum (p n : Nat) := series 1 1 p n

theorem grid_closed (a d : Int) (n : Nat) : grid a d n = a + d*Int.ofNat n := by
  induction n with
  | zero =>
    change a = a + d*0
    rw [imul_zero, iadd_zero]
  | succ n ih =>
    change grid a d n + d = a + d*(Int.ofNat n + 1)
    rw [ih, imul_add, imul_one, iadd_assoc]

theorem grid_shift (a d : Int) (m n : Nat) :
    grid a d (m+n) = grid (grid a d m) d n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + d) ih

theorem series_split (a d : Int) (p m n : Nat) :
    series a d p (m+n) = series a d p m + series (grid a d m) d p n := by
  induction n with
  | zero => exact (iadd_zero _).symm
  | succ n ih =>
    change series a d p (m+n) + power (grid a d (m+n)) p =
      series a d p m + (series (grid a d m) d p n + power (grid (grid a d m) d n) p)
    rw [ih,grid_shift,iadd_assoc]

theorem sum_successor (p n : Nat) :
    sum p (n+1) = sum p n + power (Int.ofNat (n+1)) p := by
  change sum p n + power (grid 1 1 n) p = _
  rw [grid_closed, ione_mul, iadd_comm 1]
  rfl

theorem power_product (x y : Int) (p : Nat) : power (x*y) p = power x p * power y p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change x*y*power (x*y) p = x*power x p*(y*power y p)
    rw [ih, imul_four_swap]

theorem series_scale (a d c : Int) (p n : Nat) :
    series (c*a) (c*d) p n = power c p * series a d p n := by
  induction n with
  | zero => exact (imul_zero _).symm
  | succ n ih =>
    change series (c*a) (c*d) p n + power (grid (c*a) (c*d) n) p =
      power c p * (series a d p n + power (grid a d n) p)
    rw [ih, grid_closed, imul_assoc c d, ← imul_add c, power_product, grid_closed, imul_add]

theorem even_series (p n : Nat) : series 2 2 p n = power 2 p * sum p n :=
  series_scale 1 1 2 p n

theorem telescope (F : Int → Int) (a d w : Int) (p : Nat)
    (step : ∀ x, F (x+d) - F x = w * power x p) (n : Nat) :
    w * series a d p n = F (grid a d n) - F a := by
  induction n with
  | zero =>
    change w*0 = F a - F a
    rw [isub_self, imul_zero]
  | succ n ih =>
    change w * (series a d p n + power (grid a d n) p) = F (grid a d n + d) - F a
    rw [imul_add,ih,← step]
    exact poly_eq_of_norm (values [F (grid a d n), F a, F (grid a d n+d)])
      (var 0 - var 1 + (var 2 - var 0)) (var 2 - var 1) rfl

theorem progression_1 (a d : Int) (n : Nat) :
    420*d*series a d 1 n = B2 (a + d*Int.ofNat n) d - B2 a d := by
  rw [← grid_closed]
  exact telescope (fun x => B2 x d) a d (420*d) 1 (fun x => step_2 x d) n

theorem progression_2 (a d : Int) (n : Nat) :
    630*d*series a d 2 n = B3 (a + d*Int.ofNat n) d - B3 a d := by
  rw [← grid_closed]
  exact telescope (fun x => B3 x d) a d (630*d) 2 (fun x => step_3 x d) n

theorem progression_3 (a d : Int) (n : Nat) :
    840*d*series a d 3 n = B4 (a + d*Int.ofNat n) d - B4 a d := by
  rw [← grid_closed]
  exact telescope (fun x => B4 x d) a d (840*d) 3 (fun x => step_4 x d) n

theorem progression_4 (a d : Int) (n : Nat) :
    1050*d*series a d 4 n = B5 (a + d*Int.ofNat n) d - B5 a d := by
  rw [← grid_closed]
  exact telescope (fun x => B5 x d) a d (1050*d) 4 (fun x => step_5 x d) n

theorem progression_5 (a d : Int) (n : Nat) :
    1260*d*series a d 5 n = B6 (a + d*Int.ofNat n) d - B6 a d := by
  rw [← grid_closed]
  exact telescope (fun x => B6 x d) a d (1260*d) 5 (fun x => step_6 x d) n

/-! ## Faulhaber formulas and odd-power grids

For the ordinary sums the range starts at one and includes n.
The second family sums p-th powers of the first n odd numbers.
-/

def N := Int.ofNat

theorem faulhaber_1 (n : Nat) :
    2*sum 1 n = N n*(N n+1) := by
  apply imul_cancel_ne_zero_af (show (210 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_1 1 1 n).trans
    (poly_eq_of_norm (values [N n]) (e2 (1+1*var 0) 1 - e2 1 1)
      (210*(var 0*(var 0+1))) rfl)

theorem faulhaber_2 (n : Nat) :
    6*sum 2 n = N n*(N n+1)*(2*N n+1) := by
  apply imul_cancel_ne_zero_af (show (105 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_2 1 1 n).trans
    (poly_eq_of_norm (values [N n]) (e3 (1+1*var 0) 1 - e3 1 1)
      (105*(var 0*(var 0+1)*(2*var 0+1))) rfl)

theorem faulhaber_3 (n : Nat) :
    4*sum 3 n = N n*N n*(N n+1)*(N n+1) := by
  apply imul_cancel_ne_zero_af (show (210 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_3 1 1 n).trans
    (poly_eq_of_norm (values [N n]) (e4 (1+1*var 0) 1 - e4 1 1)
      (210*(var 0*var 0*(var 0+1)*(var 0+1))) rfl)

theorem faulhaber_4 (n : Nat) :
    30*sum 4 n = N n*(N n+1)*(2*N n+1)*(3*N n*N n+3*N n-1) := by
  apply imul_cancel_ne_zero_af (show (35 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_4 1 1 n).trans
    (poly_eq_of_norm (values [N n]) (e5 (1+1*var 0) 1 - e5 1 1)
      (35*(var 0*(var 0+1)*(2*var 0+1)*(3*var 0*var 0+3*var 0-1))) rfl)

theorem faulhaber_5 (n : Nat) :
    12*sum 5 n = N n*N n*(N n+1)*(N n+1)*(2*N n*N n+2*N n-1) := by
  apply imul_cancel_ne_zero_af (show (105 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_5 1 1 n).trans
    (poly_eq_of_norm (values [N n]) (e6 (1+1*var 0) 1 - e6 1 1)
      (105*(var 0*var 0*(var 0+1)*(var 0+1)*(2*var 0*var 0+2*var 0-1))) rfl)

theorem odd_grid_1 (n : Nat) :
    series 1 2 1 n = N n*N n := by
  apply imul_cancel_ne_zero_af (show (840 : Int) ≠ 0 by decide)
  exact (progression_1 1 2 n).trans
    (poly_eq_of_norm (values [N n]) (e2 (1+2*var 0) 2 - e2 1 2)
      (840*(var 0*var 0)) rfl)

theorem odd_grid_2 (n : Nat) :
    3*series 1 2 2 n = N n*(4*N n*N n-1) := by
  apply imul_cancel_ne_zero_af (show (420 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_2 1 2 n).trans
    (poly_eq_of_norm (values [N n]) (e3 (1+2*var 0) 2 - e3 1 2)
      (420*(var 0*(4*var 0*var 0-1))) rfl)

theorem odd_grid_3 (n : Nat) :
    series 1 2 3 n = N n*N n*(2*N n*N n-1) := by
  apply imul_cancel_ne_zero_af (show (1680 : Int) ≠ 0 by decide)
  exact (progression_3 1 2 n).trans
    (poly_eq_of_norm (values [N n]) (e4 (1+2*var 0) 2 - e4 1 2)
      (1680*(var 0*var 0*(2*var 0*var 0-1))) rfl)

theorem odd_grid_4 (n : Nat) :
    15*series 1 2 4 n = N n*(48*N n*N n*N n*N n-40*N n*N n+7) := by
  apply imul_cancel_ne_zero_af (show (140 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_4 1 2 n).trans
    (poly_eq_of_norm (values [N n]) (e5 (1+2*var 0) 2 - e5 1 2)
      (140*(var 0*(48*var 0*var 0*var 0*var 0-40*var 0*var 0+7))) rfl)

theorem odd_grid_5 (n : Nat) :
    3*series 1 2 5 n = N n*N n*(16*N n*N n*N n*N n-20*N n*N n+7) := by
  apply imul_cancel_ne_zero_af (show (840 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  exact (progression_5 1 2 n).trans
    (poly_eq_of_norm (values [N n]) (e6 (1+2*var 0) 2 - e6 1 2)
      (840*(var 0*var 0*(16*var 0*var 0*var 0*var 0-20*var 0*var 0+7))) rfl)

theorem sum_of_cubes (n : Nat) : sum 3 n = sq (sum 1 n) := by
  apply imul_cancel_ne_zero_af (show (4 : Int) ≠ 0 by decide)
  rw [faulhaber_3]
  have h := congrArg sq (faulhaber_1 n)
  exact (poly_eq_of_norm (values [N n])
    (var 0*var 0*(var 0+1)*(var 0+1)) (var 0*(var 0+1)*(var 0*(var 0+1))) rfl).trans
    (h.symm.trans (poly_eq_of_norm (values [sum 1 n]) ((2*var 0)*(2*var 0))
      (4*(var 0*var 0)) rfl))

theorem fifth_in_triangular (n : Nat) :
    3*sum 5 n = sq (sum 1 n) * (4*sum 1 n - 1) := by
  apply imul_cancel_ne_zero_af (show (4 : Int) ≠ 0 by decide)
  rw [← imul_assoc]
  have h := congrArg (fun t : Int => sq t * (2*t-1)) (faulhaber_1 n)
  exact (faulhaber_5 n).trans ((poly_eq_of_norm (values [N n])
    (var 0*var 0*(var 0+1)*(var 0+1)*(2*var 0*var 0+2*var 0-1))
    (var 0*(var 0+1)*(var 0*(var 0+1))*(2*(var 0*(var 0+1))-1)) rfl).trans
    (h.symm.trans (poly_eq_of_norm (values [sum 1 n]) ((2*var 0)*(2*var 0)*(2*(2*var 0)-1))
      (4*(var 0*var 0*(4*var 0-1))) rfl)))

end ExactCert9.Bernoulli
