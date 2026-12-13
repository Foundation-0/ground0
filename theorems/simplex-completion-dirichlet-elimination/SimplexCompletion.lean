import Branches
import Gram
import Dimension
import Witnesses
import EdgeSplit
import Counts
import DirichletElimination

/-! Concrete direct-motion base for the counting theorem. Fixing the ordered
noncollinear face removes all direct Euclidean motions. Scaling by 25 makes
the reflection of the first apex integral as well. -/
namespace Simplex.Support
open SimplexCompletion.Counts
open CoreInit

def scale25 (x : Point) : Point := (25*x.1,25*x.2.1,25*x.2.2)
def otherU : Point := (-48,0,14)

def placements := {w : Point × Point //
  bars 1 (scale25 b) (scale25 c) (scale25 u) (scale25 v) =
    bars 1 (scale25 b) (scale25 c) w.1 w.2 ∧
  jac 1 (scale25 b) (scale25 c) w.1 w.2 ≠ 0}

private def pick (x y : Point) (i : Fin 2) := if i.val = 0 then x else y

private theorem pickDistinct {x y : Point} (ne : x ≠ y) : Distinct (pick x y) := by
  have one {k : Fin 2} (nz : k.val ≠ 0) : k.val = 1 :=
    Nat.le_antisymm (Nat.le_of_succ_le_succ k.isLt) (Nat.pos_of_ne_zero nz)
  intro i j same
  unfold pick at same
  apply Fin.ext
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi] at same
    by_cases hj : j.val = 0
    · exact hi.trans hj.symm
    rw [ite_eq_right hj] at same
    exact False.elim (ne same)
  rw [ite_eq_right hi] at same
  by_cases hj : j.val = 0
  · rw [ite_eq_left hj] at same
    exact False.elim (ne same.symm)
  exact (one hi).trans (one hj).symm

def signedPlacement (i j : Fin 2) : placements := by
  refine ⟨(pick (scale25 u) otherU i, pick (scale25 v) (scale25 reflected) j), ?_⟩
  dsimp only [pick]
  split <;> split <;> exact ⟨rfl, by decide⟩

def supportCatalog : Catalog where
  Host n := PLift (n = 5)
  Regular _ := placements

theorem signBase : SignBase supportCatalog := by
  refine ⟨PLift.up rfl, signedPlacement, ?_, ?_⟩
  · intro i j k l e
    exact pickDistinct (x := scale25 u) (y := otherU) (by decide) i j
      (congrArg (fun p : placements => p.val.1) e)
  · intro i j k e
    exact pickDistinct (x := scale25 v) (y := scale25 reflected) (by decide) j k
      (congrArg (fun p : placements => p.val.2) e)

theorem fourRegular : Has supportCatalog 5 4 := fourSigns signBase
end Simplex.Support
