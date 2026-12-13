import BedrockTheorems.Tensor
import BedrockTheorems.FrameAlgebra
import BedrockTheorems.Overlap

/-!
# Row and column conventions

For the column Gram, each diagonal entry already accounts for its entire
row's squared norm. Hence all off-diagonal entries vanish.
-/

namespace Bedrock.Frame
open CoreInit

variable {A : Type} [DecidableEq A]

theorem columnEnergy (I : Index A) (X : A → A → Int) (h : Hadamard I X) (i : A) :
    let c := combine I X (trans X i)
    dot I c c = size I * size I := by
  let u := trans X i
  let c := combine I X u
  have row (k : A) : dot I (X k) c = size I * u k := by
    change dot I (X k) (combine I X u) = _
    rw [dotSym, dual, dotSym I u]
    have inner (j : A) : dot I (X j) (X k) = size I * delta k j :=
      (dotSym I (X j) (X k)).trans (h.2 k j)
    rw [dotExt I inner, dotScale, dotDelta]
  change dot I (combine I X u) c = _
  rw [dual, dotSym I u, dotExt I row, dotScale, dotSelf I u (fun k => h.1 k i)]

theorem transposeHadamard (I : Index A) (X : A → A → Int) (h : Hadamard I X) :
    Hadamard I (trans X) := by
  refine ⟨fun i j => h.1 j i, ?_⟩
  intro i j
  have d := dotSelf I (trans X i) (fun k => h.1 k i)
  cases decEq i j with
  | isTrue e => rw [← e, deltaSelf, zmul_one, d]
  | isFalse ne =>
    let c := combine I X (trans X i)
    have bound := pairLe I (fun k => c k * c k) (fun k => zsq_nonneg (c k)) i j ne
    change c i*c i + c j*c j ≤ dot I c c at bound
    have norm : dot I c c = size I * size I := columnEnergy I X h i
    have diag : c i = size I := d
    rw [norm, diag] at bound
    have small : c j*c j ≤ 0 := zle_of_add_le_add_left (c := size I * size I)
      (by rw [zadd_zero]; exact bound)
    rw [deltaNe ne, zmul_zero]
    exact (zsq_eq_zero_iff _).mp (zle_antisymm small (zsq_nonneg _))

/-- Starting from HᵀH = hI and sign entries, construct a sign matrix of
order 2h^d and certify both its row and its column Gram. -/
theorem columnLift (I : Index A) (X : A → A → Int) (sign : ∀ i j, UnitSign (X i j))
    (columns : ∀ i j, dot I (trans X i) (trans X j) = size I * delta i j) (d : Nat) :
    ∃ (B : Type) (_ : DecidableEq B) (J : Index B) (Y : B → B → Int),
      J.xs.length = 2*I.xs.length^d ∧ Hadamard J Y ∧
      ∀ i j, dot J (trans Y i) (trans Y j) = size J * delta i j := by
  have h : Hadamard I X := transposeHadamard I (trans X) ⟨fun i j => sign j i,columns⟩
  obtain ⟨B,eq,J,Y,len,hy⟩ := lift I X h d
  exact ⟨B,eq,J,Y,len,hy,(transposeHadamard J Y hy).2⟩

end Bedrock.Frame
