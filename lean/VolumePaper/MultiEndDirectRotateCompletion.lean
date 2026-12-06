import VolumePaper.MultiEndDirectComplement
import Mathlib.Data.Matrix.Block

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Rotate just the bridge columns inside the actual orthogonal completion,
keeping every head row loading used in the nonbridge tests. -/
theorem rotated_bridge_completion {N r b : ℕ} (α : (Fin r⊕Fin b)≃Fin N)
    (O : Square N) (ort : Orthogonal O) (Z : RealOrthogonal b) :
    let U := O.submatrix id (fun i=>α (.inl i))
    let W := O.submatrix id (fun i=>α (.inr i))
    ∃P : Square N,Orthogonal P ∧ (∀i j,P i (α (.inl j))=U i j) ∧
      ∀i j,P i (α (.inr j))=(W*Z.val) i j := by
  let D := Matrix.fromBlocks (1 : Square r) 0 0 Z.val
  let Q := D.submatrix α.symm α.symm
  have ds : Dᵀ*D=1 := by
    simp [D,fromBlocks_transpose,fromBlocks_multiply,show Z.valᵀ*Z.val=1 from Z.property.1,fromBlocks_one]
  have qo : Qᵀ*Q=1 := by
    change (D.submatrix α.symm α.symm)ᵀ*D.submatrix α.symm α.symm=1
    rw [transpose_submatrix,submatrix_mul_equiv,ds]
    ext i j; simp [Matrix.submatrix_apply,Matrix.one_apply,α.symm.injective.eq_iff]
  have po : Orthogonal (O*Q) := by
    change (O*Q)ᵀ*(O*Q)=1
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Oᵀ O,show Oᵀ*O=1 from ort,Matrix.one_mul,qo]
  refine ⟨O*Q,po,?_,?_⟩
  · intro i j
    rw [Matrix.mul_apply,←α.sum_comp,Fintype.sum_sum_type]
    simp [Q,D,Matrix.submatrix_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.one_apply,mul_ite]
  · intro i j
    rw [Matrix.mul_apply,←α.sum_comp,Fintype.sum_sum_type]
    simp [Q,D,Matrix.submatrix_apply,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.mul_apply]

#print axioms rotated_bridge_completion
end VolumePaper.MultiEnd
