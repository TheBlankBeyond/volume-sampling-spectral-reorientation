import VolumePaper.PairEndPrimaryOff
import VolumePaper.PairEndDiffuseLabels

namespace VolumePaper.PairEnd
open Finset Matrix VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Realize the primary and constant-diagonal secondary covariances
simultaneously on the original spectral labels. Every entry used by the
physical pair game refers to this single orthogonal orientation. -/
theorem physical_inverse_blocks {n h S : ℕ} (hS : 0<S)
    (E : (Cell (2*h) ⊕ Fin S)≃Fin n) (w : Fin n → ℝ)
    (a : Fin 3 → ℝ) (b : Fin 3 → Fin (2*h) → ℝ)
    (hs : ∀x,w (E (.inl x))=cellWeights a b x) (Q : Square 3) (hQ : Orthogonal Q) :
    let avg := (∑i : Fin S,w (E (.inr i)))/(S:ℝ)
    ∃ O : Square n,Orthogonal O ∧
      (∀x y,orientation w O (E (.inl x)) (E (.inl y))=primaryCov (Hartley.oddBasis h) Q a b x y) ∧
      (∀i,orientation w O (E (.inr i)) (E (.inr i))=avg) ∧
      (∀x i,orientation w O (E (.inl x)) (E (.inr i))=0) ∧
      (∀x i,orientation w O (E (.inr i)) (E (.inl x))=0) := by
  classical
  let z (i : Fin S) := w (E (.inr i))
  let avg := (∑i,z i)/(S:ℝ)
  have hn : (S:ℝ)≠0 := by exact_mod_cast hS.ne'
  obtain ⟨U,hU,hdiag⟩ := orientation_constant_diagonal z avg (by dsimp [avg]; field_simp)
  let P := primaryBasis (Hartley.oddBasis h) Q
  let M := fromBlocks P 0 0 U
  let O := M.submatrix E.symm E.symm
  have hp : Pᵀ*P=1 := primary_basis_orthogonal _ _ (Hartley.odd_basis_parseval h) hQ
  have ho : Orthogonal O := by
    unfold Orthogonal Parseval O M
    rw [transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
    simp [hp,show Uᵀ*U=1 from hU,fromBlocks_one]
  have he : diagonal w=(fromBlocks (diagonal (cellWeights a b)) 0 0 (diagonal z)).submatrix E.symm E.symm := by
    rw [fromBlocks_diagonal]
    ext i j
    obtain ⟨i,rfl⟩ := E.surjective i
    obtain ⟨j,rfl⟩ := E.surjective j
    cases i <;> cases j <;> simp [z,Matrix.submatrix_apply,diagonal_apply,hs]
  have V : orientation w O=(fromBlocks (primaryCov (Hartley.oddBasis h) Q a b) 0 0
      (orientation z U)).submatrix E.symm E.symm := by
    simp only [primaryCov,orientation,O,he,transpose_submatrix,submatrix_mul_equiv,M,
      fromBlocks_transpose,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,transpose_zero]
    rfl
  refine ⟨O,ho,?_,?_,?_,?_⟩
  · intro x y; simp [V,Matrix.submatrix_apply]
  · intro i; simpa [V,Matrix.submatrix_apply] using hdiag i
  · intro x i; simp [V,Matrix.submatrix_apply]
  · intro x i; simp [V,Matrix.submatrix_apply]

end VolumePaper.PairEnd
