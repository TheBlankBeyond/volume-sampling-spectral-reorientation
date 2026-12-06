import VolumePaper.MultiEndPiles
import VolumePaper.MultiEndBlocks
import Mathlib.Data.Matrix.Block

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Split a disjoint union of physical group coordinates into one signal
coordinate per group and all its orthogonal contrast coordinates. -/
def pileAxes {N : ℕ} (d : Fin N → ℕ) :
    Fin N ⊕ (Σ i,Fin (d i)) ≃ (Σ i,Fin (d i+1)) where
  toFun
    | .inl i => ⟨i,0⟩
    | .inr ⟨i,j⟩ => ⟨i,j.succ⟩
  invFun := fun ⟨i,j⟩ => Fin.cases (.inl i) (fun t => .inr ⟨i,t⟩) j
  left_inv := by rintro (i|⟨i,j⟩) <;> simp
  right_inv := by rintro ⟨i,j⟩; refine Fin.cases ?_ (fun t => ?_) j <;> simp

/-- Construct a single physical orthogonal orientation realizing prescribed
noise eigenvalues in disjoint piles and any chosen Parseval signal frame.
Its group signal columns have exactly the Schur--Horn row loadings, each
single-row contrast variance equals the pile mass times the loading squared,
and contrast eigenvectors from other groups vanish on that group. -/
theorem orient_noise_piles {N r n : ℕ} (d : Fin N → ℕ)
    (u : ∀ i,Fin (d i) → ℝ) (hu : ∀ i j,0<u i j)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (f : (Fin N ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (hV : Parseval V) :
    ∃ (O : Square n) (W : Square N) (P : ∀ i,Square (d i+1)),
      Orthogonal O ∧ Orthogonal W ∧ (∀ i, Orthogonal (P i)) ∧
      (∀ i j,W i (idx j)=V i j) ∧
      (∀ i a j, O (e ⟨i,a⟩) (f (.inl j)) = P i a 0*W i j) ∧
      (∀ i a j, O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩)) = P i a j.succ) ∧
      (∀ i j, i≠j → ∀ a z, O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0) ∧
      ∀ i a, P i a 0 ≠ 0 ∧
        (∑ j : Fin (d i),u i j*(P i a j.succ)^2)=(∑ j,u i j)*(P i a 0)^2 := by
  classical
  choose P hP spec using fun i => physical_noise_pile (u i) (hu i)
  obtain ⟨W,hW,frame⟩ := extend_parseval idx V hV
  let L := blockDiagonal' P
  let A := pileAxes d
  let M := fromBlocks W 0 0 (1 : Matrix (Σ i,Fin (d i)) (Σ i,Fin (d i)) ℝ)
  let R := L.submatrix id A * M
  let O : Square n := R.submatrix e.symm f.symm
  have lo : Lᵀ*L=1 := by
    rw [show L=blockDiagonal' P from rfl,blockDiagonal'_transpose,←blockDiagonal'_mul]
    exact (congrArg blockDiagonal' (funext hP)).trans blockDiagonal'_one
  have mo : Mᵀ*M=1 := by
    simp [M,fromBlocks_transpose,fromBlocks_multiply,show Wᵀ*W=1 from hW,fromBlocks_one]
  have hR : Rᵀ*R=1 := by
    let C := L.submatrix id A
    have co : Cᵀ*C=1 := by
      rw [show C=L.submatrix id A from rfl,transpose_submatrix]
      change Lᵀ.submatrix A (Equiv.refl _) * L.submatrix (Equiv.refl _) A = _
      rw [submatrix_mul_equiv,lo]
      ext i j
      simp only [Matrix.submatrix_apply,Matrix.one_apply,A.injective.eq_iff]
    change (C*M)ᵀ*(C*M)=_
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Cᵀ C,co,Matrix.one_mul,mo]
  have hO : Orthogonal O := by
    unfold Orthogonal Parseval O
    rw [transpose_submatrix,submatrix_mul_equiv,hR]
    ext i j
    simp only [Matrix.submatrix_apply,Matrix.one_apply,f.symm.injective.eq_iff]
  have term (i : Fin N) (a : Fin (d i+1)) (x) :
      O (e ⟨i,a⟩) (f x) =
      (∑ j : Fin N,L ⟨i,a⟩ ⟨j,0⟩*M (.inl j) x)+
      ∑ j : (Σ z,Fin (d z)),L ⟨i,a⟩ ⟨j.1,j.2.succ⟩*M (.inr j) x := by
    simp only [O,R,Matrix.submatrix_apply,Equiv.symm_apply_apply,Matrix.mul_apply,
      Fintype.sum_sum_type,id_eq]
    rfl
  have cross (i j : Fin N) (a : Fin (d i+1)) (b : Fin (d j+1)) (hi : i≠j) :
      L ⟨i,a⟩ ⟨j,b⟩=0 := by simp [L,blockDiagonal'_apply,hi,Ne.symm hi]
  have eqrow (i : Fin N) (a b : Fin (d i+1)) : L ⟨i,a⟩ ⟨i,b⟩=P i a b := by
    simp [L,blockDiagonal'_apply]
  refine ⟨O,W,P,hO,hW,hP,frame,?_,?_,?_,?_⟩
  · intro i a j
    rw [term]
    simp only [M,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,mul_zero,sum_const_zero,add_zero]
    rw [Finset.sum_eq_single i]
    · rw [eqrow]
    · intro z _ hz
      rw [cross _ _ _ _ (Ne.symm hz),zero_mul]
    · simp
  · intro i a j
    rw [term]
    simp only [M,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,mul_zero,
      sum_const_zero,zero_add,Matrix.one_apply,mul_ite,mul_one,sum_ite_eq',mem_univ,if_true]
    exact eqrow _ _ _
  · intro i j h a z
    rw [term]
    simp only [M,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,mul_zero,
      sum_const_zero,zero_add,Matrix.one_apply,mul_ite,mul_one,sum_ite_eq',mem_univ,if_true]
    exact cross _ _ _ _ h
  · intro i a
    have h := (spec i).2.2 a
    refine ⟨h.1,?_⟩
    rw [←h.2.1,VolumePaper.PairTail.pairtail_orient_entry,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_zero,zero_mul,zero_add]
    apply sum_congr rfl
    intro j _
    ring

#print axioms orient_noise_piles
end VolumePaper.MultiEnd
