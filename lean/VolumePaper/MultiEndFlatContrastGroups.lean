import VolumePaper.MultiEndCosineContrasts
import VolumePaper.MultiEndDirectOrientation

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- Every original row belongs to a group with a flat signal coordinate
and uniformly bounded individual real contrast eigenvectors. -/
theorem orient_flat_contrast_groups {N r n : ℕ} (d : Fin N→ℕ)
    (e : (Σi,Fin (d i+1))≃Fin n) (f : (Fin N⊕(Σi,Fin (d i)))≃Fin n)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (pv : Parseval V) :
    ∃(O : Square n) (W : Square N) (P : ∀i,Square (d i+1)),
      Orthogonal O ∧ Orthogonal W ∧ (∀i,Orthogonal (P i)) ∧ (∀i j,W i (idx j)=V i j) ∧
      (∀i a j,O (e ⟨i,a⟩) (f (.inl j))=P i a 0*W i j) ∧
      (∀i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ) ∧
      (∀i j,i≠j → ∀a z,O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0) ∧
      (∀i a,P i a 0=(sqrt (d i+1:ℕ))⁻¹) ∧ ∀i a j,(P i a j)^2≤2/(d i+1:ℕ) := by
  classical
  choose P hP flat limit using fun i=>real_flat_group_contrasts (d i+1) (Nat.zero_lt_succ _)
  obtain ⟨W,hW,frame⟩ := extend_parseval idx V pv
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
  refine ⟨O,W,P,hO,hW,hP,frame,?_,?_,?_,flat,limit⟩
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

/-- A single representative has this uniform contrast variance after
the row is rescaled to unit group loading. There is no population factor
on the right. -/
theorem flat_contrast_variance {q : ℕ} (qp : 0<q) (v : Fin q→ℝ) (vn : ∀i,0≤v i)
    (O : Square q) (flat : ∀i j,(O i j)^2≤2/(q:ℝ)) (i : Fin q) :
    (q:ℝ)*(∑j,v j*(O i j)^2)≤2*∑j,v j := by
  have qr : 0<(q:ℝ) := by exact_mod_cast qp
  have h := sum_le_sum (s:=univ) (fun j _=>mul_le_mul_of_nonneg_left (flat i j) (vn j))
  rw [←sum_mul] at h
  calc (q:ℝ)*(∑j,v j*(O i j)^2)≤(q:ℝ)*((∑j,v j)*(2/q)) := mul_le_mul_of_nonneg_left h qr.le
       _ = _ := by field_simp

#print axioms orient_flat_contrast_groups
#print axioms flat_contrast_variance
end VolumePaper.MultiEnd
