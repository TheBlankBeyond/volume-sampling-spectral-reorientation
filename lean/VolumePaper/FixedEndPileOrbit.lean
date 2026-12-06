import VolumePaper.FixedEndGroups
import VolumePaper.MultiEndDirectOrientation

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- Prescribed orthogonal contrasts may be mounted on an arbitrary Parseval
signal frame in one physical orbit. This is the assembly argument of
MultiEnd.orient_noise_piles with the group matrices kept as inputs. -/
theorem orbit_of_group_matrices {N r n : ℕ} (d : Fin N → ℕ)
    (P : ∀ i, Square (d i+1)) (hP : ∀ i, Orthogonal (P i))
    (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (f : (Fin N ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (hV : Parseval V) :
    ∃ (O : Square n) (W : Square N), Orthogonal O ∧ Orthogonal W ∧
      (∀ i j,W i (idx j)=V i j) ∧
      (∀ i a j, O (e ⟨i,a⟩) (f (.inl j)) = P i a 0*W i j) ∧
      (∀ i a j, O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩)) = P i a j.succ) ∧
      (∀ i j, i≠j → ∀ a z, O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0) := by
  classical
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
  refine ⟨O,W,hO,hW,frame,?_,?_,?_⟩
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

/-- A single physical orthogonal matrix combines every prescribed sorted
contrast spectrum, one arbitrary signal frame, and protection on every
nonempty subset of every group, simultaneously. -/
theorem orient_protective_groups {N r n : ℕ} (d : Fin N → ℕ)
    (u : ∀ i, Fin (d i) → ℝ) (hu : ∀ i j, 0<u i j) (hs : ∀ i, Antitone (u i))
    {A : ℝ} (ha : 0≤A) (hcap : ∀ i j, u i j≤A)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (f : (Fin N ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (idx : Fin r ↪ Fin N) (V : RMat N r) (hV : Parseval V) :
    ∃ (O : Square n) (W : Square N) (P : ∀ i,Square (d i+1)),
      Orthogonal O ∧ Orthogonal W ∧ (∀ i, Orthogonal (P i)) ∧
      (∀ i j,W i (idx j)=V i j) ∧
      (∀ i a j, O (e ⟨i,a⟩) (f (.inl j)) = P i a 0*W i j) ∧
      (∀ i a j, O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩)) = P i a j.succ) ∧
      (∀ i j, i≠j → ∀ a z, O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0) ∧
      ∀ i (J : Finset (Fin (d i+1))), J.Nonempty →
        let v := fun j : J => P i j.val 0
        let ell := ((∑ j, u i j)-((J.card:ℝ)-1)*A)/J.card
        (principal (orientation (Fin.cons 0 (u i)) (P i)) J - ell • vecMulVec v v).PosSemidef := by
  choose P hP hbound using fun i => protective_group_blocks (u i) (hu i) (hs i) ha (hcap i)
  obtain ⟨O,W,hO,hW,hV',hrow,hcontrast,hcross⟩ := orbit_of_group_matrices d P hP e f idx V hV
  exact ⟨O,W,P,hO,hW,hP,hV',hrow,hcontrast,hcross,hbound⟩

end
end VolumePaper.FixedEnd
