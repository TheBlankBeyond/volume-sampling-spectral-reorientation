import VolumePaper.FixedEndPileFloor

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Grouped axis coordinates transfer all protective floors into the actual
prescribed global tail covariance. The nonnegative noise on the unused
group-signal axes is retained in the physical orientation. -/
theorem physical_pile_covariance_floor {n N : ℕ} (d : Fin N → ℕ)
    (P : ∀ i, Square (d i+1)) (J : ∀ i, Finset (Fin (d i+1))) (ell : Fin N → ℝ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin N ⊕ (Σ i, Fin (d i))) ≃ Fin n)
    (O : Square n) (w : Fin n → ℝ) (hw : ∀ i, 0≤w (f (.inl i)))
    (hrow : ∀ i a j, O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ)
    (hcross : ∀ i j, i≠j → ∀ a l, O (e ⟨i,a⟩) (f (.inr ⟨j,l⟩))=0)
    (hq : ∀ i, let u := fun j : Fin (d i) => w (f (.inr ⟨i,j⟩))
      let v := fun a : J i => P i a.val 0
      (principal (orientation (Fin.cons 0 u) (P i)) (J i)-ell i • vecMulVec v v).PosSemidef) :
    let F := fun a : (Σ i,J i) => e ⟨a.1,a.2.val⟩
    let S : Matrix (Σ i,J i) (Fin N) ℝ := fun a i => if a.1=i then P a.1 a.2.val 0 else 0
    ((orientation w O).submatrix F F-S*diagonal ell*Sᵀ).PosSemidef := by
  let F := fun a : (Σ i,J i) => e ⟨a.1,a.2.val⟩
  let S : Matrix (Σ i,J i) (Fin N) ℝ := fun a i => if a.1=i then P a.1 a.2.val 0 else 0
  let u (i) (j : Fin (d i)) := w (f (.inr ⟨i,j⟩))
  let v (i) (a : J i) := P i a.val 0
  let Q (i) := principal (orientation (Fin.cons 0 (u i)) (P i)) (J i)
  let Y := O.submatrix F (fun i => f (.inl i))
  let Z := O.submatrix F (fun i => f (.inr i))
  let R (i) := (P i).submatrix (fun j : J i => j.val) Fin.succ
  let V := diagonal (fun i => w (f (.inl i)))
  have hZ : Z=blockDiagonal' R := by
    ext ⟨i,a⟩ ⟨j,l⟩
    by_cases h : i=j
    · subst j; simpa [Z,F,R,blockDiagonal'_apply] using hrow i a.val l
    · simpa [Z,F,R,blockDiagonal'_apply,h] using hcross i j h a.val l
  have hQ i : Q i=R i*diagonal (u i)*(R i)ᵀ := by
    ext a b
    change orientation (Fin.cons 0 (u i)) (P i) a.val b.val=_
    rw [pairtail_orient_entry,Fin.sum_univ_succ,Matrix.mul_apply]
    simp only [Fin.cons_zero,Fin.cons_succ,mul_zero,zero_mul,zero_add,Matrix.mul_diagonal,R,
      transpose_apply,submatrix_apply]
  have Kdecomp : (orientation w O).submatrix F F=Y*V*Yᵀ+
      Z*diagonal (fun ij => u ij.1 ij.2)*Zᵀ := by
    ext a b
    change orientation w O (F a) (F b)=_+_
    rw [pairtail_orient_entry,←f.sum_comp,Fintype.sum_sum_type]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,submatrix_apply,Y,V,Z,u]
    simp only [diagonal_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  have hblocks : Z*diagonal (fun ij => u ij.1 ij.2)*Zᵀ=blockDiagonal' Q := by
    rw [hZ,←blockDiagonal'_diagonal,blockDiagonal'_transpose,←blockDiagonal'_mul,
      ←blockDiagonal'_mul]
    exact congrArg blockDiagonal' (funext (fun i => (hQ i).symm))
  change ((orientation w O).submatrix F F-S*diagonal ell*Sᵀ).PosSemidef
  rw [Kdecomp,hblocks,add_sub_assoc]
  have hy : (Y*V*Yᵀ).PosSemidef := (posSemidef_diagonal_iff.mpr hw).mul_mul_conjTranspose_same Y
  exact hy.add (selected_pile_sum_floor Q v ell hq)

end
end VolumePaper.FixedEnd
