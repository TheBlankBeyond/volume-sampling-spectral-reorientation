import VolumePaper.PairEndDirectCorrection
import VolumePaper.PairEndDirectSoulesOrbit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Residual on the genuine selected indices after an invertible observation
basis change which makes the weighted row vectors orthogonal. -/
theorem orthogonal_measurement_residual {n r : ℕ} (v : Fin n → ℝ) (vp : ∀i,0<v i)
    (O : Square n) (ho : Orthogonal O) (I : Finset (Fin n)) (e : Fin r ≃ I)
    (X : Square r) (unit : X.det≠0) (Y : RMat r n) (g : Fin r → ℝ) (gp : ∀i,0<g i)
    (rows : O.submatrix (fun j => (e j).val) id=X*Y)
    (weights : Y*diagonal v*Yᵀ=diagonal g) :
    residual (orientation v O) I=(∑j,v j)-∑i,((∑j,(v j)^2*(Y i j)^2)/g i) := by
  let K := orientation v O
  let d := fun j => (v j)^2
  let z := fun j => (e j).val
  have square : K*K=orientation d O := by
    unfold K orientation
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc Oᵀ O,show Oᵀ*O=1 from ho,Matrix.one_mul,
      ←Matrix.mul_assoc (diagonal v) (diagonal v),diagonal_mul_diagonal]
    simp [d,pow_two]
  have cov (w : Fin n → ℝ) : (principal (orientation w O) I).submatrix e e=
      X*(Y*diagonal w*Yᵀ)*Xᵀ := by
    have hh : (principal (orientation w O) I).submatrix e e=
        (O.submatrix z id)*diagonal w*(O.submatrix z id)ᵀ := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [principal,Matrix.submatrix_apply,pairtail_orient_entry,Matrix.mul_diagonal,
        Matrix.transpose_apply,id_eq,z]
    rw [hh,show O.submatrix z id=X*Y from rows,transpose_mul]
    simp only [Matrix.mul_assoc]
  let N := Y*diagonal d*Yᵀ
  have qq : ∀i,N i i=∑j,d j*(Y i j)^2 := by
    intro i
    dsimp [N];rw [Matrix.mul_apply];simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    exact sum_congr rfl (fun j _ => by ring)
  have first := cov v
  rw [weights] at first
  have second := cov d
  change (principal (orientation d O) I).submatrix e e=X*N*Xᵀ at second
  have lhs : ((principal K I)⁻¹*principal (K*K) I).trace=
      ((X*diagonal g*Xᵀ)⁻¹*(X*N*Xᵀ)).trace := by
    rw [←first,←second,←square,inv_submatrix_equiv,submatrix_mul_equiv]
    exact (e.sum_comp (fun j => ((principal K I)⁻¹*principal (K*K) I) j j)).symm
  have xx : X⁻¹*X=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr unit)
  have tt : Xᵀ*Xᵀ⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa using unit))
  have simplify : ((X*diagonal g*Xᵀ)⁻¹*(X*N*Xᵀ)).trace=((diagonal g)⁻¹*N).trace := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    have eq : (Xᵀ⁻¹*((diagonal g)⁻¹*X⁻¹))*(X*N*Xᵀ)=Xᵀ⁻¹*((diagonal g)⁻¹*N)*Xᵀ := by
      simp only [Matrix.mul_assoc,←Matrix.mul_assoc X⁻¹ X,xx,Matrix.one_mul]
    rw [eq,trace_mul_cycle,tt,Matrix.one_mul]
  have inv : (diagonal g)⁻¹=diagonal (fun i => (g i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,←Matrix.diagonal_one]
    congr 1;funext i;exact mul_inv_cancel₀ (gp i).ne'
  rw [physical_covariance_moments _ (orientation_posDef v vp O ho),show (orientation v O).trace=∑j,v j from universal_trace_orientation _ _ ho,
    lhs,simplify,inv]
  congr 1
  apply sum_congr rfl
  intro i _
  change ((diagonal (fun j => (g j)⁻¹))*N) i i=_
  rw [Matrix.diagonal_mul,qq,div_eq_inv_mul]

end
end VolumePaper.PairEnd

