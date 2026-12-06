import VolumePaper.PairEndDirectCovFloor
import VolumePaper.PairEndDirectEqualize

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- A real right rotation on the leading plane changes each omission
covariance by the same orthogonal conjugation and keeps the reserve column. -/
theorem rotate_group_frame (V : Square 3) (vorth : Orthogonal V) (R : Square 2) (rorth : Orthogonal R) :
    ∃U : Square 3, Orthogonal U ∧ (∀i,U i (Fin.last 2)=V i (Fin.last 2)) ∧
      ∀l : Fin 3,U.submatrix l.succAbove Fin.castSucc=V.submatrix l.succAbove Fin.castSucc*R := by
  let H : Square 3 := !![R 0 0,R 0 1,0;R 1 0,R 1 1,0;0,0,1]
  have ort : Orthogonal H := by
    have norm (i j : Fin 2) : R 0 i*R 0 j+R 1 i*R 1 j=(1:Square 2) i j := by
      simpa only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply] using congrArg (fun P : Square 2 => P i j) rorth
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [H,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply] <;>
      first | simpa [Matrix.one_apply] using norm 0 0 | simpa [Matrix.one_apply] using norm 0 1
            | simpa [Matrix.one_apply] using norm 1 0 | simpa [Matrix.one_apply] using norm 1 1
  refine ⟨V*H,?_,?_,?_⟩
  · change (V*H)ᵀ*(V*H)=1
    rw [transpose_mul,←Matrix.mul_assoc,Matrix.mul_assoc Hᵀ Vᵀ,show Vᵀ*V=1 from vorth,Matrix.mul_one]
    exact ort
  · intro i
    simp [H,Matrix.mul_apply,Fin.sum_univ_succ,Fin.last]
  · intro l
    ext i j
    fin_cases j <;> simp [H,Matrix.mul_apply,Fin.sum_univ_succ]

theorem rotated_interpolation (X G R : Square 2) (ro : Orthogonal R) :
    (X*R)⁻¹*G*(X*R)⁻¹ᵀ=Rᵀ*(X⁻¹*G*X⁻¹ᵀ)*R := by
  have ri : Rᵀ=R⁻¹ := inv_eq_left_inv ro |>.symm
  rw [Matrix.mul_inv_rev,←ri,transpose_mul,transpose_transpose]
  simp only [Matrix.mul_assoc]

end
end VolumePaper.PairEnd
