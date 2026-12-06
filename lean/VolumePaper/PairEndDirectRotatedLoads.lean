import VolumePaper.PairEndDirectFrameRotation
import VolumePaper.PairEndDirectRotation

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

theorem rotated_three_interpolation (T s : Fin 3 → ℝ) (A z g : ℝ) (ap : 0≤A) (gp : 0≤g)
    (floor : ∀i,g≤T i) (sp : ∀i,0<s i) (sumS : ∑i,s i=1) (mass : A+∑i,T i=1)
    (eqz : ∀i,(∑j,(A+T j)*s j)/s i=z+2*(A+T i)) :
    ∃ U : Square 3,Orthogonal U ∧
      ∀l : Fin 3, let X := U.submatrix l.succAbove Fin.castSucc
        let w := fun i => U (l.succAbove i) (Fin.last 2)
        let G := A • vecMulVec w w+diagonal (T ∘ l.succAbove)
        let Q := X⁻¹*G*X⁻¹ᵀ
        X.det≠0 ∧ Q.trace=1+z ∧ (Q-g • 1).PosSemidef ∧ Q 1 1≤3*(1+z)/4-g/2 := by
  obtain ⟨V,vo,col,inter⟩ := equalized_group_interpolation T s A z sp sumS mass eqz
  let X (l : Fin 3) := V.submatrix l.succAbove Fin.castSucc
  let w (l : Fin 3) := fun i => V (l.succAbove i) (Fin.last 2)
  let G (l : Fin 3) := A • vecMulVec (w l) (w l)+diagonal (T ∘ l.succAbove)
  let Q (l : Fin 3) := (X l)⁻¹*G l*(X l)⁻¹ᵀ
  have f (l : Fin 3) : (Q l-g • 1).PosSemidef := by
    apply group_covariance_floor (X l) (w l) (T ∘ l.succAbove) A g ap gp (fun i => floor _) (inter l).1
    ext i j
    have H := congrArg (fun M : Square 3 => M (l.succAbove i) (l.succAbove j))
      (show V*Vᵀ=1 from mul_eq_one_comm.mp vo)
    change (∑a,V (l.succAbove i) a*V (l.succAbove j) a)=(1:Square 3) _ _ at H
    rw [Fin.sum_univ_castSucc] at H
    simp only [Matrix.one_apply,Fin.succAbove_right_inj] at H
    change (∑a : Fin 2,V (l.succAbove i) a.castSucc*V (l.succAbove j) a.castSucc)=
      (1:Square 2) i j-V (l.succAbove i) (Fin.last 2)*V (l.succAbove j) (Fin.last 2)
    simpa only [eq_sub_iff_add_eq,Matrix.one_apply] using H
  obtain ⟨R,ro,bnd⟩ := three_covariance_rotation Q g (1+z) f (fun i => (inter i).2)
  obtain ⟨U,uo,last,head⟩ := rotate_group_frame V vo R ro
  refine ⟨U,uo,?_⟩
  have rdet : R.det≠0 := by
    have h := congrArg Matrix.det (show Rᵀ*R=1 from ro)
    rw [det_mul,det_transpose,det_one] at h
    intro zero
    simp [zero] at h
  intro l
  dsimp only
  simp_rw [last]
  rw [head]
  change (X l*R).det≠0 ∧ _
  rw [det_mul,rotated_interpolation _ _ R ro]
  have fl := (f l).mul_mul_conjTranspose_same Rᵀ
  change (Rᵀ*(Q l-g • 1)*R).PosSemidef at fl
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,show Rᵀ*R=1 from ro] at fl
  refine ⟨mul_ne_zero (inter l).1 rdet,?_,fl,bnd l⟩
  change (Rᵀ*Q l*R).trace=1+z
  rw [trace_mul_cycle,←Matrix.mul_assoc,show R*Rᵀ=1 from mul_eq_one_comm.mp ro,Matrix.one_mul]
  exact (inter l).2

end
end VolumePaper.PairEnd
