import VolumePaper.PairEndDirectOrthogonalRows
import VolumePaper.PairEndDirectSoulesRays

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Actual pair residual in midpoint/difference coordinates, with the leading
head separated and the common row rescalings cancelled. -/
theorem midpoint_pair_residual {n : ℕ} (v : Fin n → ℝ) (vp : ∀i,0<v i)
    (O : Square n) (ho : Orthogonal O) (I : Finset (Fin n)) (e : Fin 2 ≃ I)
    (k : Fin n) (m d : Fin n → ℝ) (c₀ c₁ H Q : ℝ) (cz : c₀≠0) (co : c₁≠0)
    (hp : 0<H) (qp : 0<Q) (m0 : m k=1) (d0 : d k=0)
    (r0 : ∀j,O (e 0) j=c₀*(m j+d j)) (r1 : ∀j,O (e 1) j=c₁*(m j-d j))
    (mm : (∑j,v j*(m j)^2)=v k+H) (dd : (∑j,v j*(d j)^2)=Q)
    (orth : (∑j,v j*m j*d j)=0) :
    let w := fun j => if j=k then 0 else v j
    residual (orientation v O) I=(∑j,v j)-
      (((v k)^2+∑j,(w j)^2*(m j)^2)/(v k+H)+(∑j,(w j)^2*(d j)^2)/Q) := by
  let w := fun j => if j=k then 0 else v j
  let X : Square 2 := !![c₀,c₀;c₁,-c₁]
  let Y : RMat 2 n := ![m,d]
  let g : Fin 2 → ℝ := ![v k+H,Q]
  have unit : X.det≠0 := by
    rw [Matrix.det_fin_two]
    change c₀*(-c₁)-c₀*c₁≠0
    rw [show c₀*(-c₁)-c₀*c₁=(-2)*c₀*c₁ by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) cz) co
  have gp (j) : 0<g j := by fin_cases j <;> first | exact add_pos (vp k) hp | exact qp
  have rows : O.submatrix (fun j => (e j).val) id=X*Y := by
    ext i j;fin_cases i
    · rw [Matrix.mul_apply,Fin.sum_univ_two]; change O (e 0) j=c₀*m j+c₀*d j
      rw [r0];ring
    · rw [Matrix.mul_apply,Fin.sum_univ_two]; change O (e 1) j=c₁*m j+(-c₁)*d j
      rw [r1];ring
  have weights : Y*diagonal v*Yᵀ=diagonal g := by
    ext i j;rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j
    · change (∑z,m z*v z*m z)=diagonal g 0 0
      rw [diagonal_apply_eq];exact (sum_congr rfl (fun z _ => by ring)).trans mm
    · change (∑z,m z*v z*d z)=diagonal g 0 1
      rw [diagonal_apply_ne _ (by decide : (0:Fin 2)≠1)];exact (sum_congr rfl (fun z _ => by ring)).trans orth
    · change (∑z,d z*v z*m z)=diagonal g 1 0
      rw [diagonal_apply_ne _ (by decide : (1:Fin 2)≠0)];exact (sum_congr rfl (fun z _ => by ring)).trans orth
    · change (∑z,d z*v z*d z)=diagonal g 1 1
      rw [diagonal_apply_eq];exact (sum_congr rfl (fun z _ => by ring)).trans dd
  have split (f : Fin n → ℝ) : (∑j,(v j)^2*(f j)^2)=(v k)^2*(f k)^2+∑j,(w j)^2*(f j)^2 := by
    have each j : (v j)^2*(f j)^2=(if k=j then (v k)^2*(f k)^2 else 0)+(w j)^2*(f j)^2 := by
      by_cases eq : k=j <;> first | subst j;simp [w] | simp [w,eq,Ne.symm eq]
    rw [sum_congr rfl (fun j _ => each j),sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)]
  have eq := orthogonal_measurement_residual v vp O ho I e X unit Y g gp rows weights
  rw [Fin.sum_univ_two] at eq
  change residual (orientation v O) I=(∑j,v j)-((∑j,(v j)^2*(m j)^2)/(v k+H)+(∑j,(v j)^2*(d j)^2)/Q) at eq
  rw [split m,split d,m0,d0,one_pow,zero_pow (by decide),mul_one,mul_zero,zero_add] at eq
  exact eq

end
end VolumePaper.PairEnd

