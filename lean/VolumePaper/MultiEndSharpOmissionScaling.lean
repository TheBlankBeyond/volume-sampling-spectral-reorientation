import VolumePaper.MultiEndWeighted

namespace VolumePaper.MultiEnd
open Matrix Finset Filter VolumePaper.Model
open scoped Topology BigOperators

/-- Transfer the grouped inverse estimate from trace units to the
original mean-normalized game. All head and tail scales stay explicit. -/
theorem sharp_omission_scaling {k m : ℕ} (v : Fin (k+m)→ℝ)
    (vp : ∀i,0<v i) (m0 : 0<m)
    (norm : elementary v (k+1)=elementary v k)
    {a d D T S r h δ : ℝ} (dp : 0<D) (dn : 0≤d) (sp : 0<S) (rp : 0<r)
    (physical : a*(((1-δ)*T/r)*(h*Real.sqrt r)+((m:ℝ)-r)/D)/(1+d/D)≤x v k) :
    (a/((k:ℝ)+1))/(1+d/D)*
      (((1-δ)*(T/S)*h)*(Real.sqrt (m:ℝ)/Real.sqrt r)-
        Real.sqrt (m:ℝ)*(r-m)/(D*S))≤Real.sqrt (m:ℝ)*rho v k/S := by
  have p : 0<1+d/D := by positivity
  have sr : 0<Real.sqrt r := Real.sqrt_pos.2 rp
  have rsq : Real.sqrt r^2=r := Real.sq_sqrt rp.le
  have y0 := universal_y_positive (by omega : k<k+m) v vp
  have E : elementary v k≠0 := by
    intro eq
    simp only [y,norm,eq,div_zero] at y0
    linarith
  have yk : y v k=(k:ℝ)+1 := by
    unfold y
    rw [norm]
    field_simp [E]
  have kp : 0<(k:ℝ)+1 := by positivity
  rw [rho,yk]
  calc
    _ = (Real.sqrt (m:ℝ)/(((k:ℝ)+1)*S))*
        (a*(((1-δ)*T/r)*(h*Real.sqrt r)+((m:ℝ)-r)/D)/(1+d/D)) := by
      rw [←rsq,Real.sqrt_sq sr.le]
      field_simp [kp.ne',sr.ne',dp.ne',sp.ne',p.ne'] <;> ring
    _ ≤ (Real.sqrt (m:ℝ)/(((k:ℝ)+1)*S))*x v k :=
      mul_le_mul_of_nonneg_left physical (by positivity)
    _ = _ := by
      field_simp [kp.ne',sp.ne'] <;> ring

#print axioms sharp_omission_scaling
end VolumePaper.MultiEnd
