import VolumePaper.MultiEndSharpSelectedRank
import VolumePaper.MultiEndSharpThinOmission

namespace VolumePaper.MultiEnd
open Real VolumePaper.Model

/-- All universal finite inequalities in the frozen Theorem 8.3, with
their stated constants, on every finite positive prescribed spectrum. -/
theorem physical_finite_multilevel_inequalities {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) :
    max (sqrt k/(450*(k+1:ℝ))) (1/(2000*sqrt (min k m:ℕ)))≤rho v k ∧
      (16*m<k → 1/(1000*sqrt (m:ℝ))≤rho v k) := by
  have sel := physical_selected_rank_450 hk hm v vp
  refine ⟨max_le sel ?_, fun thin => physical_thin_omission_1000 hm thin v vp⟩
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have sk := sqrt_pos.mpr kp
  have sm := sqrt_pos.mpr mp
  have square := sq_sqrt kp.le
  by_cases km : k≤m
  · rw [min_eq_left km]
    apply le_trans _ sel
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have k1 : (1:ℝ)≤k := by exact_mod_cast hk
    nlinarith only [square,k1]
  · rw [min_eq_right (by omega : m≤k)]
    by_cases thin : 16*m<k
    · exact (one_div_le_one_div_of_le (by positivity : 0<1000*sqrt (m:ℝ)) (by linarith only [sm])).trans (physical_thin_omission_1000 hm thin v vp)
    by_cases small : k≤8
    · apply le_trans _ (finite_lower_scale_screen hk hm v vp).1
      apply one_div_le_one_div_of_le (by positivity)
      have cutoff : 1≤sqrt (m:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
      have low : (k:ℝ)≤8 := by exact_mod_cast small
      linarith
    apply le_trans _ sel
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have size : (k:ℝ)≤16*m := by exact_mod_cast (by omega : k≤16*m)
    have sqrtmax : sqrt (k:ℝ)≤4*sqrt (m:ℝ) := (sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [size,sq_sqrt mp.le]⟩
    have both := mul_le_mul_of_nonneg_right sqrtmax sk.le
    have nine : (9:ℝ)≤k := by exact_mod_cast (by omega : 9≤k)
    nlinarith only [both,square,nine]

#print axioms physical_finite_multilevel_inequalities
end VolumePaper.MultiEnd
