import VolumePaper.MultiEndWishartRealLogMgf

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

noncomputable def radialPower (m : ℕ) (t y : ℝ) : ℝ≥0 :=
  ⟨(y^2/(m:ℝ))^t,Real.rpow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _⟩

noncomputable def positiveChiCost (m p : ℕ) : ℝ := (p:ℝ)*(p-1)/m
noncomputable def negativeChiCost (m p : ℕ) : ℝ := (p:ℝ)*(p+1)/(m-2*p)

theorem radial_power_exponential {m : ℕ} (mp : 0<m) {y : ℝ} (yp : 0<y) (t : ℝ) :
    (radialPower m t y : ℝ)=exp (t*(2*log y-2*log (sqrt m))) := by
  have mr : 0<(m:ℝ) := by exact_mod_cast mp
  change (y^2/(m:ℝ))^t=_
  rw [Real.rpow_def_of_pos (by positivity),Real.log_div (pow_ne_zero _ yp.ne') mr.ne',Real.log_pow,
    Real.log_sqrt mr.le]
  congr 1
  push_cast
  ring

private theorem transfer_real_moment {m : ℕ} (mp : 0<m) {t C : ℝ} (tf : -(m:ℝ)/2<t)
    (moment : (∫x,(normalizedChiSq x)^t ∂standardCoordinates m)≤exp C) :
    (∫⁻x,(radialPower m t (basisRadius x) : ℝ≥0∞) ∂standardCoordinates m)≤ENNReal.ofReal (exp C) := by
  have it := integrable_normalized_chi_moment mp tf
  have h := ofReal_integral_eq_lintegral_ofReal it (ae_of_all _ (fun x=>Real.rpow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)) t))
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal moment)
  rw [h]
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_coe_nnreal.symm

theorem chi_positive_factor_bound {m p : ℕ} (mp : 0<m) {t : ℝ} (tn : 0≤t) (tp : t≤p) :
    (∫⁻x,(radialPower m t (basisRadius x) : ℝ≥0∞) ∂standardCoordinates m)≤
      ENNReal.ofReal (exp (positiveChiCost m p)) := by
  by_cases pp : 0<p
  · have mr : 0<(m:ℝ) := by exact_mod_cast mp
    apply transfer_real_moment mp (by linarith)
    exact chi_positive_real_log_moment mp pp tn tp
  · have eq : p=0 := by omega
    subst p
    have zero : t=0 := le_antisymm (by simpa using tp) tn
    simp [zero,radialPower,positiveChiCost]
    change (∫⁻_x,(1:ℝ≥0∞) ∂standardCoordinates m)≤1
    simp

theorem chi_negative_factor_bound {m p : ℕ} (room : p≠0→2*(p:ℝ)<m) {t : ℝ} (tn : 0≤t) (tp : t≤p) :
    (∫⁻x,(radialPower m (-t) (basisRadius x) : ℝ≥0∞) ∂standardCoordinates m)≤
      ENNReal.ofReal (exp (negativeChiCost m p)) := by
  by_cases pp : 0<p
  · have r := room (by omega)
    have pr : 0<(p:ℝ) := by exact_mod_cast pp
    have mr : 0<(m:ℝ) := by linarith only [pr,r]
    apply transfer_real_moment (by exact_mod_cast mr) (by linarith)
    exact chi_negative_real_log_moment r pp tn tp
  · have eq : p=0 := by omega
    subst p
    have zero : t=0 := le_antisymm (by simpa using tp) tn
    simp [zero,radialPower,negativeChiCost]
    change (∫⁻_x,(1:ℝ≥0∞) ∂standardCoordinates m)≤1
    simp

#print axioms chi_positive_factor_bound
#print axioms chi_negative_factor_bound
end VolumePaper.MultiEnd

