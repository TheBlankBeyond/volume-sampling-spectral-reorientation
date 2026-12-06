import VolumePaper.FixedEndTrialSeries

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.SpikeEnd
open scoped BigOperators Classical Topology
noncomputable section

theorem trial_coefficient_scale {r : ℕ} (a : Fin r → ℝ) (s : ℝ) (hs : 0<s) (k : ℕ) :
    trialCoefficientAt a s k=s^k*trialCoefficient (fun j => a j/s) k := by
  unfold trialCoefficientAt trialCoefficient
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have es : elementary (fun i => a i/s) j=s⁻¹^j*elementary a j := by
    simpa [div_eq_mul_inv,mul_comm] using universal_elementary_scale a s⁻¹ j
  have hjk := (mem_filter.mp hj).2
  rw [es,show s^k=s^(k-j)*s^j by rw [←pow_add]; congr 1; omega,inv_pow]
  field_simp

theorem trial_coefficient_positive {r : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) (k : ℕ) : 0<trialCoefficientAt a s k := by
  rw [trial_coefficient_scale a s hs,trial_coefficient_reciprocal _ (fun j => (div_pos (ha j) hs).ne')]
  apply mul_pos (pow_pos hs _)
  apply mul_pos (prod_pos (fun j _ => div_pos (ha j) hs))
  apply spikeCoefficient_positive _ (fun j => (inv_pos.mpr (div_pos (ha j) hs)).le)
  simp [hs.ne',fun j => (ha j).ne']

def directTrialAt {r : ℕ} (a : Fin r → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  s*(1+(extendedDesign k (s • (diagonal a)⁻¹)).toReal)*trialCoefficientAt a s k/
    (((k:ℝ)+1)*trialCoefficientAt a s (k+1))

/-- The manuscript's direct trial at arbitrary positive dust mass equals
the normalized trial after dividing each head by that mass. -/
theorem direct_trial_scale {r : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) (k : ℕ) :
    directTrialAt a s k=directTrial (fun j => a j/s) k := by
  have di : (diagonal a)⁻¹=diagonal (fun i => (a i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,←diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (ha i).ne'
  have scale : s • (diagonal a)⁻¹=diagonal (fun i => (a i/s)⁻¹) := by
    rw [di]
    ext i j
    by_cases h : i=j <;> simp [diagonal_apply,h,div_eq_mul_inv,mul_comm]
  rw [directTrialAt,directTrial,scale,trial_coefficient_scale a s hs,trial_coefficient_scale a s hs,pow_succ]
  by_cases z : trialCoefficient (fun j => a j/s) (k+1)=0
  · simp [z]
  field_simp [hs.ne',z]

end
end VolumePaper.FixedEnd
