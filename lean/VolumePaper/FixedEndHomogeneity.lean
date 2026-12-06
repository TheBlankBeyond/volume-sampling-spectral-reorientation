import VolumePaper.FixedEndGeometricUpper
import VolumePaper.UniversalHarmonic

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

/-- Homogeneity of the optimized physical numerator for arbitrary positive spectra. -/
theorem physical_maximin_scale {n k : ℕ} (hk : k≤n) (v : Fin n → ℝ) (hv : ∀ j, 0<v j)
    (c : ℝ) (hc : 0<c) : x (fun j => c*v j) k = c*x v k := by
  have lower (u : Fin n → ℝ) (hu : ∀ j, 0<u j) (t : ℝ) (ht : 0<t) :
      t*x u k≤x (fun j => t*u j) k := by
    obtain ⟨O,ho,J,hJ,hmax,hmin⟩ := universal_maximin_attained hk u hu
    apply x_lower_of_orientation hk _ (fun j => mul_pos ht (hu j)) O ho
    intro I hI
    have scale : orientation (fun j => t*u j) O=t • orientation u O := by
      ext i j
      rw [Matrix.smul_apply,smul_eq_mul,pairtail_orient_entry,pairtail_orient_entry,mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    rw [scale,physical_residual_scale _ (orientation_posDef u hu O ho) ht,hmax]
    exact mul_le_mul_of_nonneg_left (hmin I hI) ht.le
  refine le_antisymm ?_ (lower v hv c hc)
  have h := lower (fun j => c*v j) (fun j => mul_pos hc (hv j)) c⁻¹ (inv_pos.mpr hc)
  simp only [←mul_assoc,inv_mul_cancel₀ hc.ne',one_mul] at h
  exact (inv_mul_le_iff₀ hc).mp h

end
end VolumePaper.FixedEnd
