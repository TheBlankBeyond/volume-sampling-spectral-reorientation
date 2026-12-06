import VolumePaper.MultiEndNormalize
import VolumePaper.MultiEndPosterior
import VolumePaper.MultiEndLocalization

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Every physical selection leaves at least the whole spectral PCA tail. -/
theorem pca_tail_floor {k m : ℕ} (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    (O : Square (k+m)) (hO : Orthogonal O) (I : Finset (Fin (k+m))) (hi : I.card=k) :
    (∑j : Fin m,v (j.natAdd k)) ≤ residual (orientation v O) I := by
  obtain ⟨bounds,tr,eq⟩ := physical_explained_diagonal v hv O hO I
  rw [eq]
  apply tail_residual_floor v _ (fun i => (hv i).le) hs (fun i => (bounds i).1)
    (fun i => (bounds i).2)
  simpa [hi] using tr.le

/-- The Gaussian-free finite floor for arbitrary positive spectra, with the
unrestricted maximin, immediately gives the first M3 coefficient throughout
the entire finite range k≤450². -/
theorem finite_lower_scale_screen {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) :
    1/(k+1:ℝ) ≤ rho v k ∧
    (k≤450^2 → Real.sqrt k/(450*(k+1:ℝ)) ≤ rho v k) ∧
    ((k+1:ℝ)≤2000*Real.sqrt (min k m:ℕ) → 1/(2000*Real.sqrt (min k m:ℕ))≤rho v k) := by
  obtain ⟨w,hw,hs,eq,ratio⟩ := normalized_sorted_representative (by omega : k<k+m) v hv
  have lower := (normalized_mass_bounds hk hm w hw eq).1
  have game : 1≤x w k := by
    apply x_lower_of_orientation (Nat.le_add_right _ _) w hw 1 (by simp [Orthogonal,Parseval])
    intro I hi
    exact lower.trans (pca_tail_floor w hw hs 1 (by simp [Orthogonal,Parseval]) I hi)
  have ek : 0<elementary w k := universal_elementary_positive (by omega) w hw
  have denom : y w k=(k+1:ℝ) := by simp [y,eq,ek.ne']
  have kp : 0<(k+1:ℝ) := by positivity
  have base : 1/(k+1:ℝ) ≤ rho v k := by
    rw [←ratio,rho,denom]
    exact div_le_div_of_nonneg_right game kp.le
  refine ⟨base,?_,?_⟩
  · intro small
    have sq : Real.sqrt (k:ℝ) ≤ 450 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num,by exact_mod_cast small⟩
    apply le_trans _ base
    apply (div_le_div_iff₀ (by positivity : 0<450*(k+1:ℝ)) kp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right sq kp.le]
  · intro thin
    exact (one_div_le_one_div_of_le kp thin).trans base

#print axioms pca_tail_floor
#print axioms finite_lower_scale_screen
end VolumePaper.MultiEnd
