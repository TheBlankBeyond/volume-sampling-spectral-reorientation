import VolumePaper.MultiEndWishartLogMgf
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace VolumePaper.MultiEnd
open Real Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

private theorem chi_moment_scale {d : ℕ} (dp : 0<d) {t c M : ℝ} (cn : 0≤c) (cl : c≤1)
    (tf : -(d:ℝ)/2<t) (cf : -(d:ℝ)/2<t*c) (one : 1≤M)
    (moment : (∫x,(normalizedChiSq x)^t ∂standardCoordinates d)≤M) :
    (∫x,(normalizedChiSq x)^(t*c) ∂standardCoordinates d)≤M := by
  let μ := standardCoordinates d
  let Y (x : Fin d→ℝ) := (normalizedChiSq x)^t
  have ig : Integrable Y μ := integrable_normalized_chi_moment dp tf
  have ig' := integrable_normalized_chi_moment dp cf
  have major : Integrable (fun x => 1+c*(Y x-1)) μ :=
    (integrable_const 1).add ((ig.sub (integrable_const 1)).const_mul _)
  change (∫x,(normalizedChiSq x)^(t*c) ∂μ)≤M
  calc
    _ ≤ ∫x,1+c*(Y x-1) ∂μ := by
      apply integral_mono ig' major
      intro x
      have n : 0≤normalizedChiSq x := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have v : 0≤Y x := Real.rpow_nonneg n _
      have h := rpow_one_add_le_one_add_mul_self (show -1≤Y x-1 by linarith) cn cl
      rw [show 1+(Y x-1)=Y x by ring] at h
      change (normalizedChiSq x)^(t*c)≤_ 
      rw [Real.rpow_mul n]
      exact h
    _ = 1+c*((∫x,Y x ∂μ)-1) := by
      have i2 : Integrable (fun x=>c*(Y x-1)) μ := (ig.sub (integrable_const 1)).const_mul c
      rw [integral_add (integrable_const 1) i2,
        integral_const_mul,integral_sub ig (integrable_const _)]
      simp [μ]
    _ ≤ M := by
      change (∫x,Y x ∂μ)≤M at moment
      nlinarith only [mul_le_mul_of_nonneg_left moment cn,
        mul_nonneg (sub_nonneg.mpr cl) (sub_nonneg.mpr one)]

theorem chi_positive_real_log_moment {d p : ℕ} (dp : 0<d) (pp : 0<p)
    {t : ℝ} (tn : 0≤t) (tp : t≤p) :
    (∫x,(normalizedChiSq x)^t ∂standardCoordinates d)≤exp ((p:ℝ)*(p-1)/d) := by
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp
  let c := t/(p:ℝ)
  have eq : (p:ℝ)*c=t := by dsimp only [c]; field_simp
  rw [←eq]
  apply chi_moment_scale dp (div_nonneg tn pr.le) ((div_le_one pr).mpr tp) (by linarith) (by rw [eq]; linarith)
  · apply Real.one_le_exp
    positivity
  · simpa only [Real.rpow_natCast] using chi_positive_log_moment dp p

theorem chi_negative_real_log_moment {d p : ℕ} (room : 2*(p:ℝ)<d) (pp : 0<p)
    {t : ℝ} (tn : 0≤t) (tp : t≤p) :
    (∫x,(normalizedChiSq x)^(-t) ∂standardCoordinates d)≤exp ((p:ℝ)*(p+1)/(d-2*p)) := by
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have dr : 0<(d:ℝ) := by linarith
  have dp : 0<d := by exact_mod_cast dr
  let c := t/(p:ℝ)
  have eq : -(p:ℝ)*c= -t := by dsimp only [c]; field_simp
  rw [←eq]
  apply chi_moment_scale dp (div_nonneg tn pr.le) ((div_le_one pr).mpr tp) (by linarith) (by rw [eq]; linarith)
  · exact Real.one_le_exp (div_nonneg (by positivity) (by linarith))
  · exact chi_negative_log_moment room

#print axioms chi_positive_real_log_moment
#print axioms chi_negative_real_log_moment
end VolumePaper.MultiEnd


