import VolumePaper.ExpansionSpectralMean
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field

namespace VolumePaper.ExpansionSpectralMean

open Filter
open scoped Topology

theorem series_first {h : ℝ} (hh : 0 ≤ h) :
    HasSum (fun a : ℕ => (a : ℝ) * seriesTerm h 0 a) (h * series h 1) := by
  have shiftTerm (a : ℕ) : ((a+1 : ℕ) : ℝ)*seriesTerm h 0 (a+1) = h*seriesTerm h 1 a := by
    simp only [seriesTerm, add_zero, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp
  have hs := (series_summable hh 1).hasSum.mul_left h
  simp_rw [← shiftTerm] at hs
  have shifted := (hasSum_nat_add_iff (f := fun a : ℕ => (a : ℝ) * seriesTerm h 0 a) 1).mp hs
  simpa using shifted

theorem series_second {h : ℝ} (hh : 0 ≤ h) :
    HasSum (fun a : ℕ => (a : ℝ)^2 * seriesTerm h 0 a) (h * series h 0) := by
  simpa only [pow_two, add_zero] using series_moment hh 0

theorem series_third {h : ℝ} (hh : 0 ≤ h) :
    HasSum (fun a : ℕ => (a : ℝ)^3 * seriesTerm h 0 a)
      (h * (h * series h 1 + series h 0)) := by
  have shiftTerm (a : ℕ) : ((a+1 : ℕ) : ℝ)^3 * seriesTerm h 0 (a+1) =
      h*((a : ℝ)*seriesTerm h 0 a + seriesTerm h 0 a) := by
    -- The same shift also applies to the linear factor outside the moment.
    have h' := seriesTerm_succ h 0 a
    simp only [add_zero] at h'
    calc
      _ = ((a+1 : ℕ) : ℝ) *
          (((a+1 : ℕ) : ℝ) * ((a+1 : ℕ) : ℝ) * seriesTerm h 0 (a+1)) := by ring
      _ = _ := by
        rw [h']
        push_cast
        ring
  have hs := ((series_first hh).add (series_summable hh 0).hasSum).mul_left h
  have ht : HasSum (fun a : ℕ => ((a+1 : ℕ) : ℝ)^3 * seriesTerm h 0 (a+1))
      (h * (h * series h 1 + series h 0)) := by
    simpa only [shiftTerm] using hs
  have shifted := (hasSum_nat_add_iff (f := fun a : ℕ => (a : ℝ)^3 * seriesTerm h 0 a) 1).mp ht
  simpa using shifted

theorem series_moment_bracket {h : ℝ} (hh : 0 < h) :
    let μ := (h * series h 1) / series h 0
    Real.sqrt h - 1 ≤ μ ∧ μ ≤ Real.sqrt h := by
  let F := series h 0
  let M := h * series h 1
  have hF : 0 < F := series_positive hh.le 0
  have hM : 0 < M := mul_pos hh (series_positive hh.le 1)
  have f0 : HasSum (seriesTerm h 0) F := (series_summable hh.le 0).hasSum
  have f1 : HasSum (fun a : ℕ => (a : ℝ) * seriesTerm h 0 a) M := series_first hh.le
  have f2 : HasSum (fun a : ℕ => (a : ℝ)^2 * seriesTerm h 0 a) (h*F) := series_second hh.le
  have f3 : HasSum (fun a : ℕ => (a : ℝ)^3 * seriesTerm h 0 a) (h*(M+F)) := series_third hh.le
  have p := ((f2.mul_left (F^2)).sub (f1.mul_left (2*F*M))).add (f0.mul_left (M^2))
  have hp : 0 ≤ F^2*(h*F) - (2*F*M)*M + M^2*F := by
    rw [← p.tsum_eq]
    apply tsum_nonneg
    intro a
    have ht := mul_nonneg (sq_nonneg (F*(a : ℝ)-M)) (seriesTerm_nonneg hh.le 0 a)
    nlinarith only [ht]
  have q := ((f3.mul_left (M^2)).sub (f2.mul_left (2*M*h*F))).add (f1.mul_left ((h*F)^2))
  have hq : 0 ≤ M^2*(h*(M+F)) - (2*M*h*F)*(h*F) + (h*F)^2*M := by
    rw [← q.tsum_eq]
    apply tsum_nonneg
    intro a
    have ht := mul_nonneg (mul_nonneg (Nat.cast_nonneg a)
      (sq_nonneg (M*(a : ℝ)-h*F))) (seriesTerm_nonneg hh.le 0 a)
    nlinarith only [ht]
  have hp' : M^2 ≤ h*F^2 := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hF
    nlinarith only [hp]
  have hq' : h*F^2 ≤ M*(M+F) := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (mul_pos hM hh)
    nlinarith only [hq]
  let μ := M/F
  have hμ : 0 ≤ μ := (div_pos hM hF).le
  have eq : μ*F=M := div_mul_cancel₀ M hF.ne'
  have upper : μ^2 ≤ h := by
    apply le_of_mul_le_mul_right _ (show 0 < F^2 by positivity)
    rw [← mul_pow, eq]
    exact hp'
  have lower : h ≤ μ*(μ+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < F^2 by positivity)
    calc
      h * F^2 ≤ M * (M+F) := hq'
      _ = μ*(μ+1)*F^2 := by rw [← eq]; ring
  have hs := Real.sq_sqrt hh.le
  have hsr := Real.sqrt_nonneg h
  change Real.sqrt h - 1 ≤ μ ∧ μ ≤ Real.sqrt h
  constructor
  · by_contra! hn
    have hpos := mul_pos (show 0 < Real.sqrt h - (μ+1) by linarith)
      (show 0 < Real.sqrt h + (μ+1) by linarith)
    nlinarith only [lower,hpos,hs,hμ]
  · by_contra! hn
    have hpos := mul_pos (show 0 < μ - Real.sqrt h by linarith)
      (show 0 < μ + Real.sqrt h by linarith)
    nlinarith only [upper,hpos,hs]

/-- The spectral correction is asymptotic to the square root of the
reciprocal head mass. -/
theorem correction_atTop :
    Tendsto (fun h : ℝ => (series h 0 / series h 1) / Real.sqrt h) atTop (𝓝 1) := by
  let r := fun h : ℝ => (h * series h 1 / series h 0) / Real.sqrt h
  have hinv : Tendsto (fun h : ℝ => (Real.sqrt h)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have low : Tendsto (fun h : ℝ => 1 - (Real.sqrt h)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have eventual_pos : ∀ᶠ h : ℝ in atTop, 0 < h := eventually_gt_atTop 0
  have hr : Tendsto r atTop (𝓝 1) := by
    apply low.squeeze' tendsto_const_nhds
    · filter_upwards [eventual_pos] with h hh
      have hpos := Real.sqrt_pos.2 hh
      have H := div_le_div_of_nonneg_right (series_moment_bracket hh).1 hpos.le
      simp only [sub_div, div_self hpos.ne', one_div] at H
      exact H
    · filter_upwards [eventual_pos] with h hh
      have hpos := Real.sqrt_pos.2 hh
      have H := div_le_div_of_nonneg_right (series_moment_bracket hh).2 hpos.le
      simpa only [r, div_self hpos.ne'] using H
  have hri : Tendsto (fun h => (r h)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hr.inv₀ one_ne_zero
  apply hri.congr'
  filter_upwards [eventual_pos] with h hh
  have hpos := Real.sqrt_pos.2 hh
  dsimp only [r]
  field_simp [hh.ne', hpos.ne', (series_positive hh.le 0).ne', (series_positive hh.le 1).ne']
  nlinarith [Real.sq_sqrt hh.le]

#print axioms series_moment_bracket
#print axioms correction_atTop

end VolumePaper.ExpansionSpectralMean
