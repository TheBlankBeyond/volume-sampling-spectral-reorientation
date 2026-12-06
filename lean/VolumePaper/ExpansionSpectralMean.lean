import VolumePaper.ExpansionCollision
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace VolumePaper.ExpansionSpectralMean

open Finset VolumePaper.Diffuse Filter
open scoped BigOperators Topology

noncomputable def seriesTerm (h : ℝ) (j a : ℕ) : ℝ :=
  h ^ a / ((a.factorial : ℝ) * ((a+j).factorial : ℝ))

noncomputable def series (h : ℝ) (j : ℕ) : ℝ := ∑' a, seriesTerm h j a

theorem seriesTerm_nonneg {h : ℝ} (hh : 0 ≤ h) (j a : ℕ) : 0 ≤ seriesTerm h j a := by
  unfold seriesTerm
  positivity

theorem series_summable {h : ℝ} (hh : 0 ≤ h) (j : ℕ) : Summable (seriesTerm h j) := by
  refine (Real.summable_pow_div_factorial h).of_nonneg_of_le (seriesTerm_nonneg hh j) ?_
  intro a
  unfold seriesTerm
  have hj : (1 : ℝ) ≤ ((a+j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (a+j)
  exact div_le_div_of_nonneg_left (pow_nonneg hh _) (by positivity) (by nlinarith [show (0:ℝ) ≤ (a.factorial:ℝ) by positivity])

theorem seriesTerm_succ (h : ℝ) (j a : ℕ) :
    (↑(a+1) : ℝ) * (↑(a+1+j) : ℝ) * seriesTerm h j (a+1) = h * seriesTerm h j a := by
  have hj : a+1+j = (a+j)+1 := by omega
  simp only [seriesTerm, pow_succ, hj, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem series_moment {h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    HasSum (fun a : ℕ => (a : ℝ) * ((a+j : ℕ) : ℝ) * seriesTerm h j a) (h * series h j) := by
  have hs : HasSum (fun a => h * seriesTerm h j a) (h * series h j) :=
    (series_summable hh j).hasSum.mul_left h
  simp_rw [← seriesTerm_succ h j] at hs
  have shifted := (hasSum_nat_add_iff
    (f := fun a : ℕ => (a : ℝ) * ((a+j : ℕ) : ℝ) * seriesTerm h j a) 1).mp hs
  simpa using shifted

theorem series_positive {h : ℝ} (hh : 0 ≤ h) (j : ℕ) : 0 < series h j := by
  have hzero : 0 < seriesTerm h j 0 := by simp [seriesTerm]; positivity
  exact hzero.trans_le ((series_summable hh j).le_tsum 0
    (fun b _ => seriesTerm_nonneg hh j b))

/-- Sum the collision deficits against the exact factorial series. This keeps
the normalization uniform in the total reciprocal head weight. -/
theorem relative_series_error {h c : ℝ} (hh : 0 ≤ h) (j : ℕ)
    (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hupper : ∀ a, w a ≤ seriesTerm h j a)
    (hlower : ∀ a, seriesTerm h j a - w a ≤
      c * ((a : ℝ) * ((a+j : ℕ) : ℝ) * seriesTerm h j a)) :
    0 ≤ 1 - (∑' a, w a) / series h j ∧
    1 - (∑' a, w a) / series h j ≤ c * h := by
  have hf := series_summable hh j
  have hs := hf.of_nonneg_of_le hw hupper
  have hm := (series_moment hh j).mul_left c
  have up : (∑' a, w a) ≤ series h j := hs.tsum_le_tsum hupper hf
  have err := (hf.sub hs).tsum_le_tsum hlower hm.summable
  rw [hf.tsum_sub hs, hm.tsum_eq] at err
  have hpos := series_positive hh j
  constructor
  · apply sub_nonneg.mpr
    exact (div_le_iff₀ hpos).mpr (by simpa using up)
  · have H : (series h j - (∑' a, w a)) / series h j ≤ c*h :=
      (div_le_iff₀ hpos).mpr (by simpa only [series, mul_assoc] using err)
    rw [sub_div, div_self hpos.ne'] at H
    exact H

private theorem esp_scale {ι : Type*} (w : ι → ℝ) (s : Finset ι) (b : ℝ) (j : ℕ) :
    espOn (fun i => b*w i) s j = b^j * espOn w s j := by
  unfold espOn
  rw [mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hI).2]

/-- The head/tail convolution is uniformly approximated by the factorial
series. The normalizations are sum of head reciprocals h and tail mass one. -/
theorem head_tail_series_error {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (head : ι → ℝ) (tail : κ → ℝ) (H : Finset ι) (T : Finset κ)
    (hh : ∀ i, 0 ≤ head i) (ht : ∀ i, 0 ≤ tail i)
    (hm : ∑ i ∈ T, tail i = 1) {h : ℝ} (hs : ∑ i ∈ H, head i = h) (hp : 0 < h)
    (j : ℕ) (hj : j ≤ 1) :
    let E := ∑' a : ℕ, espOn head H a * espOn tail T (a+j)
    0 ≤ 1 - E / series h j ∧
    1 - E / series h j ≤ ((∑ i ∈ H, head i^2)/h + h * (∑ i ∈ T, tail i^2))/2 := by
  let p : ι → ℝ := fun i => h⁻¹*head i
  have pnorm : ∑ i ∈ H, p i = 1 := by simp [p, ← mul_sum, hs, hp.ne']
  have pp (i : ι) : 0 ≤ p i := mul_nonneg (inv_nonneg.mpr hp.le) (hh i)
  let c := ((∑ i ∈ H, p i^2) + ∑ i ∈ T, tail i^2)/2
  let w := fun a : ℕ => espOn head H a * espOn tail T (a+j)
  have comparison (a : ℕ) :
      w a = seriesTerm h j a *
        (((a.factorial : ℝ) * espOn p H a) *
          (((a+j).factorial : ℝ) * espOn tail T (a+j))) := by
    have scale : espOn p H a = (h⁻¹)^a * espOn head H a := esp_scale head H h⁻¹ a
    have fd : (a.factorial : ℝ) ≠ 0 := by positivity
    have fe : ((a+j).factorial : ℝ) ≠ 0 := by positivity
    unfold w seriesTerm
    rw [scale, inv_pow]
    field_simp [hp.ne', fd, fe]
  have root := relative_series_error (c := c) hp.le j w
    (fun a => mul_nonneg
      (sum_nonneg (fun _ _ => prod_nonneg (fun i _ => hh i)))
      (sum_nonneg (fun _ _ => prod_nonneg (fun i _ => ht i)))) ?_ ?_
  · have hc : c*h = ((∑ i ∈ H, head i^2)/h + h * (∑ i ∈ T, tail i^2))/2 := by
      simp_rw [c, p, mul_pow, ← mul_sum, inv_pow]
      field_simp
    simpa only [w, hc] using root
  · intro a
    have hp' := (ExpansionCollision.normalized_esp_collision p pp H pnorm a).1
    have ht' := (ExpansionCollision.normalized_esp_collision tail ht T hm (a+j)).1
    rw [comparison]
    apply mul_le_of_le_one_right (seriesTerm_nonneg hp.le j a)
    apply (mul_le_of_le_one_right ?_ (sub_nonneg.mp ht')).trans (sub_nonneg.mp hp')
    exact mul_nonneg (by positivity)
      (sum_nonneg (fun _ _ => prod_nonneg (fun i _ => pp i)))
  · intro a
    obtain ⟨pup,plow⟩ := ExpansionCollision.normalized_esp_collision p pp H pnorm a
    obtain ⟨tup,tlow⟩ := ExpansionCollision.normalized_esp_collision tail ht T hm (a+j)
    have pa : (a : ℝ)*((a : ℝ)-1) ≤ (a : ℝ)*((a+j : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have ta : ((a+j : ℕ) : ℝ)*(((a+j : ℕ) : ℝ)-1) ≤
        (a : ℝ)*((a+j : ℕ) : ℝ) := by
      have hjr : (j : ℝ) ≤ 1 := by exact_mod_cast hj
      push_cast
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (a : ℝ)+j by positivity) (sub_nonneg.mpr hjr)]
    let P := (a.factorial : ℝ)*espOn p H a
    let Q := ((a+j).factorial : ℝ)*espOn tail T (a+j)
    have loss : 1-P*Q ≤ c * ((a : ℝ)*((a+j : ℕ) : ℝ)) := by
      have pd := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right pa (by norm_num : (0:ℝ) ≤ 2))
        (show 0 ≤ ∑ i ∈ H, p i^2 by positivity)
      have td := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ta (by norm_num : (0:ℝ) ≤ 2))
        (show 0 ≤ ∑ i ∈ T, tail i^2 by positivity)
      change 0 ≤ 1-P at pup
      change 0 ≤ 1-Q at tup
      change 1-P ≤ _ at plow
      change 1-Q ≤ _ at tlow
      dsimp only [c]
      nlinarith only [plow.trans pd, tlow.trans td, mul_nonneg pup tup]
    rw [comparison]
    change seriesTerm h j a - seriesTerm h j a * (P*Q) ≤ _
    have H := mul_le_mul_of_nonneg_left loss (seriesTerm_nonneg hp.le j a)
    nlinarith only [H]

theorem series_continuousAt_zero (j : ℕ) : ContinuousAt (fun h => series h j) 0 := by
  have hn : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 0 := Icc_mem_nhds (by norm_num) (by norm_num)
  apply (continuousWithinAt_iff_continuousAt hn).mp
  exact (continuousOn_tsum (f := fun a h => seriesTerm h j a)
    (fun a => by unfold seriesTerm; fun_prop)
    (series_summable (show 0 ≤ (1 : ℝ) by norm_num) j)
    (fun a x hx => by
      have hx' : |x| ≤ 1 := abs_le.mpr hx
      simp only [seriesTerm, Real.norm_eq_abs, abs_div, abs_pow, one_pow]
      rw [abs_of_nonneg (by positivity : 0 ≤ (a.factorial : ℝ) * ((a+j).factorial : ℝ))]
      exact div_le_div_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg x) hx' a)
        (by positivity))).continuousWithinAt (by norm_num)

theorem series_zero (j : ℕ) : series 0 j = (j.factorial : ℝ)⁻¹ := by
  unfold series
  rw [tsum_eq_single 0]
  · simp [seriesTerm]
  · intro a ha
    simp [seriesTerm, zero_pow ha]

/-- The factor in the separated-head law tends to one at zero reciprocal mass. -/
theorem correction_zero :
    Tendsto (fun h => series h 0 / series h 1) (𝓝 (0 : ℝ)) (𝓝 1) := by
  have h1 : series 0 1 ≠ 0 := by rw [series_zero]; norm_num
  simpa [series_zero] using ((series_continuousAt_zero 0).div
    (series_continuousAt_zero 1) h1).tendsto

#print axioms relative_series_error
#print axioms correction_zero

end VolumePaper.ExpansionSpectralMean
