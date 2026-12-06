import VolumePaper.ExpansionHeadFactor
import VolumePaper.FixedMatchedTheorem
import Mathlib.Topology.Algebra.Order.Field

namespace VolumePaper.ExpansionSpectralMean

open Finset Filter VolumePaper.Model VolumePaper.Design
open scoped Topology BigOperators

/-- The relative spectral normalization along variable-size positive spectra.
The error certificate is the one from the finite head/tail coefficient bound. -/
theorem physical_volume_mean_limit (n k : ℕ → ℕ)
    (v : ∀ i, Fin (n i) → ℝ) (hv : ∀ i z, 0 < v i z)
    (H : ∀ i, Finset (Fin (n i))) (hH : ∀ i, (H i).card = k i)
    (hk : ∀ i, 1 ≤ k i) (hkn : ∀ i, k i < n i)
    (ht : ∀ i, ∑ z ∈ (H i)ᶜ, v i z = 1) :
    let h i := ∑ z ∈ H i, (v i z)⁻¹
    let err i := ((∑ z ∈ H i, ((v i z)⁻¹)^2)/h i +
                      h i*(∑ z ∈ (H i)ᶜ, (v i z)^2))/2
    Tendsto err atTop (𝓝 0) →
    Tendsto (fun i => y (v i) (k i) / (((k i : ℝ)+1)*series (h i) 1/series (h i) 0))
      atTop (𝓝 1) := by
  intro h err herr
  let E (j i : ℕ) := elementary (v i) (k i+j)/(∏ z ∈ H i, v i z)
  have hp (i : ℕ) : 0 < h i := by
    apply sum_pos
    · intro z _
      exact inv_pos.mpr (hv i z)
    · exact card_pos.mp (by rw [hH]; exact hk i)
  have ratio (j : ℕ) (hj : j ≤ 1) :
      Tendsto (fun i => E j i / series (h i) j) atTop (𝓝 1) := by
    have near : Tendsto (fun i => 1-E j i / series (h i) j) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr
        (fun i => (physical_spectral_error (v i) (hv i) (H i) (hH i) (hk i) (ht i) j hj).1)
        (fun i => (physical_spectral_error (v i) (hv i) (H i) (hH i) (hk i) (ht i) j hj).2)
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub near
  have limit := (ratio 1 le_rfl).div (ratio 0 (by omega)) one_ne_zero
  simp only [div_self one_ne_zero] at limit
  apply limit.congr
  intro i
  have hp' : (∏ z ∈ H i, v i z) ≠ 0 := prod_ne_zero_iff.mpr (fun z _ => (hv i z).ne')
  have he : elementary (v i) (k i) ≠ 0 := by
    apply ne_of_gt
    unfold elementary
    apply sum_pos
    · intro I _
      exact prod_pos (fun z _ => hv i z)
    · apply powersetCard_nonempty.mpr
      simpa using (hkn i).le
  have hc : (k i : ℝ)+1 ≠ 0 := by positivity
  change (E 1 i / series (h i) 1) / (E 0 i / series (h i) 0) = _
  simp only [E,y,Nat.add_zero]
  field_simp [hp', he, hc, (series_positive (hp i).le 0).ne', (series_positive (hp i).le 1).ne']

/-- The spectral part of the growing-separated-head theorem. The geometric
residual transfer is independent of this relative volume-mean limit. -/
theorem physical_separated_head_mean (n k : ℕ → ℕ)
    (v : ∀ i, Fin (n i) → ℝ) (hv : ∀ i z, 0 < v i z)
    (H : ∀ i, Finset (Fin (n i))) (hH : ∀ i, (H i).card = k i)
    (hk : ∀ i, 1 ≤ k i) (hkn : ∀ i, k i < n i)
    (ht : ∀ i, ∑ z ∈ (H i)ᶜ, v i z = 1)
    (L A : ℕ → ℝ) (hL : ∀ i, 0 < L i) (hA : ∀ i, 0 ≤ A i)
    (head : ∀ i z, z ∈ H i → L i ≤ v i z)
    (tail : ∀ i z, z ∈ (H i)ᶜ → v i z ≤ A i)
    (sep : Tendsto (fun i => L i / beta (k i)) atTop atTop)
    (diffuse : Tendsto (fun i => (k i : ℝ)*A i) atTop (𝓝 0)) :
    let h i := ∑ z ∈ H i, (v i z)⁻¹
    Tendsto (fun i => y (v i) (k i) / (((k i : ℝ)+1)*series (h i) 1/series (h i) 0))
      atTop (𝓝 1) := by
  let h i := ∑ z ∈ H i, (v i z)⁻¹
  have hβ i : 1 ≤ beta (k i) := beta_at_least_one (hk i)
  have invL : Tendsto (fun i => (L i)⁻¹) atTop (𝓝 0) := by
    have invSep : Tendsto (fun i => (L i / beta (k i))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp sep
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds invSep
    · intro i
      exact inv_nonneg.mpr (hL i).le
    · intro i
      change (L i)⁻¹ ≤ (L i / beta (k i))⁻¹
      rw [inv_div, ← one_div (L i)]
      exact div_le_div_of_nonneg_right (hβ i) (hL i).le
  have errV : Tendsto (fun i => ((L i)⁻¹ + ((k i : ℝ)*A i)*(L i)⁻¹)/2)
      atTop (𝓝 0) := by
    simpa using (invL.add (diffuse.mul invL)).div_const 2
  apply physical_volume_mean_limit n k v hv H hH hk hkn ht
  have hp (i : ℕ) : 0 < h i := by
    apply sum_pos
    · intro z _
      exact inv_pos.mpr (hv i z)
    · exact card_pos.mp (by rw [hH]; exact hk i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds errV
  · intro i
    change 0 ≤ ((∑ z ∈ H i, ((v i z)⁻¹)^2)/h i +
        h i * ∑ z ∈ (H i)ᶜ, (v i z)^2)/2
    have hi := (hp i).le
    positivity
  · intro i
    have bound (z : Fin (n i)) (hz : z ∈ H i) : (v i z)⁻¹ ≤ (L i)⁻¹ :=
      by simpa only [one_div] using one_div_le_one_div_of_le (hL i) (head i z hz)
    have head2 : (∑ z ∈ H i, ((v i z)⁻¹)^2) / h i ≤ (L i)⁻¹ := by
      apply (div_le_iff₀ (hp i)).mpr
      rw [show h i = ∑ z ∈ H i, (v i z)⁻¹ from rfl, mul_sum]
      exact sum_le_sum (fun z hz => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (bound z hz) (inv_nonneg.mpr (hv i z).le))
    have tail2 : (∑ z ∈ (H i)ᶜ, (v i z)^2) ≤ A i := by
      calc
        _ ≤ ∑ z ∈ (H i)ᶜ, A i * v i z := sum_le_sum (fun z hz => by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (tail i z hz) (hv i z).le)
        _ = _ := by rw [← mul_sum, ht, mul_one]
    have hb : h i ≤ (k i : ℝ)*(L i)⁻¹ := by
      calc
        h i ≤ ∑ z ∈ H i, (L i)⁻¹ := sum_le_sum bound
        _ = _ := by simp [hH, nsmul_eq_mul]
    have total := (mul_le_mul_of_nonneg_left tail2 (hp i).le).trans
      (mul_le_mul_of_nonneg_right hb (hA i))
    dsimp only
    change ((∑ z ∈ H i, ((v i z)⁻¹)^2) / h i +
        h i * ∑ z ∈ (H i)ᶜ, (v i z)^2)/2 ≤ _
    nlinarith only [head2, total]

#print axioms physical_volume_mean_limit
#print axioms physical_separated_head_mean

end VolumePaper.ExpansionSpectralMean
