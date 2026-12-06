import VolumePaper.ExpansionSpectralLimit

namespace VolumePaper.ExpansionSpectralMean

open Finset Filter VolumePaper.Model VolumePaper.Design
open scoped Topology BigOperators

/-- The manuscript's normalized ratio limit, once the physical residual
asymptotic is available. This proof does not supply the residual asymptotic. -/
theorem bessel_ratio_from_physical_transfer (n k : ℕ → ℕ)
    (v : ∀ i, Fin (n i) → ℝ) (hv : ∀ i z, 0 < v i z)
    (H : ∀ i, Finset (Fin (n i))) (hH : ∀ i, (H i).card = k i)
    (hk : ∀ i, 1 ≤ k i) (hkn : ∀ i, k i < n i)
    (ht : ∀ i, ∑ z ∈ (H i)ᶜ, v i z = 1)
    (L A : ℕ → ℝ) (hL : ∀ i, 0 < L i) (hA : ∀ i, 0 ≤ A i)
    (head : ∀ i z, z ∈ H i → L i ≤ v i z)
    (tail : ∀ i z, z ∈ (H i)ᶜ → v i z ≤ A i)
    (sep : Tendsto (fun i => L i / beta (k i)) atTop atTop)
    (diffuse : Tendsto (fun i => (k i : ℝ)*A i) atTop (𝓝 0))
    (residual : Tendsto (fun i => x (v i) (k i) / (1+beta (k i))) atTop (𝓝 1)) :
    let h i := ∑ z ∈ H i, (v i z)⁻¹
    Tendsto (fun i => rho (v i) (k i) /
      ((1+beta (k i))/((k i : ℝ)+1) * (series (h i) 0/series (h i) 1))) atTop (𝓝 1) := by
  let h i := ∑ z ∈ H i, (v i z)⁻¹
  have hmean := physical_separated_head_mean n k v hv H hH hk hkn ht L A hL hA
    head tail sep diffuse
  have near := residual.div hmean one_ne_zero
  rw [div_self one_ne_zero] at near
  apply near.congr
  intro i
  have hb : 1 ≤ beta (k i) := beta_at_least_one (hk i)
  have hp : 0 ≤ h i := sum_nonneg (fun z _ => inv_nonneg.mpr (hv i z).le)
  have h0 := (series_positive hp 0).ne'
  have h1 := (series_positive hp 1).ne'
  have hY := (VolumePaper.Diffuse.y_pos (hkn i) (v i) (hv i)).ne'
  have hk' : (k i : ℝ)+1 ≠ 0 := by positivity
  have hb' : 1+beta (k i) ≠ 0 := by linarith only [hb]
  change (x (v i) (k i) / (1+beta (k i))) /
    (y (v i) (k i) / (((k i : ℝ)+1)*series (h i) 1/series (h i) 0)) =
    rho (v i) (k i) / ((1+beta (k i))/((k i : ℝ)+1)*(series (h i) 0/series (h i) 1))
  rw [rho]
  field_simp [h0,h1,hY,hk',hb']
  <;> ring

#print axioms bessel_ratio_from_physical_transfer

end VolumePaper.ExpansionSpectralMean
