import VolumePaper.MultiEndSharpScaleAssembly
import VolumePaper.MultiEndOriginalSelectionSharp

namespace VolumePaper.MultiEnd
open Filter VolumePaper.Model
open scoped Topology

theorem selected_growth_of_data {k m : ℕ→ℕ} {v : ∀i,Fin (k i+m i)→ℝ} {A : ℝ}
    (d : WeightedSpectrumData k m v A) : Tendsto k atTop atTop :=
  tendsto_atTop_mono (fun _=>min_le_left _ _) d.count

theorem selected_scale_aspect_eq (k m : ℕ→ℕ) (side : ∀ᶠ i in atTop,k i≤m i) :
    physicalAspect k m =ᶠ[atTop] (fun i=>((k i+m i:ℕ):ℝ)/(k i:ℝ)) :=
  side.mono fun i h=>by simp [physicalAspect,min_eq_left h]

theorem selected_scaled_tail_eq {k m : ℕ→ℕ} (v : ∀i,Fin (k i+m i)→ℝ)
    (side : ∀ᶠ i in atTop,k i≤m i) :
    (fun i=>Real.sqrt (k i:ℝ)*rho (v i) (k i)/(∑ j : Fin (m i),v i (j.natAdd (k i)))) =ᶠ[atTop]
      scaledTailRatio v :=
  side.mono fun i h=>by simp [scaledTailRatio,min_eq_left h]

theorem selected_budget_of_data {k m : ℕ→ℕ} {v : ∀i,Fin (k i+m i)→ℝ} {A : ℝ}
    (d : WeightedSpectrumData k m v A) (side : ∀ᶠ i in atTop,k i≤m i) :
    ∀ᶠ i in atTop,Real.sqrt (k i:ℝ)*rho (v i) (k i)≤A :=
  (d.budget.and side).mono fun _ ⟨a,b⟩=>by simpa only [min_eq_left b] using a

theorem selected_finite_weighted_sharp : SelectedFiniteM4 := by
  intro k m v A X ap xp d side asp
  have l := original_finite_selection_M4 v d.positive d.ordered d.normalized ap xp
    (selected_growth_of_data d) (asp.congr' (selected_scale_aspect_eq k m side))
    side (selected_budget_of_data d side)
  unfold Filter.liminf at l ⊢
  rwa [Filter.map_congr (selected_scaled_tail_eq v side)] at l

theorem selected_infinite_weighted_sharp : SelectedInfiniteM4 := by
  intro k m v A ap d side asp
  have l := original_infinite_selection_lower v d.positive d.ordered d.normalized ap
    (selected_growth_of_data d) (asp.congr' (selected_scale_aspect_eq k m side))
    side (selected_budget_of_data d side)
  unfold Filter.liminf at l ⊢
  rwa [Filter.map_congr (selected_scaled_tail_eq v side)] at l

/-- The complete multilevel floor, with both physical branches,
including the sharpened finite-aspect coefficient. -/
theorem physical_sharp_scale :
    (∀ {k m : ℕ},0<k → 0<m → ∀ (v : Fin (k+m)→ℝ),(∀ i,0<v i) →
      max (Real.sqrt k/(450*(k+1:ℝ))) (1/(2000*Real.sqrt (min k m:ℕ)))≤rho v k ∧
        (16*m<k → 1/(1000*Real.sqrt (m:ℝ))≤rho v k)) ∧
    (32919:ℝ)/100000<universalCoefficient ∧
    (∃ g : ℝ,1<g ∧ aspectCoefficient g=universalCoefficient ∧
      ∀ y : ℝ,1<y → aspectCoefficient y≤universalCoefficient) ∧
    (∀ (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ),(∀ i j,0<v i j) →
      Tendsto (fun i=>min (k i) (m i)) atTop atTop →
      (universalCoefficient:EReal)≤liminf
        (fun i=>((Real.sqrt (min (k i) (m i):ℕ)*rho (v i) (k i):ℝ):EReal)) atTop) ∧
    WeightedLower universalCoefficient ∧
    (∀ (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ) {A X : ℝ},0<A →
      WeightedSpectrumData k m v A → Tendsto (physicalAspect k m) atTop (𝓝 X) →
      2≤X ∧ finiteAspectCoefficient X≤liminf (scaledTailRatio v) atTop) ∧
    finiteAspectCoefficient 2=3*Real.sqrt 3/(8*Real.sqrt (2*Real.log 2)) :=
  sharp_scale_assembly selected_finite_weighted_sharp selected_infinite_weighted_sharp

#print axioms physical_sharp_scale
end VolumePaper.MultiEnd
