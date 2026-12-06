import VolumePaper.MultiEndWeightedAspectAssembly
import VolumePaper.MultiEndFiniteOmissionM4
import VolumePaper.MultiEndInfiniteOmissionSharp
import VolumePaper.MultiEndSharpFinite

namespace VolumePaper.MultiEnd
open Filter VolumePaper.Model
open scoped Topology
noncomputable section

def SelectedFiniteM4 : Prop :=
  ∀ {k m : ℕ→ℕ} (v : ∀ i,Fin (k i+m i)→ℝ) {A X : ℝ},
    0<A → 2≤X → WeightedSpectrumData k m v A →
    (∀ᶠ i in atTop,k i≤m i) → Tendsto (physicalAspect k m) atTop (𝓝 X) →
    finiteAspectCoefficient X≤liminf (scaledTailRatio v) atTop

def SelectedInfiniteM4 : Prop :=
  ∀ {k m : ℕ→ℕ} (v : ∀ i,Fin (k i+m i)→ℝ) {A : ℝ},
    0<A → WeightedSpectrumData k m v A →
    (∀ᶠ i in atTop,k i≤m i) → Tendsto (physicalAspect k m) atTop atTop →
    universalCoefficient≤liminf (scaledTailRatio v) atTop

theorem omission_growth_of_data {k m : ℕ→ℕ} {v : ∀ i,Fin (k i+m i)→ℝ} {A : ℝ}
    (data : WeightedSpectrumData k m v A) :
    Tendsto m atTop atTop :=
  tendsto_atTop_mono (fun _=>min_le_right _ _) data.count

theorem scaled_tail_omission_eq {k m : ℕ→ℕ} (v : ∀ i,Fin (k i+m i)→ℝ)
    (side : ∀ᶠ i in atTop,m i≤k i) :
    (fun i=>Real.sqrt (m i:ℝ)*rho (v i) (k i)/(∑j : Fin (m i),v i (j.natAdd (k i)))) =ᶠ[atTop]
      scaledTailRatio v :=
  side.mono (fun i h=>by simp [scaledTailRatio,min_eq_right h])

theorem omitted_weighted_budget {k m : ℕ→ℕ} {v : ∀ i,Fin (k i+m i)→ℝ} {A : ℝ}
    (data : WeightedSpectrumData k m v A) (side : ∀ᶠ i in atTop,m i≤k i) :
    ∀ᶠ i in atTop,Real.sqrt (m i:ℝ)*rho (v i) (k i)≤A :=
  (data.budget.and side).mono (fun i ⟨b,s⟩=>by simpa only [min_eq_right s] using b)

theorem omitted_physical_aspect_eq (k m : ℕ→ℕ) (side : ∀ᶠ i in atTop,m i≤k i) :
    physicalAspect k m =ᶠ[atTop] (fun i=>((k i+m i:ℕ):ℝ)/(m i:ℝ)) :=
  side.mono (fun i h=>by simp [physicalAspect,min_eq_right h])

theorem weighted_sharp_all_aspects (selectFinite : SelectedFiniteM4) (selectInfinite : SelectedInfiniteM4) :
    WeightedLower universalCoefficient ∧
    ∀ (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ) {A X : ℝ},0<A →
      WeightedSpectrumData k m v A → Tendsto (physicalAspect k m) atTop (𝓝 X) →
      2≤X ∧ finiteAspectCoefficient X≤liminf (scaledTailRatio v) atTop := by
  apply weighted_clauses_of_stable_sides
  · intro k m v A X Ap X2 data side aspect
    rcases side with h|h
    · exact selectFinite v Ap X2 data (Eventually.of_forall h) aspect
    · have h' := Eventually.of_forall (f:=atTop) h
      have l := original_finite_omission_M4 v data.positive data.ordered data.normalized Ap X2
        (omission_growth_of_data data) (aspect.congr' (omitted_physical_aspect_eq k m h')) h'
        (omitted_weighted_budget data h')
      unfold Filter.liminf at l ⊢
      rwa [Filter.map_congr (scaled_tail_omission_eq v h')] at l
  · intro k m v A Ap data side aspect
    rcases side with h|h
    · exact selectInfinite v Ap data (Eventually.of_forall h) aspect
    · have h' := Eventually.of_forall (f:=atTop) h
      have l := original_infinite_omission_lower v data.positive data.ordered data.normalized Ap
        (omission_growth_of_data data) (aspect.congr' (omitted_physical_aspect_eq k m h')) h'
        (omitted_weighted_budget data h')
      unfold Filter.liminf at l ⊢
      rwa [Filter.map_congr (scaled_tail_omission_eq v h')] at l

theorem sharp_scale_assembly (selectFinite : SelectedFiniteM4) (selectInfinite : SelectedInfiniteM4) :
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
    finiteAspectCoefficient 2=3*Real.sqrt 3/(8*Real.sqrt (2*Real.log 2)) := by
  have w := weighted_sharp_all_aspects selectFinite selectInfinite
  have c : 0<universalCoefficient := (by norm_num : (0:ℝ)<32919/100000).trans coefficient_universal_lower
  refine ⟨physical_finite_multilevel_inequalities,coefficient_universal_lower,?_,
    sharp_unweighted_liminf c w.1,w.1,w.2,finite_aspect_coefficient_balance⟩
  obtain ⟨g,low,eq,h,station⟩ := aspect_maximizer
  exact ⟨g,low,eq,fun y hy=>(h y hy).trans_eq eq⟩

#print axioms sharp_scale_assembly
end
end VolumePaper.MultiEnd
