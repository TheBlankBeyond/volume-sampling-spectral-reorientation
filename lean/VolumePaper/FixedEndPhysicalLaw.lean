import VolumePaper.FixedEndLawLimit

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set MeasureTheory VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology ENNReal Classical
noncomputable section

private def atomicLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (p : Fin m → ℝ) (z : Fin m → Ω) (hp : ∀ i, 0≤p i) (hm : ∑ i, p i=1) :
    ProbabilityMeasure Ω :=
  ⟨∑ i, ENNReal.ofReal (p i) • Measure.dirac (z i),⟨by
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hm,ENNReal.ofReal_one]⟩⟩

private theorem atomic_integral {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {m : ℕ} (p : Fin m → ℝ) (z : Fin m → Ω) (hp : ∀ i, 0≤p i) (hm : ∑ i, p i=1)
    (g : Ω → ℝ) :
    ∫ x, g x ∂(atomicLaw p z hp hm : Measure Ω) = ∑ i, p i*g (z i) := by
  change ∫ x, g x ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (z i)) = _
  rw [integral_finsetSum_measure (fun i _ => (integrable_dirac (by simp)).smul_measure
    (c := ENNReal.ofReal (p i)) ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal,hp]

private theorem atomic_mass {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {m : ℕ} (p : Fin m → ℝ) (z : Fin m → Ω) (hp : ∀ i, 0≤p i) (hm : ∑ i, p i=1)
    (U : Set Ω) :
    ((atomicLaw p z hp hm : Measure Ω) U).toReal = ∑ i, if z i ∈ U then p i else 0 := by
  change ((∑ i, ENNReal.ofReal (p i) • Measure.dirac (z i)) U).toReal = _
  rw [Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  apply sum_congr rfl
  intro i _
  by_cases hi : z i ∈ U <;> simp [Measure.smul_apply,Measure.dirac_apply,Set.indicator,hi,hp]

def wordRectangle {Ω : Type*} {n k : ℕ} (z : Fin n → Ω) (U : Fin k → Set Ω) :
    Finset (Fin k → Fin n) := univ.filter (fun f => ∀ j, z (f j) ∈ U j)

theorem rectangle_probability {Ω : Type*} {n k : ℕ} (p : Fin n → ℝ)
    (z : Fin n → Ω) (U : Fin k → Set Ω) :
    (∑ f ∈ wordRectangle z U, ∏ l, p (f l)) =
    ∏ j, ∑ i, if z i ∈ U j then p i else 0 := by
  rw [Fintype.prod_sum]
  unfold wordRectangle
  rw [sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ j, z (f j) ∈ U j
  · simp [h]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    rw [if_neg (fun hh => hj (hh j))]
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

/-- Every sequence of actual finite isotropic physical row laws supported in
a common compact parameter space admits one finite isotropic template. Along
a subsequence, every open word neighborhood of that template has uniformly
positive probability under independent *physical-label* draws. -/
theorem physical_isotropic_anchor {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {r : ℕ}
    (V : Ω → Fin r → ℝ) (hv : Continuous V) (n : ℕ → ℕ)
    (p : ∀ i, Fin (n i) → ℝ) (Z : ∀ i, Fin (n i) → Ω)
    (hiso : ∀ i, Isotropic (p i) (V ∘ Z i)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (m : ℕ) (w : Fin m → ℝ) (a : Fin m → Ω),
      Isotropic w (V ∘ a) ∧ ∀ (k : ℕ) (f : Fin k → Fin m) (U : Fin k → Set Ω),
        (∀ j, IsOpen (U j)) → (∀ j, a (f j)∈U j) →
        ∃ c : ℝ, 0<c ∧ ∀ᶠ i in atTop,
          c ≤ ∑ g ∈ wordRectangle (Z (φ i)) U, ∏ l, p (φ i) (g l) := by
  let μ := fun i => atomicLaw (p i) (Z i) (fun j => ((hiso i).positive j).le) (hiso i).mass
  have hm (i a b) : ∫ x, V x a*V x b ∂(μ i : Measure Ω) = if a=b then 1 else 0 := by
    rw [show μ i=_ from rfl,atomic_integral]
    have H := congrArg (fun M : Square r => M a b) (hiso i).moment
    simpa [Matrix.sum_apply,Matrix.smul_apply,Matrix.one_apply,vecMulVec_apply] using H
  obtain ⟨φ,hφ,m,w,a,ha,anchor⟩ := compact_isotropic_anchor V hv μ hm
  refine ⟨φ,hφ,m,w,a,ha,?_⟩
  intro k f U hu hf
  obtain ⟨c,hc,hw⟩ := anchor k f U hu hf
  refine ⟨c,hc,?_⟩
  filter_upwards [hw] with i hi
  simpa only [μ,atomic_mass,rectangle_probability] using hi

end
end VolumePaper.FixedEnd
