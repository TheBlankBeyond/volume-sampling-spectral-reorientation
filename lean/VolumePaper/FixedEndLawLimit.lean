import VolumePaper.FixedEndCompactLaw
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set MeasureTheory VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology ENNReal
noncomputable section

/-- Product neighborhoods of a support tuple retain a common positive
probability along any weakly convergent sequence. Repeated centers and
overlapping open sets are allowed. -/
theorem support_rectangle_mass {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : ProbabilityMeasure Ω} (μn : ℕ → ProbabilityMeasure Ω)
    (hw : Tendsto μn atTop (𝓝 μ)) {k : ℕ} (z : Fin k → Ω)
    (hz : ∀ j, z j ∈ (μ : Measure Ω).support) (U : Fin k → Set Ω)
    (hu : ∀ j, IsOpen (U j)) (hzu : ∀ j, z j ∈ U j) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c ≤ ∏ j, ((μn n : Measure Ω) (U j)).toReal := by
  let b := fun j => ((μ : Measure Ω) (U j)).toReal / 2
  have hpos (j) : 0 < ((μ : Measure Ω) (U j)).toReal := ENNReal.toReal_pos
    (((Measure.mem_support_iff_forall _).mp (hz j) _ ((hu j).mem_nhds (hzu j))).ne')
    (measure_ne_top _ _)
  have hb (j) : 0 < b j := half_pos (hpos j)
  refine ⟨∏ j, b j,prod_pos (fun j _ => hb j),?_⟩
  have each (j) : ∀ᶠ n in atTop, b j ≤ ((μn n : Measure Ω) (U j)).toReal := by
    have hlt : ENNReal.ofReal (b j) < (μ : Measure Ω) (U j) :=
      (ENNReal.ofReal_lt_iff_lt_toReal (hb j).le (measure_ne_top _ _)).mpr (half_lt_self (hpos j))
    have low := hlt.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (hu j))
    exact (eventually_lt_of_lt_liminf low).mono (fun n hn =>
      ((ENNReal.ofReal_lt_iff_lt_toReal (hb j).le (measure_ne_top _ _)).mp hn).le)
  filter_upwards [eventually_all.mpr each] with n hn
  exact prod_le_prod (fun j _ => (hb j).le) (fun j _ => hn j)

/-- On a fixed compact metric range, any sequence of isotropic laws has
a subsequence and a single finite isotropic support template. Every word of
that template has positive asymptotic probability in every product of its
open neighborhoods. This is the compactness step in the upper comparison. -/
theorem compact_isotropic_anchor {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {r : ℕ}
    (V : Ω → Fin r → ℝ) (hv : Continuous V) (μn : ℕ → ProbabilityMeasure Ω)
    (hi : ∀ n a b, ∫ x, V x a * V x b ∂(μn n : Measure Ω) = if a=b then 1 else 0) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ (m : ℕ) (p : Fin m → ℝ) (a : Fin m → Ω),
      Isotropic p (V ∘ a) ∧ ∀ (k : ℕ) (f : Fin k → Fin m) (U : Fin k → Set Ω),
        (∀ j, IsOpen (U j)) → (∀ j, a (f j)∈U j) →
        ∃ c : ℝ, 0<c ∧ ∀ᶠ n in atTop, c ≤ ∏ j, ((μn (φ n) : Measure Ω) (U j)).toReal := by
  classical
  obtain ⟨μ,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq μn
  let q := fun x : Ω => fun j : Fin r × Fin r => V x j.1*V x j.2
  have hq : Continuous q := by unfold q; fun_prop
  have hort (a b : Fin r) : ∫ x, V x a * V x b ∂(μ : Measure Ω) = if a=b then 1 else 0 := by
    let g : C(Ω,ℝ) := ⟨fun x => V x a*V x b,by fun_prop⟩
    have H := (ProbabilityMeasure.continuous_integral_continuousMap g).continuousAt.tendsto.comp hlim
    change Tendsto (fun n => ∫ x, V x a*V x b ∂(μn (φ n) : Measure Ω)) atTop
      (𝓝 (∫ x, V x a*V x b ∂(μ : Measure Ω))) at H
    simp_rw [hi] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  have hqi : Integrable q (μ : Measure Ω) := hq.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have qmom : ∫ x, q x ∂(μ : Measure Ω) = fun j => if j.1=j.2 then 1 else 0 := by
    funext j
    have H := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r × Fin r => ℝ) j).integral_comp_comm hqi
    exact H.symm.trans (hort j.1 j.2)
  obtain ⟨m,p,a,ha,hs⟩ := compact_observable_sublaw (μ : Measure Ω) _
    (Measure.isClosed_support.isCompact) Measure.support_mem_ae V hv q (fun _ _ => rfl) hqi qmom
  refine ⟨φ,hφ,m,p,a,ha,?_⟩
  intro k f U hu hU
  exact support_rectangle_mass (μn ∘ φ) hlim (a ∘ f) (fun j => hs _) U hu hU

end
end VolumePaper.FixedEnd
