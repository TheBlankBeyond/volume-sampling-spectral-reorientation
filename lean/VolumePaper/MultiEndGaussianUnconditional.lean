import VolumePaper.MultiEndGaussianConditional
import VolumePaper.MultiEndGaussianRank

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The physical joint distance event is closed, despite the unconstrained
number of linear predictors in its variational definition. -/
theorem distance_batch_closed (r h : ℕ) (T : ℝ) :
    IsClosed {z : (Fin r → E) × (Fin h → E) | z.2∈simultaneousDistanceEvent z.1 T} := by
  change IsClosed {z : (Fin r → E) × (Fin h → E) | ∀i : Fin h,∀c : Fin r ⊕ Fin h → ℝ,
    c (.inr i)=1 → T≤‖∑j,c j • Sum.elim z.1 z.2 j‖^2}
  simp only [Set.setOf_forall]
  refine isClosed_iInter (fun i => isClosed_iInter (fun c => isClosed_iInter (fun _ => ?_)))
  apply isClosed_le continuous_const
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finsetSum
  intro j _
  cases j <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

/-- The actual Gaussian distance event, integrating out the frozen span.
For r untested columns and h specified columns, the codimension in the
exponent equals ambient dimension minus r, independently of h. -/
theorem gaussian_unconditional_distance_batch (r h : ℕ) (fit : r≤finrank ℝ E) (b : ℝ) (hb : 1<b) :
    let d := finrank ℝ E-r
    ((Measure.pi (fun _ : Fin r => stdGaussian E)).prod
      (Measure.pi (fun _ : Fin h => stdGaussian E))).real
      {z | z.2∈simultaneousDistanceEvent z.1 (b*d)} ≤
      Real.exp (-((h:ℝ)*d*(b-1-Real.log b)/2)) := by
  classical
  let d := finrank ℝ E-r
  let μ := Measure.pi (fun _ : Fin r => stdGaussian E)
  let ν := Measure.pi (fun _ : Fin h => stdGaussian E)
  let T := b*(d:ℝ)
  let p := Real.exp (-((h:ℝ)*d*(b-1-Real.log b)/2))
  let B := {z : (Fin r → E) × (Fin h → E) | z.2∈simultaneousDistanceEvent z.1 T}
  have pos : 0≤p := (Real.exp_pos _).le
  have ms : MeasurableSet B := (distance_batch_closed r h T).measurableSet
  have section_bound : ∀ᵐ a ∂μ,ν (simultaneousDistanceEvent a T) ≤ ENNReal.ofReal p := by
    filter_upwards [gaussian_columns_general_position (E:=E) r fit] with a indep
    let K := Submodule.span ℝ (Set.range a)
    have kdim : finrank ℝ K=r := by simpa only [Fintype.card_fin] using finrank_span_eq_card indep
    have both := K.finrank_add_finrank_orthogonal
    have ort : finrank ℝ Kᗮ=d := by dsimp [d]; omega
    have tr := gaussian_conditioned_distance_batch (h:=h) a b hb
    change ν.real (simultaneousDistanceEvent a (b*(finrank ℝ Kᗮ:ℝ)))≤_ at tr
    rw [ort] at tr
    have tr' := ENNReal.ofReal_le_ofReal tr
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using tr'
  change (μ.prod ν).real B≤p
  rw [←ENNReal.ofReal_le_ofReal_iff pos,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    Measure.prod_apply ms]
  change ∫⁻ a,ν (simultaneousDistanceEvent a T) ∂μ ≤ ENNReal.ofReal p
  simpa using lintegral_mono_ae section_bound

#print axioms gaussian_unconditional_distance_batch
end VolumePaper.MultiEnd
