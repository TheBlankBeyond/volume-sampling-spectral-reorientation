import VolumePaper.MultiEndGaussianUnconditional

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Restricting a product law to physically distinct labeled coordinates
preserves the product law on those coordinates. -/
theorem iid_restrict_labels {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (e : κ ↪ ι) :
    MeasurePreserving (fun x : ι → X => x ∘ e) (Measure.pi (fun _ : ι => μ))
      (Measure.pi (fun _ : κ => μ)) := by
  let M := Measure.pi (fun _ : ι => μ)
  have independent : iIndepFun (fun i (x : ι→X) => x i) M :=
    iIndepFun_pi (X:=fun _ : ι => id) (fun _ => aemeasurable_id)
  have restricted : iIndepFun (fun j (x : ι→X) => x (e j)) M :=
    iIndepFun.precomp e.injective independent
  have law := iIndepFun.map_fun_eq_pi_map (fun j => (measurable_pi_apply (e j)).aemeasurable) restricted
  have marginal (j : κ) : M.map (fun x => x (e j))=μ :=
    (measurePreserving_eval (fun _ : ι => μ) (e j)).map_eq
  refine ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply _),?_⟩
  simpa only [marginal] using law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The specified-column bound inside an ambient family of arbitrary
size, with the untested and tested physical labels assigned disjointly. -/
theorem gaussian_selected_distance_batch {N r h : ℕ} (e : Fin r ⊕ Fin h ↪ Fin N)
    (fit : r≤finrank ℝ E) (b : ℝ) (hb : 1<b) :
    let d := finrank ℝ E-r
    (Measure.pi (fun _ : Fin N => stdGaussian E)).real
      {x | (fun i => x (e (.inr i))) ∈ simultaneousDistanceEvent
        (fun j => x (e (.inl j))) (b*d)} ≤ Real.exp (-((h:ℝ)*d*(b-1-Real.log b)/2)) := by
  let F (x : Fin N → E) := ((fun j : Fin r => x (e (.inl j))),fun i : Fin h => x (e (.inr i)))
  let d := finrank ℝ E-r
  let S := {z : (Fin r → E) × (Fin h → E) | z.2∈simultaneousDistanceEvent z.1 (b*d)}
  let μ := Measure.pi (fun _ : Fin N => stdGaussian E)
  let ν := (Measure.pi (fun _ : Fin r => stdGaussian E)).prod (Measure.pi (fun _ : Fin h => stdGaussian E))
  have law : MeasurePreserving F μ ν :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin h => stdGaussian E)).comp
      (iid_restrict_labels _ e)
  have ms : MeasurableSet S := (distance_batch_closed r h _).measurableSet
  change μ.real (F ⁻¹' S) ≤ _
  rw [←map_measureReal_apply_of_aemeasurable law.aemeasurable ms,law.map_eq]
  exact gaussian_unconditional_distance_batch r h fit b hb

#print axioms iid_restrict_labels
#print axioms gaussian_selected_distance_batch
end VolumePaper.MultiEnd
