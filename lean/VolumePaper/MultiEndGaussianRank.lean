import VolumePaper.MultiEndGaussianProjection

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem gaussian_zero_mass {d : ℕ} (hd : d=finrank ℝ E) (hp : 0<d) :
    stdGaussian E {0}=0 := by
  subst d
  let e := (stdOrthonormalBasis ℝ E).repr
  let G := fun z : Fin (finrank ℝ E) → ℝ => e.symm (WithLp.toLp 2 z)
  let μ := Measure.pi (fun _ : Fin (finrank ℝ E) => gaussianReal 0 1)
  have law : μ.map G=stdGaussian E := by
    change μ.map (e.symm ∘ WithLp.toLp 2)=stdGaussian E
    rw [←Measure.map_map (by fun_prop) (by fun_prop)]
    rw [show μ.map (WithLp.toLp 2) = stdGaussian _ from map_pi_eq_stdGaussian,stdGaussian_map]
  have non : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0,hp⟩⟩
  letI := non
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  rw [←law,Measure.map_apply (by dsimp [G]; fun_prop) (measurableSet_singleton 0)]
  have pre : G ⁻¹' {0} = {0} := by
    ext z
    change e.symm (WithLp.toLp 2 z)=0 ↔ z=0
    simp
  rw [pre]
  exact measure_singleton 0

/-- A standard Gaussian lies in any fixed proper subspace with
probability zero. No selected basis of the subspace is part of the
hypotheses. -/
theorem gaussian_subspace_null (K : Submodule ℝ E) (hk : finrank ℝ K<finrank ℝ E) :
    stdGaussian E (K:Set E)=0 := by
  have ort := K.finrank_add_finrank_orthogonal
  have kp : 0<finrank ℝ Kᗮ := by omega
  have sub : (K:Set E) ⊆ Kᗮ.orthogonalProjection ⁻¹' {0} := fun x hx =>
    K.orthogonalProjection_orthogonal_apply_eq_zero hx
  apply measure_mono_null sub
  have law := gaussian_orthogonal_projection Kᗮ
  rw [←Measure.map_apply law.measurable (measurableSet_singleton 0),law.map_eq]
  exact gaussian_zero_mass rfl kp

/-- Every rectangular Gaussian column family has the expected rank
almost surely as long as the column count fits in the ambient space. -/
theorem gaussian_columns_general_position (r : ℕ) (fit : r≤finrank ℝ E) :
    ∀ᵐ a ∂Measure.pi (fun _ : Fin r => stdGaussian E),LinearIndependent ℝ a := by
  induction r with
  | zero => exact Filter.Eventually.of_forall (fun _ => linearIndependent_empty_type)
  | succ r ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => E) 0).symm
    have law := (measurePreserving_piFinSuccAbove (fun _ : Fin (r+1) => stdGaussian E) 0).symm
    have ms : MeasurableSet {a : Fin (r+1) → E | LinearIndependent ℝ a} :=
      isOpen_setOf_linearIndependent.measurableSet
    have me : MeasurableSet {z : E × (Fin r→E) | LinearIndependent ℝ (e z)} := e.measurable ms
    have prod : ∀ᵐ z : E×(Fin r→E) ∂(stdGaussian E).prod (Measure.pi (fun _ : Fin r => stdGaussian E)),
        LinearIndependent ℝ (e z) := by
      apply (Measure.ae_prod_iff_ae_ae me).mpr
      apply (Measure.ae_ae_comm me).mpr
      filter_upwards [ih (by omega)] with a ha
      let K := Submodule.span ℝ (Set.range a)
      have kr : finrank ℝ K=r := by simpa only [Fintype.card_fin] using finrank_span_eq_card ha
      have avoid : ∀ᵐ x ∂stdGaussian E,x∉K := by
        apply ae_iff.mpr
        simpa only [not_not] using gaussian_subspace_null K (by omega)
      filter_upwards [avoid] with x hx
      have eq : e (x,a)=Fin.cons x a := by
        ext i
        simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
      rw [eq,linearIndependent_finCons]
      exact ⟨ha,hx⟩
    change ∀ᵐ a ∂Measure.pi (fun _ : Fin (r+1) => stdGaussian E),LinearIndependent ℝ a
    rw [←law.map_eq,ae_map_iff law.aemeasurable ms]
    exact prod

#print axioms gaussian_subspace_null
#print axioms gaussian_columns_general_position
end VolumePaper.MultiEnd
