import VolumePaper.MultiEndGaussianLabels

namespace VolumePaper.MultiEnd
open Module MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Flattening finite independent coordinates preserves their complete
joint law, including either empty coordinate set. -/
theorem iid_grid_uncurry {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X).symm
      (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => μ))) (Measure.pi (fun _ : ι×κ => μ)) := by
  classical
  let e := (MeasurableEquiv.curry ι κ X).symm
  refine ⟨e.measurable,(Measure.pi_eq (fun S ms => ?_)).symm⟩
  have pre : e ⁻¹' (Set.univ.pi S)=Set.univ.pi (fun i : ι => Set.univ.pi (fun j : κ => S (i,j))) := by
    ext z
    simp [e,Set.mem_pi,Function.uncurry,Prod.forall]
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi ms),pre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

/-- Transposing the rectangular array sends independent standard Gaussian
rows to independent standard Gaussian columns. -/
theorem gaussian_matrix_transpose (u v : ℕ) :
    MeasurePreserving (fun x : Fin u→EuclideanSpace ℝ (Fin v) =>
      fun j : Fin v => WithLp.toLp 2 (fun i : Fin u => x i j))
      (Measure.pi (fun _ => stdGaussian (EuclideanSpace ℝ (Fin v))))
      (Measure.pi (fun _ => stdGaussian (EuclideanSpace ℝ (Fin u)))) := by
  let μ := gaussianReal 0 1
  have coords (k : ℕ) : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k→ℝ))
      (Measure.pi (fun _ : Fin k => μ)) (stdGaussian (EuclideanSpace ℝ (Fin k))) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have rows := measurePreserving_pi (fun _ : Fin u => _) _ (fun _ => (coords v).symm)
  have cols := measurePreserving_pi (fun _ : Fin v => _) _ (fun _ => coords u)
  have flip := iid_restrict_labels μ ((Equiv.prodComm (Fin v) (Fin u)).toEmbedding)
  exact cols.comp (((iid_grid_uncurry μ (Fin v) (Fin u)).symm).comp
    (flip.comp ((iid_grid_uncurry μ (Fin u) (Fin v)).comp rows)))

/-- After freezing any set of exceptional Gaussian rows, projecting the
other rows to its nullspace and transposing yields independent standard
Gaussian columns of the correct length, in every orthonormal basis
of that physical nullspace. -/
theorem projected_gaussian_matrix_transpose {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : Submodule ℝ E) {v : ℕ} (e : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin v)) (u : ℕ) :
    MeasurePreserving (fun x : Fin u→E => fun j : Fin v =>
      WithLp.toLp 2 (fun i : Fin u => e (K.orthogonalProjection (x i)) j))
      (Measure.pi (fun _ => stdGaussian E))
      (Measure.pi (fun _ => stdGaussian (EuclideanSpace ℝ (Fin u)))) := by
  have basis : MeasurePreserving e (stdGaussian K) (stdGaussian (EuclideanSpace ℝ (Fin v))) :=
    ⟨e.continuous.measurable,stdGaussian_map e⟩
  exact (gaussian_matrix_transpose u v).comp (measurePreserving_pi _ _
    (fun _ => basis.comp (gaussian_orthogonal_projection K)))

#print axioms iid_grid_uncurry
#print axioms projected_gaussian_matrix_transpose
end VolumePaper.MultiEnd
