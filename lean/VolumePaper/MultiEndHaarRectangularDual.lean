import VolumePaper.MultiEndHaarPolarOrbit
import Mathlib.MeasureTheory.Group.Measure

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model

theorem orthogonal_haar_inversion (N : ℕ) :
    MeasurePreserving Inv.inv (orthogonalHaar N) (orthogonalHaar N) := by
  let μ := orthogonalHaar N
  letI := orthogonal_compact_space N
  letI : μ.IsHaarMeasure := by dsimp [μ,orthogonalHaar]; infer_instance
  letI : μ.inv.IsHaarMeasure := { }
  letI : IsProbabilityMeasure μ.inv := Measure.isProbabilityMeasure_map (by fun_prop)
  have eq : μ.inv=μ := Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  exact ⟨by fun_prop,eq⟩

/-- Transposing any fixed rectangular block of a Haar frame exchanges
its row labels and feature labels, including non-leading columns. -/
theorem transposed_haar_block {N r q : ℕ} (e : Fin r ↪ Fin N) (f : Fin q ↪ Fin N) :
    (haarFrame N r e).map (fun U=>(U.submatrix f id)ᵀ)=
      (haarFrame N q f).map (fun V=>V.submatrix e id) := by
  let μ := orthogonalHaar N
  let E (Q : RealOrthogonal N) := Q.val.submatrix id e
  let F (Q : RealOrthogonal N) := Q.val.submatrix id f
  let R (U : RMat N r) := (U.submatrix f id)ᵀ
  let S (U : RMat N q) := U.submatrix e id
  have mr : Measurable R := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun U : Fin N→Fin r→ℝ=>U (f j) i)
    fun_prop
  have ms : Measurable S := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun U : Fin N→Fin q→ℝ=>U (e i) j)
    fun_prop
  change (μ.map E).map R=(μ.map F).map S
  rw [Measure.map_map mr (measurable_frame_columns e),Measure.map_map ms (measurable_frame_columns f)]
  have inv := orthogonal_haar_inversion N
  have eq : R ∘ E=(S ∘ F) ∘ Inv.inv := by
    funext Q i j
    rfl
  rw [eq,←Measure.map_map (ms.comp (measurable_frame_columns f)) inv.measurable,inv.map_eq]

#print axioms orthogonal_haar_inversion
#print axioms transposed_haar_block
end VolumePaper.MultiEnd
