import VolumePaper.MultiEndWishartRidgeComparison

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

abbrev physicalRowChoices (N q : ℕ) := (Finset.univ : Finset (Fin N)).powersetCard q

noncomputable def physicalRowLabels {N q : ℕ} (J : ↥(physicalRowChoices N q)) : Fin q ↪ Fin N :=
  let card := (Finset.mem_powersetCard.mp J.property).2
  (finCongr card.symm).toEmbedding.trans (J.val.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))

/-- The failure event scans each unordered physical row set exactly once.
The tested Gram acts on the row space, as in the omission construction. -/
def smallPhysicalRowMinor (N R q : ℕ) (z H : ℝ) : Set (RMat N R) :=
  ⋃ J : ↥(physicalRowChoices N q),
    (fun X : RMat N R => (X.submatrix (physicalRowLabels J) id)ᵀ) ⁻¹' smallRidgeTrace R q z H

theorem physical_row_minor_probability (N R q : ℕ) (z H : ℝ) :
    standardArray N R (smallPhysicalRowMinor N R q z H) ≤
      (N.choose q : ℝ≥0∞)*standardArray R q (smallRidgeTrace R q z H) := by
  classical
  let I := ↥(physicalRowChoices N q)
  let S := smallRidgeTrace R q z H
  let T (J : I) (X : RMat N R) := (X.submatrix (physicalRowLabels J) id)ᵀ
  have prob (J : I) : standardArray N R ((T J) ⁻¹' S) = standardArray R q S := by
    have law := (transpose_standard_array q R).comp (iid_restrict_labels (standardCoordinates R) (physicalRowLabels J))
    exact law.measure_preimage (small_ridge_trace_measurable R q z H).nullMeasurableSet
  apply (measure_iUnion_le (fun J : I => (T J) ⁻¹' S)).trans_eq
  simp only [prob,tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp [I,S,physicalRowChoices]

#print axioms physical_row_minor_probability
end VolumePaper.MultiEnd
