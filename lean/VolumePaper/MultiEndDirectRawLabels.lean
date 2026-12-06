import VolumePaper.MultiEndHaarOmissionWitness

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- The event on unordered physical sets controls every choice of order and
every larger tested size. Repeated subtype patterns incur no extra raw
Haar minor entropy. -/
theorem direct_raw_labels {N r q q₀ : ℕ} (np : 0<N) (room : q₀≤q)
    (U : RMat N r) (f : Fin q ↪ Fin N) {u H : ℝ} (up : 0<u)
    (good : U∉someHaarMinor (q:=q₀) u H) :
    let X := U.submatrix f id
    H<((N:ℝ) • (X*Xᵀ)+u • (1 : Square q))⁻¹.trace := by
  classical
  let S : ↥(physicalRowChoices N q) := ⟨univ.map f,mem_powersetCard.mpr ⟨subset_univ _,by simp⟩⟩
  let g := physicalRowLabels S
  let X := U.submatrix f id
  let Y := U.submatrix g id
  have raw : H<((N:ℝ) • (Y*Yᵀ)+u • (1 : Square q))⁻¹.trace := by
    by_contra! low
    exact good (haar_row_deficit_monotone room up (Set.mem_iUnion.mpr ⟨S,low⟩))
  have same : Xᵀ*X=Yᵀ*Y := by
    rw [show Xᵀ*X=featureGram U (univ.map f) from features_of_labels U f,
      show Yᵀ*Y=featureGram U (univ.map g) from features_of_labels U g,physical_label_image S]
  have npos : 0<(N:ℝ) := by exact_mod_cast np
  have a := rectangular_ridge_trace X up npos
  have b := rectangular_ridge_trace Y up npos
  rw [same] at a
  rw [add_comm (u • (1 : Square q))] at a b
  change H<_
  apply raw.trans_eq
  apply mul_left_cancel₀ up.ne'
  linarith only [a,b]

#print axioms direct_raw_labels
end VolumePaper.MultiEnd
