import VolumePaper.MultiEndOmissionResolvent

namespace VolumePaper.MultiEnd
open Matrix Finset Real Filter MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal Topology

noncomputable def featureGram {N r : ℕ} (U : RMat N r) (J : Finset (Fin N)) : Square r :=
  ∑i∈J,vecMulVec (U i) (U i)

theorem features_of_labels {N r q : ℕ} (U : RMat N r) (f : Fin q ↪ Fin N) :
    (U.submatrix f id)ᵀ*(U.submatrix f id)=featureGram U (univ.map f) := by
  ext i j
  simp [featureGram,Matrix.mul_apply,Matrix.sum_apply,vecMulVec,Matrix.submatrix_apply]

theorem feature_gram_mono {N r : ℕ} (U : RMat N r) {J K : Finset (Fin N)} (sub : J⊆K) :
    (featureGram U K-featureGram U J).PosSemidef := by
  have same := sum_sdiff sub (f:=fun i=>vecMulVec (U i) (U i))
  rw [featureGram,featureGram,←same,add_sub_cancel_right]
  exact posSemidef_sum _ (fun i _=>by simpa using posSemidef_vecMulVec_self_star (U i))

theorem feature_gram_pos {N r : ℕ} (U : RMat N r) (J : Finset (Fin N)) : (featureGram U J).PosSemidef :=
  posSemidef_sum _ (fun i _=>by simpa using posSemidef_vecMulVec_self_star (U i))

theorem physical_label_image {N q : ℕ} (S : ↥(physicalRowChoices N q)) :
    univ.map (physicalRowLabels S)=S.val := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (S.val.equivFin.symm ((finCongr (mem_powersetCard.mp S.property).2.symm) j)).property
  · simp [(mem_powersetCard.mp S.property).2]

/-- On a high-probability square-minor event a single frame also
protects every smaller physical row set in its feature coordinates. -/
theorem haar_omission_frame_of_square {N r : ℕ} (e : Fin r ↪ Fin N) (fit : r≤N)
    {u H : ℝ} (up : 0<u) (np : 0<N) (small : haarFrame N r e (someHaarMinor (q:=r) u H)<1) :
    ∃U : RMat N r,Parseval U ∧ ∀J : Finset (Fin N),J.card≤r →
      H<((N:ℝ) • featureGram U J+u • (1 : Square r))⁻¹.trace := by
  classical
  let μ := haarFrame N r e
  let K := someHaarMinor (N:=N) (r:=r) (q:=r) u H
  have choose : ∃U : RMat N r,Parseval U ∧ U∉K := by
    by_contra! no
    have sub : Set.univ≤ᵐ[μ] K := by
      filter_upwards [haar_frame_parseval e] with U pu; exact fun _=>no U pu
    exact (not_le.mpr small) (by simpa using measure_mono_ae sub)
  obtain ⟨U,pu,good⟩ := choose
  refine ⟨U,pu,?_⟩
  intro J jc
  obtain ⟨B,sub,bc⟩ := exists_superset_card_eq jc (by simpa using fit)
  let S : ↥(physicalRowChoices N r) := ⟨B,mem_powersetCard.mpr ⟨subset_univ _,bc⟩⟩
  let f := physicalRowLabels S
  let X := U.submatrix f id
  have low : H<((N:ℝ) • (X*Xᵀ)+u • (1 : Square r))⁻¹.trace := by
    by_contra! fail; exact good (Set.mem_iUnion.mpr ⟨S,fail⟩)
  have npos : 0<(N:ℝ) := by exact_mod_cast np
  have cols := low.trans_le (dual_ridge_trace_lower X up npos le_rfl)
  have xg : Xᵀ*X=featureGram U B := by rw [show Xᵀ*X=(U.submatrix f id)ᵀ*U.submatrix f id from rfl,
    features_of_labels,show univ.map f=B from physical_label_image S]
  rw [xg] at cols
  let R (I : Finset (Fin N)) := (N:ℝ) • featureGram U I+u • (1 : Square r)
  have pd (I) : (R I).PosDef := by
    dsimp only [R]; rw [add_comm]
    exact (Matrix.PosDef.one.smul up).add_posSemidef ((feature_gram_pos U I).smul npos.le)
  have gap : (R B-R J).PosSemidef := by
    dsimp only [R]; rw [add_sub_add_right_eq_sub,←smul_sub]
    exact (feature_gram_mono U sub).smul npos.le
  have tr := (inverse_difference_psd (pd J) (pd B) gap).trace_nonneg
  rw [trace_sub] at tr
  exact cols.trans_le (sub_nonneg.mp tr)

#print axioms haar_omission_frame_of_square
end VolumePaper.MultiEnd
