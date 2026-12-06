import VolumePaper.BoundaryFull

namespace VolumePaper.Model

open Matrix Finset Filter Set
open scoped Topology

private theorem continuous_ridgeCost {n d : ℕ} (J : Finset (Fin n)) {t : ℝ}
    (ht : 0 < t) : Continuous (fun U : RMat n d => ridgeCost U J t) := by
  apply continuous_iff_continuousAt.mpr
  intro U
  let A (V : RMat n d) := t • (1 : Matrix J J ℝ) + gram V J
  have hrows : Continuous (fun V : RMat n d => rows V J) :=
    continuous_matrix fun i j => continuous_apply_apply (i : Fin n) j
  have hA : Continuous A := continuous_const.add (hrows.matrix_mul hrows.matrix_transpose)
  have hp : (A U).PosDef :=
    (Matrix.PosDef.one.smul ht).add_posSemidef (ProjectorLimit.gram_posSemidef U J)
  have hi : ContinuousAt (fun V => (A V)⁻¹) U := by
    apply ContinuousAt.comp _ hA.continuousAt
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hp.det_pos.ne'
  exact continuous_id.matrix_trace.continuousAt.comp hi

/-- The protected numerator on every matched positive ray is attained by a
real orthogonal orientation. Thus the real supremum in the model is a
maximum on the domain of the projector proposition. -/
theorem matched_numerator_attained {n d k : ℕ} (e : Fin d ↪ Fin n)
    (hk : k + d = n) {t : ℝ} (ht : 0 < t) :
    ∃ O : Square n, Orthogonal O ∧
      x (matchedSpectrum e t) k =
        sInf {v | ∃ I : Finset (Fin n), I.card = k ∧
          v = residual (orientation (matchedSpectrum e t) O) I} := by
  classical
  let D := {U : RMat n d | Parseval U}
  have hne : D.Nonempty := ProjectorLimit.exists_parseval (by omega)
  have hu : UpperSemicontinuousOn (fun U : RMat n d => ridgeMinimum U t) D := by
    intro U hU b hb
    change ridgeMinimum U t < b at hb
    let E := {r | ∃ J : Finset (Fin n), J.card = d ∧ r = ridgeCost U J t}
    have he : E.Nonempty := by
      obtain ⟨J,hJ,_⟩ := ProjectorLimit.parseval_hasBasis U hU
      exact ⟨_,J,hJ,rfl⟩
    have hfin : E.Finite := (Set.finite_range (fun J : Finset (Fin n) => ridgeCost U J t)).subset
      (by rintro _ ⟨J, _, rfl⟩; exact ⟨J,rfl⟩)
    obtain ⟨J,hJ,hv⟩ := he.csInf_mem hfin
    change ridgeMinimum U t = ridgeCost U J t at hv
    rw [hv] at hb
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(continuous_ridgeCost J ht).continuousAt.eventually (gt_mem_nhds hb)] with V hvV
    have hvfin : {r | ∃ H : Finset (Fin n), H.card = d ∧ r = ridgeCost V H t}.Finite :=
      (Set.finite_range (fun H : Finset (Fin n) => ridgeCost V H t)).subset
        (by rintro _ ⟨H, _, rfl⟩; exact ⟨H,rfl⟩)
    exact (csInf_le hvfin.bddBelow ⟨J,hJ,rfl⟩ : ridgeMinimum V t ≤ _).trans_lt hvV
  obtain ⟨U,hU,hmax⟩ := hu.exists_isMaxOn hne (ProjectorLimit.compact_parseval n d)
  obtain ⟨O,hO,heO⟩ := extend_parseval e U hU
  have hOU : O.submatrix id e = U := by ext i j; exact heO i j
  refine ⟨O,hO,?_⟩
  rw [matched_numerator e hk ht]
  have hv : ridgeMaximum n d t = ridgeMinimum U t := by
    unfold ridgeMaximum
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨_,U,hU,rfl⟩
    · rintro _ ⟨V,hV,rfl⟩
      exact hmax hV
    · intro a ha
      exact ⟨_,⟨U,hU,rfl⟩,ha⟩
  rw [hv, ← hOU]
  unfold ridgeMinimum
  congr 1
  ext r
  constructor
  · rintro ⟨J,hJ,rfl⟩
    refine ⟨Jᶜ, by rw [card_compl, Fintype.card_fin, hJ]; omega, ?_⟩
    rw [matched_residual e O hO ht, compl_compl]
  · rintro ⟨I,hI,rfl⟩
    exact ⟨Iᶜ, by rw [card_compl, Fintype.card_fin, hI]; omega, matched_residual e O hO ht I⟩

end VolumePaper.Model
