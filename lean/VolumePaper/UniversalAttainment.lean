import VolumePaper.UniversalTheorem
import VolumePaper.ProjectorLimit

namespace VolumePaper.Model
open Matrix Finset Filter Set PairTail
open scoped Topology

private theorem continuousAt_residual_orientation {n : ℕ} (v : Fin n → ℝ)
    (hv : ∀ i,0<v i) (I : Finset (Fin n)) (O : Square n) (hO : Orthogonal O) :
    ContinuousAt (fun V => residual (orientation v V) I) O := by
  let A (V : Square n) := orientation v V
  let P (V : Square n) := principal (A V)⁻¹ Iᶜ
  have hA : Continuous A := (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose
  have hp : (A O).PosDef := orientation_posDef v hv O hO
  have hAi : ContinuousAt (fun V => (A V)⁻¹) O := by
    apply ContinuousAt.comp _ hA.continuousAt
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hp.det_pos.ne'
  have hP : ContinuousAt P O := by
    have hh : Continuous (fun B : Square n => principal B Iᶜ) := continuous_matrix (fun i j => continuous_apply_apply i.val j.val)
    exact hh.continuousAt.comp hAi
  have hpd : (P O).PosDef := hp.inv.submatrix Subtype.val_injective
  have hin : ContinuousAt (fun V => (P V)⁻¹) O := by
    apply ContinuousAt.comp _ hP
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hpd.det_pos.ne'
  exact continuous_id.matrix_trace.continuousAt.comp hin

/-- The outer supremum and the inner infimum in the definition of x both
have witnesses, for every positive spectrum and every eligible subset size. -/
theorem universal_maximin_attained {n k : ℕ} (hk : k≤n) (v : Fin n → ℝ)
    (hv : ∀ i,0<v i) :
    ∃ O : Square n, Orthogonal O ∧
      ∃ I : Finset (Fin n), I.card=k ∧ x v k=residual (orientation v O) I ∧
        ∀ J : Finset (Fin n), J.card=k → residual (orientation v O) I ≤ residual (orientation v O) J := by
  classical
  let D := {O : Square n | Orthogonal O}
  let R (O : Square n) := {z | ∃ I : Finset (Fin n), I.card=k ∧ z=residual (orientation v O) I}
  have hf (O : Square n) : (R O).Finite := (Set.finite_range (residual (orientation v O))).subset
    (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
  obtain ⟨J,hJ⟩ := (powersetCard_nonempty.mpr (by simpa using hk) :
    ((univ : Finset (Fin n)).powersetCard k).Nonempty)
  have he (O : Square n) : (R O).Nonempty := ⟨_,J,(mem_powersetCard.mp hJ).2,rfl⟩
  have hsc : UpperSemicontinuousOn (fun O => sInf (R O)) D := by
    intro O ho b hb
    obtain ⟨I,hi,hI⟩ := (he O).csInf_mem (hf O)
    change sInf (R O)<b at hb
    rw [hI] at hb
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [(continuousAt_residual_orientation v hv I O ho).eventually (gt_mem_nhds hb)] with V hV
    exact (csInf_le (hf V).bddBelow ⟨I,hi,rfl⟩ : sInf (R V) ≤ _).trans_lt hV
  obtain ⟨O,ho,hmax⟩ := hsc.exists_isMaxOn (show D.Nonempty from ⟨1,by simp [D,Orthogonal,Parseval]⟩)
    (ProjectorLimit.compact_parseval n n)
  obtain ⟨I,hi,hI⟩ := (he O).csInf_mem (hf O)
  have hx : x v k=sInf (R O) := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨_,O,ho,rfl⟩
    · rintro _ ⟨V,hV,rfl⟩; exact hmax hV
    · intro a ha; exact ⟨_,⟨O,ho,rfl⟩,ha⟩
  refine ⟨O,ho,I,hi,hx.trans hI,?_⟩
  intro K hK
  rw [←hI]
  exact csInf_le (hf O).bddBelow ⟨K,hK,rfl⟩

#print axioms universal_maximin_attained
end VolumePaper.Model
