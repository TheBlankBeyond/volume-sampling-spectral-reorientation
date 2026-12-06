import VolumePaper.PairTailLift
import VolumePaper.PairTailSpectralData

namespace VolumePaper.PairTail
open Matrix Finset VolumePaper.Model
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- Every real orthogonal orientation of the prescribed ordered positive
spectrum admits the physical pair bound. -/
theorem oriented_pairtail {n : ℕ} (hn : 3 ≤ n) (ev : Fin n → ℝ)
    (he : ∀ k, 0 < ev k) (hs : Antitone ev) (O : Square n) (ho : Orthogonal O) :
    ∃ I : Finset (Fin n), I.card=2 ∧
      residual (orientation ev O) I ≤ (7*S₂ ev + 2*ev ⟨2,by omega⟩)/3 := by
  classical
  obtain ⟨U,D,T,hdec,hU,hT,hTU,htr,htpos,hdiag,hray⟩ :=
    spectral_tail_data hn ev he hs O ho
  have ortho (a b : Fin 2) :
      dot (fun i => U i a) (fun i => U i b) = if a=b then 1 else 0 := by
    have t := congrArg (fun M : Square 2 => M a b) hU
    simpa only [dot,Matrix.mul_apply,transpose_apply,Matrix.one_apply] using t
  have ker (a : Fin 2) : form T (fun i => U i a) (fun i => U i a)=0 := by
    have row (i : Fin n) : ∑ j, T i j * U j a = 0 := by
      have t := congrArg (fun M : RMat n 2 => M i a) hTU
      simpa only [Matrix.mul_apply,zero_apply] using t
    simp only [form,← Finset.mul_sum,row,mul_zero,sum_const_zero]
  obtain ⟨i,j,hij,hd,hb⟩ := covariance_pair (fun i => U i 0) (fun i => U i 1) T
    (ev ⟨2,by omega⟩) (by simpa using ortho 0 0) (by simpa using ortho 1 1)
    (by simpa using ortho 0 1) (he _).le htpos hdiag (by rw [ker,ker,zero_add]) hray
  refine ⟨{i,j},by simp [hij],?_⟩
  have bound := (residual_pair_formula_bound (orientation_posDef ev he O ho) U D hdec hU hT hTU
    i j hd).trans hb
  simpa only [htr] using bound

/-- The nonincreasing eigenvalues of the actual SPD matrix, with index
type cast from mathlib's cardinality index to the given dimension. -/
noncomputable def orderedEigenvalues {n : ℕ} {K : Square n} (hK : K.PosDef)
    (i : Fin n) : ℝ := hK.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Theorem pairtail for an arbitrary SPD matrix. Both the tail sum and the
third eigenvalue are computed from its own ordered Hermitian spectrum. -/
theorem pairtail {n : ℕ} (hn : 3 ≤ n) (K : Square n) (hK : K.PosDef) :
    ∃ I : Finset (Fin n), I.card=2 ∧
      residual K I ≤ (7*S₂ (orderedEigenvalues hK) + 2*orderedEigenvalues hK ⟨2,by omega⟩)/3 := by
  classical
  let H := hK.isHermitian
  let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  let V : Square n := H.eigenvectorUnitary
  let O := V.submatrix id e
  have val (k : Fin n) : orderedEigenvalues hK k = H.eigenvalues (e k) := by
    simp [orderedEigenvalues,Matrix.IsHermitian.eigenvalues,e]
  have ho : Orthogonal O := by
    have hv : Vᵀ*V=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
    ext i j
    have eq := congrArg (fun M : Square n => M (e i) (e j)) hv
    simpa [O,Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff] using eq
  have hk : K = orientation (orderedEigenvalues hK) O := by
    have spec : K=orientation H.eigenvalues V := H.spectral_theorem
    refine spec.trans ?_
    ext i j
    simp only [pairtail_orient_entry,O,submatrix_apply,id_eq,val]
    exact (e.sum_comp (fun k => (V i k * H.eigenvalues k)*V j k)).symm
  have anti : Antitone (orderedEigenvalues hK) := fun _ _ hij => H.eigenvalues₀_antitone hij
  have pos (k : Fin n) : 0 < orderedEigenvalues hK k := by rw [val]; exact hK.eigenvalues_pos _
  obtain ⟨I,hI,hb⟩ := oriented_pairtail hn _ pos anti O ho
  exact ⟨I,hI,(congrArg (fun M => residual M I) hk).le.trans hb⟩

/-- The same constant bounds the protected worst-orientation pair cost. -/
theorem pairtail_x {n : ℕ} (hn : 3 ≤ n) (ev : Fin n → ℝ)
    (he : ∀ k, 0 < ev k) (hs : Antitone ev) :
    x ev 2 ≤ (7*S₂ ev + 2*ev ⟨2,by omega⟩)/3 := by
  classical
  unfold x
  apply csSup_le
  · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
  · rintro r ⟨O,ho,rfl⟩
    obtain ⟨I,hI,hb⟩ := oriented_pairtail hn ev he hs O ho
    refine le_trans ?_ hb
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro z ⟨J,_,rfl⟩
      have hK := orientation_posDef ev he O ho
      exact ((hK.inv.submatrix (Subtype.val_injective (p := fun i => i ∈ Jᶜ))).inv).posSemidef.trace_nonneg
    · exact ⟨I,hI,rfl⟩

#print axioms pairtail
#print axioms pairtail_x
end VolumePaper.PairTail
