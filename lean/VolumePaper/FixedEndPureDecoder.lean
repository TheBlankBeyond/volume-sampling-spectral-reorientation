import VolumePaper.FixedEndGroups
import VolumePaper.FixedEndUniformDesign
import VolumePaper.UniversalAttainment

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse VolumePaper.PairTail
open scoped BigOperators Classical Topology
noncomputable section

def physicalHeadDecoder {n r : ℕ} (e : Fin r ↪ Fin n) (v : Fin n → ℝ) (O : Square n)
    (I : Finset (Fin n)) : Matrix (Fin r) I ℝ :=
  (diagonal v*(rows O I)ᵀ*(principal (orientation v O) I)⁻¹).submatrix e id

private theorem pure_cost_formula {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (v : ι → ℝ) (X : Matrix κ ι ℝ) (B : Matrix ι κ ℝ) :
    (posteriorError (diagonal v) 0 X B).trace=
      ∑ i,∑ j,v j*((if i=j then 1 else 0)-(B*X) i j)^2 := by
  simp only [posteriorError,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  let R : Matrix ι ι ℝ := 1-B*X
  change (∑ i : ι,∑ j : ι,(R*diagonal v) i j*(R i j))=_
  dsimp only [R]
  simp only [Matrix.mul_diagonal,Matrix.sub_apply,Matrix.one_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- The finite decoder obtained from the actual selected positive physical
block is already a feasible pure-head estimator. Its error on the retained
head coordinates is bounded by the entire actual residual. -/
theorem physical_pure_decoder_bound {n r : ℕ} (e : Fin r ↪ Fin n) (v : Fin n → ℝ)
    (hv : ∀ j,0<v j) (O : Square n) (ho : Orthogonal O) (I : Finset (Fin n)) :
    let X := O.submatrix (Subtype.val : I → Fin n) e
    (posteriorError (diagonal (v ∘ e)) 0 X (physicalHeadDecoder e v O I)).trace≤
      residual (orientation v O) I := by
  let A := diagonal v
  let W := rows O I
  let Q := principal (orientation v O) I
  let B := A*Wᵀ*Q⁻¹
  have hQ : Q.PosDef := (orientation_posDef v hv O ho).submatrix Subtype.val_injective
  have decomp : Q-W*A*Wᵀ=0 := sub_eq_zero.mpr (principal_as_factor v O I)
  have prior : A.PosDef := posDef_diagonal_iff.mpr hv
  have total : (posteriorError A 0 W B).trace=residual (orientation v O) I := by
    have eq := congrArg Matrix.trace (actual_head_posterior A prior.isHermitian W Q hQ)
    rw [decomp,trace_sub] at eq
    rw [(physical_influences v hv O ho I).2.2,eq]
    simp only [A,Matrix.trace,diag_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,diagonal_apply_eq]
    congr 1
    apply sum_congr rfl
    intro j _
    change v j*(Wᵀ*Q⁻¹*W) j j*v j=v j*(v j*(Wᵀ*Q⁻¹*W) j j)
    ring
  rw [←total]
  dsimp only
  rw [pure_cost_formula,pure_cost_formula]
  let F (i j : Fin n) := v j*((if i=j then 1 else 0)-(B*W) i j)^2
  have f0 i j : 0≤F i j := mul_nonneg (hv j).le (sq_nonneg _)
  let H := univ.map e
  have cut (f : Fin n → ℝ) (hf : ∀ i,0≤f i) : (∑ i,f (e i))≤∑ i,f i := by
    calc
      _ = ∑ i∈H,f i := by simp [H]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)
  have sub : (∑ i,∑ j,F (e i) (e j))≤∑ i,∑ j,F i j :=
    (sum_le_sum (fun i _ => cut (F (e i)) (f0 _))).trans (cut _ (fun i => sum_nonneg (fun j _ => f0 i j)))
  apply le_trans _ sub
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [F,Function.comp_apply,e.injective.eq_iff]
  rfl

/-- A single finite coefficient bound controls all head decoders on a
fixed positive spectrum, across every orientation and every selection. -/
theorem uniform_physical_head_decoder {n r : ℕ} (e : Fin r ↪ Fin n) (v : Fin n → ℝ)
    (hv : ∀ j,0<v j) : ∃ b : ℝ, 0≤b ∧ ∀ O : Square n, Orthogonal O →
      ∀ I : Finset (Fin n), let B := physicalHeadDecoder e v O I
        (B*Bᵀ).trace≤b := by
  let D := {O : Square n | Orthogonal O}
  let f (I : Finset (Fin n)) (O : Square n) := let B := physicalHeadDecoder e v O I
    (B*Bᵀ).trace
  have continuity (I : Finset (Fin n)) : ContinuousOn (f I) D := by
    intro O ho
    have q : Continuous (fun U : Square n => principal (orientation v U) I) := by
      unfold principal orientation
      fun_prop
    have pd := (orientation_posDef v hv O ho).submatrix (Subtype.val_injective (p:=fun i => i∈I))
    have qi : ContinuousAt (fun U : Square n => (principal (orientation v U) I)⁻¹) O := by
      apply ContinuousAt.comp (f:=fun U : Square n => principal (orientation v U) I)
        (g:=fun M : Matrix I I ℝ => M⁻¹) _ q.continuousAt
      apply continuousAt_matrix_inv
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ pd.det_pos.ne'
    apply ContinuousAt.continuousWithinAt
    unfold f physicalHeadDecoder rows
    fun_prop
  choose z hz hm using fun I => (ProjectorLimit.compact_parseval n n).exists_isMaxOn
    ⟨1,by simp [Orthogonal,Parseval]⟩ (continuity I)
  refine ⟨∑ I,|f I (z I)|,sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro O ho I
  exact ((hm I ho).trans (le_abs_self _)).trans
    (single_le_sum (fun J (_:J∈univ) => abs_nonneg (f J (z J))) (mem_univ I))

end
end VolumePaper.FixedEnd
