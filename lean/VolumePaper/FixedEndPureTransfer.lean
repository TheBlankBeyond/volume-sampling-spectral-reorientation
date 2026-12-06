import VolumePaper.FixedEndPurePadding
import VolumePaper.FixedEndDirectTrial
import VolumePaper.FixedEndSupportGames

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

private theorem physical_best_subset {n k : ℕ} (hk : k≤n) (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (O : Square n) (ho : Orthogonal O) :
    ∃ I : Finset (Fin n),I.card=k ∧ residual (orientation v O) I≤x v k := by
  let R := {z | ∃ J : Finset (Fin n), J.card=k ∧ z=residual (orientation v O) J}
  have hf : R.Finite := (Set.finite_range (residual (orientation v O))).subset
    (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
  obtain ⟨J,hJ⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (by simpa using hk)
  have hn : R.Nonempty := ⟨_,J,hJ.2,rfl⟩
  obtain ⟨I,hI,eq⟩ := hn.csInf_mem hf
  refine ⟨I,hI,x_lower_of_orientation hk v hv O ho _ ?_⟩
  intro K hK
  rw [←eq]
  exact csInf_le hf.bddBelow ⟨K,hK,rfl⟩

/-- For any prescribed positive physical spectrum, the small-dust
pure-head trial satisfies s Γ(s A⁻¹) ≤ x + s b with b uniform in s
and in the optimizing law. The finite dimension only needs to accommodate
the compressed ordinary support. -/
theorem uniform_pure_head_transfer {n r k : ℕ} (hr : 0<r) (hk : k≤n)
    (size : (r+1).choose 2≤n) (e : Fin r ↪ Fin n) (v : Fin n → ℝ) (hv : ∀ j,0<v j) :
    ∃ b : ℝ,0≤b ∧ ∀ s : ℝ,0<s →
      s*(extendedDesign k (s • (diagonal (v ∘ e))⁻¹)).toReal≤x v k+s*b := by
  obtain ⟨b,b0,bound⟩ := uniform_physical_head_decoder e v hv
  refine ⟨b,b0,?_⟩
  intro s hs
  let A := diagonal (v ∘ e)
  have hA : A.PosDef := posDef_diagonal_iff.mpr (fun j => hv (e j))
  let D := s • A⁻¹
  have upper : extendedDesign k D≤(((x v k+s*b)/s : ℝ):EReal) := by
    rw [direct_support_game hr D]
    apply sSup_le
    rintro z ⟨m,p,W,hm,iso,rfl⟩
    obtain ⟨O,ix,α,ho,weights,frame⟩ := padded_law_orientation e
      ((show m≤(r+1).choose 2 from hm).trans size) W p iso
    obtain ⟨I,hI,cost⟩ := physical_best_subset hk v hv O ho
    let B := physicalHeadDecoder e v O I
    let Y := O.submatrix (Subtype.val : I → Fin n) e
    let X := W.submatrix (fun j : I => ix j.val) id
    obtain ⟨B',hBp⟩ := attenuated_posterior_cost A X Y B (fun j : I => α j.val) (fun j => weights _)
      (fun i j => frame i.val j) s hs.le
    have hG : (s • (1 : Matrix I I ℝ)).PosDef := Matrix.PosDef.one.smul hs
    let N := A⁻¹+Xᵀ*(s • (1 : Matrix I I ℝ))⁻¹*X
    obtain ⟨_,_,min⟩ := posterior_minimum A _ X hA hG
    have best := (min B').trace_nonneg
    rw [trace_sub] at best
    have pd : N.PosDef := hA.inv.add_posSemidef (hG.inv.posSemidef.conjTranspose_mul_mul_same X)
    have pure := physical_pure_decoder_bound e v hv O ho I
    have norm := bound O ho I
    have loss : N⁻¹.trace≤x v k+s*b := by
      exact (sub_nonneg.mp best).trans (hBp.trans (add_le_add (pure.trans cost)
        (mul_le_mul_of_nonneg_left norm hs.le)))
    let j : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simpa using hI)).symm
    let f : Fin k → Fin m := fun a => ix (j a).val
    let V := W.submatrix f id
    have gram : Vᵀ*V=Xᵀ*X := by
      ext a c
      exact j.sum_comp (fun t : I => X t a*X t c)
    have hM : D+Vᵀ*V=s • N := by
      rw [gram]
      simp only [N,D,smul_add,inv_smul_real _ hs.ne' (by simp : (1 : Matrix I I ℝ).det≠0),
        inv_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    refine (iInf_le _ f).trans ?_
    change (if (D+Vᵀ*V).PosDef then ((D+Vᵀ*V)⁻¹.trace:EReal) else ⊤)≤_
    rw [hM,if_pos (pd.smul hs),inv_smul_real _ hs.ne' pd.det_pos.ne',trace_smul,smul_eq_mul,
      EReal.coe_le_coe_iff,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left loss (inv_nonneg.mpr hs.le)
  have rep := extended_design_real_of_bound D upper
  rw [←rep,EReal.coe_le_coe_iff] at upper
  simpa [mul_comm] using (le_div_iff₀ hs).mp upper

end
end VolumePaper.FixedEnd
