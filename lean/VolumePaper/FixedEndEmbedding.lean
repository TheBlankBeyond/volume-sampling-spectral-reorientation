import VolumePaper.FixedEndGroups
import VolumePaper.FixedEndSpectralRows

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- A grouped lower posterior in the original ordered head coordinates. Here
the geometric hypotheses refer directly to the actual oriented tail and
factorization of the selected head rows. -/
theorem physical_embedded_group_lower {n r : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (ev : Fin n → ℝ) (hv : ∀ j, 0<ev j) (O : Square n) (ho : Orthogonal O)
    (e : Fin r ↪ Fin n) (I : Finset (Fin n)) {b : ℝ} (hb : 0≤b)
    (hcap : ∀ j ∈ (matchedPositions e)ᶜ, ev j≤b)
    (P : Matrix I γ ℝ) (G : Matrix γ (Fin r) ℝ) (L : Matrix γ γ ℝ) (hL : L.PosDef)
    (hX : O.submatrix (fun i : I => i.val) e=P*G)
    (hfloor : (principal (orientation (fun j => if j∈matchedPositions e then 0 else ev j) O) I
      -P*L*Pᵀ).PosSemidef) :
    (∑ j ∈ (matchedPositions e)ᶜ, ev j)-I.card*b+
      ((diagonal (ev ∘ e))⁻¹+Gᵀ*L⁻¹*G)⁻¹.trace ≤ Model.residual (orientation ev O) I := by
  let H := matchedPositions e
  let F : Fin r ≃ H := Equiv.ofBijective (fun j => (⟨e j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩ : H))
    ⟨fun _ _ h => e.injective (congrArg Subtype.val h),by
      rintro ⟨j,hj⟩
      obtain ⟨l,_,eq⟩ := mem_map.mp hj
      exact ⟨l,Subtype.ext eq⟩⟩
  have hf (j) : (F j).val=e j := rfl
  have inv (j : H) : e (F.symm j)=j.val := (hf _).symm.trans (congrArg Subtype.val (F.apply_symm_apply _))
  let G' := G.submatrix id F.symm
  let X : Matrix I H ℝ := fun i j => O i.val j.val
  let D := diagonal (ev ∘ e)
  let Dh := diagonal (fun j : H => ev j)
  let T := orientation (fun j => if j∈H then 0 else ev j) O
  have xeq : X=P*G' := by
    ext i j
    have hh := congrArg (fun M : Matrix I (Fin r) ℝ => M i (F.symm j)) hX
    change O i.val (e (F.symm j))=(P*G) i (F.symm j) at hh
    simpa only [X,G',Matrix.mul_apply,submatrix_apply,id_eq,inv] using hh
  have decomposition : principal (orientation ev O) I-X*Dh*Xᵀ=principal T I := by
    have h := (physical_head_tail_split e ev hv O ho).1
    ext i j
    have entry := congrArg (fun K : Square n => K i.val j.val) h
    change orientation ev O i.val j.val-(X*Dh*Xᵀ) i j=T i.val j.val
    let U := O.submatrix id e
    change orientation ev O i.val j.val=(U*D*Uᵀ) i.val j.val+T i.val j.val at entry
    suffices same : (U*D*Uᵀ) i.val j.val=(X*Dh*Xᵀ) i j by rw [entry,same]; abel
    rw [Matrix.mul_apply,Matrix.mul_apply,←F.sum_comp]
    simp only [Matrix.mul_diagonal,transpose_apply,D,Dh,X,U,submatrix_apply,id_eq,hf,Function.comp_apply]
  have floor : (principal (orientation ev O) I-(P*G')*Dh*(P*G')ᵀ-P*L*Pᵀ).PosSemidef := by
    rw [←xeq,decomposition]
    exact hfloor
  have hn := physical_group_lower ev hv O ho H I hb hcap P G' L hL xeq floor
  have dh : Dh=D.submatrix F.symm F.symm := by
    ext i j
    by_cases h : i=j <;> simp [D,Dh,diagonal_apply,h,F.symm.injective.eq_iff,inv]
  have gram : G'ᵀ*L⁻¹*G'=(Gᵀ*L⁻¹*G).submatrix F.symm F.symm := by
    ext i j
    simp only [G',Matrix.mul_apply,transpose_apply,submatrix_apply,id_eq]
  change (∑ j∈Hᶜ, ev j)-I.card*b+(Dh⁻¹+G'ᵀ*L⁻¹*G')⁻¹.trace≤_ at hn
  rw [dh,inv_submatrix_equiv,gram] at hn
  change (∑ j∈Hᶜ, ev j)-I.card*b+((D⁻¹+Gᵀ*L⁻¹*G).submatrix F.symm F.symm)⁻¹.trace≤_ at hn
  rw [inv_submatrix_equiv] at hn
  have tr := F.symm.sum_comp (fun j => (D⁻¹+Gᵀ*L⁻¹*G)⁻¹ j j)
  change ((D⁻¹+Gᵀ*L⁻¹*G)⁻¹.submatrix F.symm F.symm).trace=(D⁻¹+Gᵀ*L⁻¹*G)⁻¹.trace at tr
  rw [tr] at hn
  exact hn

end
end VolumePaper.FixedEnd
