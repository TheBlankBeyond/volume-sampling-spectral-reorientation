import VolumePaper.MultiEndWishartSpectralCut
import VolumePaper.ProjectorLimit

namespace VolumePaper.MultiEnd
open Finset Matrix Real VolumePaper.Model
open scoped BigOperators

private noncomputable def cutEquiv {r : ℕ} (I : Finset (Fin r)) : Fin I.card⊕Fin Iᶜ.card≃Fin r := by
  classical
  let f : Fin I.card⊕Fin Iᶜ.card→Fin r := Sum.elim (fun i=>(I.equivFin.symm i).val) (fun j=>(Iᶜ.equivFin.symm j).val)
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (I.equivFin.symm.injective (Subtype.ext eq))
      | inr j =>
        have h := (I.equivFin.symm i).property
        have bad := mem_compl.mp (Iᶜ.equivFin.symm j).property
        change (I.equivFin.symm i).val=(Iᶜ.equivFin.symm j).val at eq
        exact False.elim (bad (eq ▸ h))
    | inr i =>
      cases j with
      | inl j =>
        have h := (I.equivFin.symm j).property
        have bad := mem_compl.mp (Iᶜ.equivFin.symm i).property
        change (Iᶜ.equivFin.symm i).val=(I.equivFin.symm j).val at eq
        exact False.elim (bad (eq.symm ▸ h))
      | inr j => exact congrArg Sum.inr (Iᶜ.equivFin.symm.injective (Subtype.ext eq))
  · intro i
    by_cases hi : i∈I
    · exact ⟨.inl (I.equivFin ⟨i,hi⟩),by simp [f]⟩
    · exact ⟨.inr (Iᶜ.equivFin ⟨i,mem_compl.mpr hi⟩),by simp [f]⟩

theorem spectral_cut_presentation {r : ℕ} (W : Square r) (ps : W.PosSemidef) {w z H : ℝ}
    (wp : 0<w) (zp : 0<z) (cap : (W+z • (1 : Square r))⁻¹.trace≤H) :
    ∃(t m : ℕ) (e : Fin t⊕Fin m≃Fin r) (Q : Square r) (low : Fin t→ℝ) (D S : Square m),
      (t:ℝ)≤(w+z)*H ∧ Orthogonal Q ∧ (∀i,0≤low i) ∧ D*S=1 ∧
      W=Q*(fromBlocks (diagonal low) 0 0 (D*Dᵀ)).submatrix e.symm e.symm*Qᵀ ∧
      (Sᵀ*S).trace≤(1+z/w)*H := by
  classical
  let v := ps.isHermitian.eigenvalues
  let Q : Square r := ps.isHermitian.eigenvectorUnitary
  have hQ : Orthogonal Q := Unitary.coe_star_mul_self ps.isHermitian.eigenvectorUnitary
  have vn (i) : 0≤v i := ps.eigenvalues_nonneg _
  have ev : W=Q*diagonal v*Qᵀ := ps.isHermitian.spectral_theorem
  have inv := VolumePaper.ProjectorLimit.trace_resolvent ps.isHermitian z (fun i=>(add_pos_of_pos_of_nonneg zp (vn i)).ne')
  have sc : (∑i,(v i+z)⁻¹)≤H := by
    rw [add_comm,inv] at cap
    simpa only [v,add_comm] using cap
  let I := lowSpectralCut v w
  let e := cutEquiv I
  let a (i : Fin I.card) := v (I.equivFin.symm i).val
  let b (j : Fin Iᶜ.card) := v (Iᶜ.equivFin.symm j).val
  have bp (j) : 0<b j := by
    have h := mem_compl.mp (Iᶜ.equivFin.symm j).property
    have lt : w<b j := by simpa [b,I,lowSpectralCut] using h
    exact wp.trans lt
  let D := diagonal (fun j=>sqrt (b j))
  let S := diagonal (fun j=>(sqrt (b j))⁻¹)
  have one : D*S=1 := by
    dsimp only [D,S]; rw [diagonal_mul_diagonal]
    simp [fun j=>mul_inv_cancel₀ (sqrt_pos.mpr (bp j)).ne']
  have gram : D*Dᵀ=diagonal b := by
    dsimp only [D]; rw [diagonal_transpose,diagonal_mul_diagonal]
    congr 1
    funext j
    exact Real.mul_self_sqrt (bp _).le
  have cg : (Sᵀ*S).trace=∑i∈Iᶜ,(v i)⁻¹ := by
    dsimp only [S]
    rw [diagonal_transpose,diagonal_mul_diagonal,trace_diagonal]
    have term (j) : (sqrt (b j))⁻¹*(sqrt (b j))⁻¹=(b j)⁻¹ := by rw [←_root_.mul_inv_rev,Real.mul_self_sqrt (bp _).le]
    simp_rw [term]
    exact ((Iᶜ.equivFin.symm.sum_comp (fun i : ↥(Iᶜ : Finset (Fin r))=>(v i.val)⁻¹))).trans (sum_coe_sort Iᶜ (fun i=>(v i)⁻¹))
  have bounds := ridge_spectral_cut v vn wp zp sc
  refine ⟨I.card,Iᶜ.card,e,Q,a,D,S,bounds.1,hQ,fun i=>vn _,one,?_,cg ▸ bounds.2⟩
  rw [gram,ev]
  congr 2
  ext i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [submatrix_apply,Equiv.symm_apply_apply,Matrix.diagonal_apply,e.injective.eq_iff]
  cases i <;> cases j <;> simp [a,b,e,cutEquiv,diagonal]

#print axioms spectral_cut_presentation
end VolumePaper.MultiEnd

