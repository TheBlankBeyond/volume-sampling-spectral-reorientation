import VolumePaper.MultiEndRepeatedCovariance

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model

/-- Select one physical representative of each label after charging
duplicates to the weak diagonal price. The representative inverse is
controlled whenever the weak principal covariance admits the same cap. -/
theorem representative_covariance_budget {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (f : ι→Fin N) (G : Square N) (gp : G.PosSemidef) (W : Matrix ι ι ℝ) (wp : W.PosSemidef)
    (ap : (G.submatrix f f+W).PosDef) {D₀ : ℝ} (dp : 0<D₀) (wd : ∀i,W i i≤D₀)
    (cap : ∀{s : ℕ} (e : Fin s ↪ ι),Function.Injective (f ∘ e) →
      (D₀ • (1 : Square s)-W.submatrix e e).PosSemidef) :
    ∃s : ℕ,s≤Fintype.card ι ∧ (Fintype.card ι:ℝ)-s≤2*D₀*(G.submatrix f f+W)⁻¹.trace ∧
      ∃g : Fin s ↪ Fin N, ∀D : ℝ,D₀≤D →
        (D • (1 : Square s)+G.submatrix g g)⁻¹.trace≤(G.submatrix f f+W)⁻¹.trace := by
  classical
  let J := (univ : Finset ι).image f
  let A := G.submatrix f f+W
  have debit : (Fintype.card ι:ℝ)-J.card≤2*D₀*A⁻¹.trace :=
    duplicate_covariance_debit f A (G.submatrix f f) W ap wp rfl dp wd
      (fun i j eq k=>by simp [Matrix.submatrix_apply,eq])
  have size : J.card≤Fintype.card ι :=
    (Finset.card_image_le).trans_eq card_univ
  have has (i : Fin J.card) : ∃z : ι,f z=(J.equivFin.symm i).val := by
    obtain ⟨z,_,hz⟩ := mem_image.mp (J.equivFin.symm i).property
    exact ⟨z,hz⟩
  choose z hz using has
  let e : Fin J.card ↪ ι := ⟨z,by
    intro i j h
    apply J.equivFin.symm.injective
    apply Subtype.ext
    rw [←hz i,←hz j,h]⟩
  let g := J.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype (fun j => j∈J))
  have eq : ∀i,f (e i)=g i := hz
  have fe : Function.Injective (f ∘ e) := by
    intro i j h
    apply g.injective
    simpa only [Function.comp_apply,eq] using h
  refine ⟨J.card,size,debit,g,?_⟩
  intro D d
  have Dp := dp.trans_le d
  have A₀ : (A.submatrix e e).PosDef := ap.submatrix e.injective
  have G₀ : (G.submatrix g g).PosSemidef := gp.submatrix _
  have H : (D • (1 : Square J.card)+G.submatrix g g).PosDef :=
    (Matrix.PosDef.one.smul Dp).add_posSemidef G₀
  have Ae : A.submatrix e e=G.submatrix g g+W.submatrix e e := by
    ext i j
    simp [A,Matrix.submatrix_apply,eq]
  have hcap : (D • (1 : Square J.card)+G.submatrix g g-A.submatrix e e).PosSemidef := by
    rw [Ae]
    have f := ((Matrix.PosSemidef.one (n:=Fin J.card)).smul (sub_nonneg.mpr d)).add (cap e fe)
    rw [sub_smul] at f
    convert f using 1 <;> abel
  have cmp := (inverse_difference_psd A₀ H hcap).trace_nonneg
  rw [Matrix.trace_sub] at cmp
  exact (sub_nonneg.mp cmp).trans (inverse_trace_on_subset A ap e)

#print axioms representative_covariance_budget
end VolumePaper.MultiEnd
