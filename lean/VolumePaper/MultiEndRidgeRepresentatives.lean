import VolumePaper.MultiEndRidgeNullity
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Select one actual representative of each row type. Duplicate
directions have been charged exactly at the inverse ridge price. -/
theorem representative_ridge_budget {ι : Type*} [Fintype ι] [DecidableEq ι] {N t : ℕ}
    (f : ι → Fin N) (U : RMat N t) {d w B : ℝ} (dp : 0<d) (wp : 0<w)
    (budget : (d • (1 : Matrix ι ι ℝ)+w • ((U.submatrix f id)*(U.submatrix f id)ᵀ))⁻¹.trace≤B) :
    ∃s : ℕ,s≤Fintype.card ι ∧ ((Fintype.card ι:ℝ)-s)≤d*B ∧ ∃g : Fin s ↪ Fin N,
      (d • (1 : Square s)+w • ((U.submatrix g id)*(U.submatrix g id)ᵀ))⁻¹.trace≤B := by
  classical
  let J := univ.image f
  let R := U.submatrix f id
  let G := w • (R*Rᵀ)
  let A := d • (1 : Matrix ι ι ℝ)+G
  have gp : G.PosSemidef := (posSemidef_self_mul_conjTranspose R).smul wp.le
  have ap : A.PosDef := (Matrix.PosDef.one.smul dp).add_posSemidef gp
  have rk : G.rank≤J.card := repeated_row_gram_rank f U w
  have ratio := (nullity_resolvent gp dp).trans budget
  have price := (div_le_iff₀ dp).mp ratio
  have deficiency : (Fintype.card ι:ℝ)-J.card≤d*B := by
    have rr : (G.rank:ℝ)≤J.card := by exact_mod_cast rk
    linarith
  have size : J.card≤Fintype.card ι := by
    apply (Finset.card_image_le).trans
    rw [card_univ]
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
  refine ⟨J.card,size,deficiency,g,?_⟩
  have bound := inverse_trace_on_subset A ap e
  have eq : A.submatrix e e=d • (1 : Square J.card)+w • ((U.submatrix g id)*(U.submatrix g id)ᵀ) := by
    ext i j
    simp only [A,G,R,submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      e.injective.eq_iff,Matrix.mul_apply,Matrix.transpose_apply,id_eq]
    simp only [show ∀i,f (e i)=g i from hz]
  rw [eq] at bound
  exact bound.trans budget

#print axioms representative_ridge_budget
end VolumePaper.MultiEnd
