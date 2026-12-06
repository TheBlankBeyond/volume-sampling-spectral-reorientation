import VolumePaper.FixedEndChartInterior
import VolumePaper.FixedEndChartActiveFit
import VolumePaper.FixedEndChartMinors

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

theorem chart_basis_principal_positive {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (w0 : ∀ i,0≤w i) (O : Square n) (hO : Orthogonal O) (f : Fin k↪Fin n) (D : RMat k n)
    (hard : ∀ i∈chartHard H w,∀ j,chartError O f D i j=0)
    (col : LinearIndependent ℝ (fun j : Fin k => fun i : chartActive H w => O (f j) i.val)) :
    0<chartPrincipal H (matchedPositions f) w O := by
  classical
  let A := chartActive H w
  let T := chartHard H w
  let V := Oᵀ.submatrix id f
  let v (i : Fin n) := V.row i
  let X : Matrix A (Fin k) ℝ := V.submatrix Subtype.val id
  let eT : Fin T.card≃T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let e (i : Fin T.card) := (eT i).val
  let F : RMat T.card k := V.submatrix e id
  let R : RMat T.card n := Oᵀ.submatrix e id
  have fits : F*D=R := by
    ext i j
    have q := hard (e i) (eT i).property j
    change (R i j-(F*D) i j)=0 at q
    exact (sub_eq_zero.mp q).symm
  have ort : R*Rᵀ=1 := by
    ext i j
    have eq := congrArg (fun M : Square n => M (e i) (e j)) (show Oᵀ*O=1 from hO)
    have inj : Function.Injective e := Subtype.val_injective.comp eT.injective
    simpa [R,Matrix.mul_apply,Matrix.one_apply,inj.eq_iff] using eq
  have Rpos := chart_exact_fit_full_row_rank F R D fits ort
  have Lin : LinearIndependent ℝ F.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank,←Matrix.rank_eq_finrank_span_row]
    have rr := Matrix.rank_of_isUnit (F*Fᵀ) Rpos.isUnit
    simpa only [Matrix.rank_self_mul_transpose] using rr.symm
  have TL : LinearIndepOn ℝ v (↑T : Set (Fin n)) := by
    have hf : F.row=(fun i : T => v i.val) ∘ eT := rfl
    rw [hf] at Lin
    exact (linearIndependent_equiv eT).mp Lin
  have ac : T⊆A := chart_hard_active H w
  obtain ⟨B,hBA,hTB,span,lin⟩ := exists_linearIndepOn_extension TL
    (show (↑T : Set (Fin n))⊆↑A from ac)
  let S := B.toFinset
  have hs : (↑S : Set (Fin n))=B := Set.coe_toFinset _
  let W := rows V S
  have rl : LinearIndependent ℝ W.row := by
    change LinearIndepOn ℝ v (↑S : Set (Fin n))
    rw [hs]
    exact lin
  have xl : LinearIndependent ℝ Xᵀ.row := col
  have xr : X.rank=k := by rw [←Matrix.rank_transpose, xl.rank_matrix,Fintype.card_fin]
  have spn : Submodule.span ℝ (Set.range W.row)=Submodule.span ℝ (Set.range X.row) := by
    have ws : Set.range W.row=v '' B := by
      rw [←hs]
      ext x
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    have xs : Set.range X.row=v '' (↑A : Set (Fin n)) := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    rw [ws,xs]
    exact le_antisymm (Submodule.span_mono (Set.image_mono hBA)) (Submodule.span_le.mpr span)
  have card : S.card=k := by
    have h : W.rank=X.rank := by rw [Matrix.rank_eq_finrank_span_row,spn,←Matrix.rank_eq_finrank_span_row]
    rw [xr,rl.rank_matrix] at h
    simpa using h
  have Jcard : (matchedPositions f).card=k := by simp [matchedPositions]
  let J := matchedPositions f
  let U := Oᵀ.submatrix id (fun j : J => j.val)
  have m : U*Uᵀ=V*Vᵀ := by
    let e := chartColumnEquiv f
    have uv : V=U.submatrix id e := rfl
    have tr : Vᵀ=Uᵀ.submatrix e id := by rw [uv,Matrix.transpose_submatrix]
    have a := (submatrix_mul_equiv U Uᵀ (Equiv.refl (Fin n)) e (Equiv.refl (Fin n))).symm
    rw [Equiv.coe_refl,submatrix_id_id] at a
    exact a.trans (congrArg₂ (·*·) uv.symm tr.symm)
  apply ((chart_principal_positive H J w w0 O).2).mpr
  refine ⟨S,mem_powersetCard.mpr ⟨subset_univ _,card.trans Jcard.symm⟩,?_,?_⟩
  · apply prod_pos
    intro i _
    by_cases inH : i∈H
    · by_cases inS : i∈S
      · simp [inH,inS]
      · have nz : w i≠0 := fun zero => inS (by
          have a : i∈B := hTB (mem_filter.mpr ⟨inH,zero⟩)
          rw [←hs] at a
          exact a)
        simp only [inH,if_true,inS,if_false]
        exact lt_of_le_of_ne (w0 i) (Ne.symm nz)
    · by_cases inS : i∈S
      · have b : i∈B := hs ▸ inS
        have a : i∈A := hBA b
        have p : 0<w i := (mem_filter.mp ((mem_union.mp a).resolve_left inH)).2
        simp [inH,inS,p]
      · simp [inH,inS]
  · change 0<VolumePaper.Ridge.minor (U*Uᵀ) S
    rw [m]
    change 0<(gram V S).det
    have nonzero : (gram V S).det≠0 := by
      apply (ProjectorLimit.det_iff_eigs V S).mpr
      intro i hi
      have la := Fintype.card_subtype_lt (p:=fun j : S => (ProjectorLimit.gram_posSemidef V S).1.eigenvalues j ≠ 0)
        (not_ne_iff.mpr hi)
      rw [←(ProjectorLimit.gram_posSemidef V S).1.rank_eq_card_non_zero_eigs] at la
      change (W*Wᵀ).rank < _ at la
      rw [Matrix.rank_self_mul_transpose,rl.rank_matrix] at la
      exact la.false
    exact lt_of_le_of_ne (ProjectorLimit.gram_posSemidef V S).det_nonneg (Ne.symm nonzero)

#print axioms chart_basis_principal_positive
end
end VolumePaper.FixedEnd
