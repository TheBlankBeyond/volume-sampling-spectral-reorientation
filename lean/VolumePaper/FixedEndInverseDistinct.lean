import VolumePaper.FixedEndInverseClip
import VolumePaper.FixedEndInverseRidge

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Fill a repeated word to k distinct rows while bounding its tilted
inverse score. The additive dimensional term tends to zero as c tends to one. -/
theorem inverse_distinct_filling {n k r : ℕ} (hk : k≤n) (hn : 0<n)
    (U : RMat n r) (s : ℝ) (hs : 0<s) (B : Square r) (t : Fin n → ℝ)
    (ht : ∀ j,0<t j) (c : ℝ) (hc : 1≤c) (f : Fin k → Fin n)
    (hw : ∀ j,(wordCount f j:ℝ)≤(n:ℝ)*t j) :
    ∃ e : Fin k ↪ Fin n,
      inverseRidge s B ((Real.sqrt (n:ℝ) • U).submatrix e id) ≤
        c*inverseRidge s B (Matrix.submatrix (fun j a => Real.sqrt c/Real.sqrt (t j)*U j a : RMat n r) f id)
        +(c-1)*(r:ℝ)/s := by
  let F := univ.image f
  have card : F.card≤k := card_image_le.trans (by simp)
  obtain ⟨I,hFI,_,hI⟩ := exists_subsuperset_card_eq (subset_univ F) card (by simpa using hk)
  let b : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simpa using hI)).symm
  let e := b.toEmbedding.trans (Function.Embedding.subtype (·∈I))
  refine ⟨e,?_⟩
  let g (j : Fin n) := (wordCount f j:ℝ)*(Real.sqrt c/Real.sqrt (t j))^2
  let h (j : Fin n) := (wordCount e j:ℝ)*(Real.sqrt (n:ℝ))^2
  have cp : 0<c := zero_lt_one.trans_le hc
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hcomp j : c⁻¹*g j≤h j := by
    have eq : c⁻¹*g j=(wordCount f j:ℝ)/t j := by
      simp only [g,div_pow,Real.sq_sqrt cp.le,Real.sq_sqrt (ht j).le]
      field_simp [cp.ne',(ht j).ne']
    rw [eq]
    simp only [h,Real.sq_sqrt hp.le]
    by_cases mem : j∈I
    · have ex : 0<wordCount e j := by
        apply Finset.card_pos.mpr
        exact ⟨b.symm ⟨j,mem⟩,mem_filter.mpr ⟨mem_univ _,by simp [e]⟩⟩
      have hh : 1≤(wordCount e j:ℝ) := by exact_mod_cast ex
      exact ((div_le_iff₀ (ht j)).mpr (hw j)).trans
        (by simpa using mul_le_mul_of_nonneg_right hh hp.le)
    · have empty : wordCount f j=0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a hA
        have ha := (mem_filter.mp hA).2
        exact mem (hFI (mem_image.mpr ⟨a,mem_univ _,ha⟩))
      rw [empty,Nat.cast_zero,zero_div]
      positivity
  have hh := signal_trace_scale (s • (1 : Square r)) (Matrix.PosDef.one.smul hs)
    (U*B) g h (fun j => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) c⁻¹ (inv_pos.mpr cp)
    ((inv_le_one₀ cp).mpr hc) hcomp
  have tr := (inv_mul_le_iff₀ cp).mp hh
  change inverseRidge s B (Matrix.submatrix (fun j a => Real.sqrt (n:ℝ)*U j a : RMat n r) e id)≤_
  rw [inverse_ridge_word _ hs, inverse_ridge_word _ hs]
  change ((k:ℝ)-r)/s+_≤c*(((k:ℝ)-r)/s+_)+(c-1)*r/s
  have extra := div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (Nat.cast_nonneg (α:=ℝ) k)) hs.le
  dsimp only [h,g] at tr
  apply (add_le_add_right tr (((k:ℝ)-r)/s)).trans
  rw [mul_add]
  linarith only [show ((k:ℝ)-r)/s≤c*(((k:ℝ)-r)/s)+(c-1)*r/s by
    apply sub_nonneg.mp
    convert extra using 1 <;> ring]

end
end VolumePaper.FixedEnd

