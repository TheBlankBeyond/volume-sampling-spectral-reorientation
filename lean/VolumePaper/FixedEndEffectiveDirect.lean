import VolumePaper.FixedEndInverseVirtualUpper
import VolumePaper.FixedEndInverseVirtualLower

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

def directRidge {r k : ℕ} (D : Square r) (X : RMat k r) : ℝ := (D+Xᵀ*X)⁻¹.trace

theorem direct_ridge_bounds {r k : ℕ} (D : Square r) (pd : D.PosDef) (X : RMat k r) :
    0≤directRidge D X ∧ directRidge D X≤D⁻¹.trace := by
  have gp := Matrix.posSemidef_conjTranspose_mul_self X
  have qp : (D+Xᵀ*X).PosDef := pd.add_posSemidef gp
  exact ⟨qp.inv.posSemidef.trace_nonneg,PairEnd.trace_inv_antitone _ _ qp pd (by simpa using gp)⟩

theorem direct_positive_game_real {r k : ℕ} (D : Square r) (pd : D.PosDef) :
    ((extendedDesign k D).toReal:EReal)=extendedDesign k D := by
  apply extended_design_real_of_bound (C := D⁻¹.trace)
  apply sSup_le
  rintro z ⟨m,p,W,iso,rfl⟩
  have hm : 0<m := by
    by_contra h
    have eq : m=0 := by omega
    subst m
    have q := iso.mass
    simp at q
  let f := fun _ : Fin k => (⟨0,hm⟩ : Fin m)
  let X := W.submatrix f id
  have qp : (D+Xᵀ*X).PosDef := pd.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)
  apply (iInf_le _ f).trans
  change (if (D+Xᵀ*X).PosDef then ((D+Xᵀ*X)⁻¹.trace:EReal) else ⊤)≤_
  rw [if_pos qp,EReal.coe_le_coe_iff]
  exact (direct_ridge_bounds D pd X).2

theorem direct_ridge_continuous {r k : ℕ} (D : Square r) (pd : D.PosDef) :
    Continuous (directRidge (k:=k) D) := by
  let M := fun X : RMat k r => D+Xᵀ*X
  have hc : Continuous M := by unfold M; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro X
  have hM : (M X).PosDef := pd.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)
  apply continuous_id.matrix_trace.continuousAt.comp
  apply ContinuousAt.comp (g := fun Z : Square r => Z⁻¹) _ hc.continuousAt
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hM.det_pos.ne'

private theorem scaled_gram {n r k : ℕ} (U : RMat n r) (d : Fin n → ℝ) (f : Fin k → Fin n) :
    let X := Matrix.submatrix (fun j a => d j*U j a : RMat n r) f id
    Xᵀ*X=Uᵀ*diagonal (fun j => (wordCount f j:ℝ)*(d j)^2)*U := by
  dsimp only
  rw [word_count_gram]
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  apply sum_congr rfl
  intro j _
  ring

private theorem direct_distinct_filling {n k r : ℕ} (hk : k≤n) (hn : 0<n)
    (U : RMat n r) (D : Square r) (pd : D.PosDef) (t : Fin n → ℝ)
    (ht : ∀ j,0<t j) (c : ℝ) (hc : 1≤c) (f : Fin k → Fin n)
    (hw : ∀ j,(wordCount f j:ℝ)≤(n:ℝ)*t j) :
    ∃ e : Fin k ↪ Fin n,
      directRidge D ((Real.sqrt (n:ℝ) • U).submatrix e id) ≤
        c*directRidge D (Matrix.submatrix (fun j a => Real.sqrt c/Real.sqrt (t j)*U j a : RMat n r) f id) := by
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
  have hh := signal_trace_scale D pd U g h (fun j => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    c⁻¹ (inv_pos.mpr cp) ((inv_le_one₀ cp).mpr hc) hcomp
  have tr := (inv_mul_le_iff₀ cp).mp hh
  change directRidge D (Matrix.submatrix (fun j a => Real.sqrt (n:ℝ)*U j a : RMat n r) e id)≤_
  unfold directRidge
  rw [scaled_gram,scaled_gram]
  exact tr

theorem direct_virtual_upper {r k : ℕ} (n : ℕ → ℕ) (hn : ∀ i,0<n i)
    (hk : ∀ i,k≤n i) (hgrows : Tendsto n atTop atTop)
    (U : ∀ i,RMat (n i) r) (hU : ∀ i,Parseval (U i))
    (D : Square r) (pd : D.PosDef) (C : ℝ) (hC : (extendedDesign k D).toReal<C) :
    ∀ᶠ i in atTop, ∃ e : Fin k ↪ Fin (n i),
      directRidge D ((Real.sqrt (n i:ℝ) • U i).submatrix e id)<C := by
  obtain ⟨H,hG,hH⟩ := exists_between hC
  let loss (t : ℝ) := (1+(r:ℝ)*t)*H
  have hcont : Continuous loss := by unfold loss; fun_prop
  have hlim : ∀ᶠ t in 𝓝 (0:ℝ),loss t<C := hcont.continuousAt.tendsto.eventually_lt_const
    (by simpa [loss] using hH)
  obtain ⟨ε,he,hsmall⟩ := ((hlim.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ)∈𝓝[>] (0:ℝ))).exists
  have hp : 0<ε := hsmall
  let c := 1+(r:ℝ)*ε
  have hc : 1≤c := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)
  let t (i : ℕ) (j : Fin (n i)) := ((n i):ℝ)⁻¹+ε*∑ a,(U i j a)^2
  have ht (i j) : 0<t i j := add_pos_of_pos_of_nonneg (inv_pos.mpr (by exact_mod_cast hn i))
    (mul_nonneg hp.le (sum_nonneg (fun a _ => sq_nonneg _)))
  have real := direct_positive_game_real (k:=k) D pd
  have game : extendedDesign k D<(H:EReal) := by rw [←real,EReal.coe_lt_coe_iff]; exact hG
  have good := clipped_inverse_words n hn hgrows U hU ε hp (directRidge D)
    (direct_ridge_continuous D pd) H (fun _ w W iso => by
      obtain ⟨f,_,ll⟩ := extended_design_word D w W iso H game
      exact ⟨f,ll⟩)
  filter_upwards [good] with i hi
  obtain ⟨f,hf,hcost⟩ := hi
  obtain ⟨e,eb⟩ := direct_distinct_filling (hk i) (hn i) (U i) D pd (t i) (ht i) c hc f hf
  exact ⟨e,eb.trans_lt ((mul_lt_mul_of_pos_left hcost (zero_lt_one.trans_le hc)).trans he)⟩

theorem direct_virtual_uniform_upper {r k : ℕ} (n : ℕ → ℕ) (hn : ∀ i,0<n i)
    (hk : ∀ i,k≤n i) (hgrows : Tendsto n atTop atTop)
    (D : Square r) (pd : D.PosDef) (C : ℝ) (hC : (extendedDesign k D).toReal<C) :
    ∀ᶠ i in atTop, ∀ U : RMat (n i) r,Parseval U → ∃ e : Fin k ↪ Fin (n i),
      directRidge D ((Real.sqrt (n i:ℝ) • U).submatrix e id)<C := by
  by_contra bad
  obtain ⟨σ,hσ,fail⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp bad)
  have pick i : ∃ U : RMat (n (σ i)) r,Parseval U ∧
      ∀ e : Fin k ↪ Fin (n (σ i)), C≤directRidge D ((Real.sqrt (n (σ i):ℝ) • U).submatrix e id) := by
    have z := fail i
    push_neg at z
    exact z
  choose U hU lose using pick
  obtain ⟨i,e,hi⟩ := (direct_virtual_upper (n ∘ σ) (fun i => hn _) (fun i => hk _)
    (hgrows.comp hσ.tendsto_atTop) U hU D pd C hC).exists
  exact (lose i e).not_gt hi

end
end VolumePaper.FixedEnd

