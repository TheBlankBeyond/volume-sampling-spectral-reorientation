import VolumePaper.DiffuseTheorem
import VolumePaper.UniversalEqualization
import VolumePaper.MatchedComplementMean
import VolumePaper.MatchedMeanScale

namespace VolumePaper.FixedMatched
open Finset Matrix Polynomial VolumePaper.Model VolumePaper.MatchedRay
open scoped BigOperators Topology
noncomputable section

/-- All positive roots are excluded by positivity of the matched mean polynomial.
Its logarithmic derivative is at most its degree divided by the contrast parameter. -/
theorem matched_mean_le_rank_div {n q d : ℕ} (hn : q+d=n) (hd : 0<d)
    (e : Fin d ↪ Fin n) {t : ℝ} (ht : 0<t) : y (matchedSpectrum e t) q ≤ (d:ℝ)/t := by
  let Z := meanPolynomial q d
  have hnp : ∀ z ∈ Z.roots, z ≤ 0 := by
    intro z hz
    by_contra! h
    exact (mean_positive (k := q) (d := d) h).ne' (isRoot_of_mem_roots hz)
  have hZdeg : Z.natDegree ≤ d := by
    change (hasseDeriv q (fullPolynomial q d)).natDegree ≤ d
    apply le_trans (natDegree_hasseDeriv_le _ _)
    have hX : (X+1:ℝ[X]).natDegree=1 := by simpa using (natDegree_X_add_C (1:ℝ))
    simp [fullPolynomial,natDegree_mul, show (X+1:ℝ[X])≠0 from X_add_C_ne_zero (1:ℝ),hX]
  have sumBound (s : Multiset ℝ) (h : ∀ z ∈ s, z≤0) :
      (s.map (fun z => 1/(t-z))).sum ≤ (s.card:ℝ)/t := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      have hx := h x (Multiset.mem_cons_self _ _)
      have hi := ih (fun x hx => h _ (Multiset.mem_cons_of_mem hx))
      have hh : 1/(t-x) ≤ 1/t := one_div_le_one_div_of_le ht (by linarith)
      simpa [add_div,add_comm] using add_le_add hh hi
  rw [matched_y_eq hn hd e ht]
  change Z.derivative.eval t / Z.eval t ≤ _
  rw [(matched_mean_splits q d).eval_derivative_div_eval_of_ne_zero (mean_positive ht).ne']
  exact (sumBound Z.roots hnp).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast Z.card_roots'.trans hZdeg) ht.le)

private theorem constant_frame {n d : ℕ} (hd : 0<d) (e : Fin d ↪ Fin n) :
    ∃ U : RMat n d, Parseval U ∧ ∀ i, (U*Uᵀ) i i = (d:ℝ)/n := by
  let p := fun i : Fin n => if i ∈ matchedPositions e then (1:ℝ) else 0
  have hdn : d≤n := by simpa using Fintype.card_le_of_injective _ e.injective
  have hn : 0 < n := hd.trans_le hdn
  have hsum : (∑ i, p i) = n*((d:ℝ)/n) := by
    have hs : (matchedPositions e).card = d := by simp [matchedPositions]
    simp [p,hs]
    field_simp
  obtain ⟨O,ho,hδ⟩ := orientation_constant_diagonal p _ hsum
  let U := O.submatrix id e
  refine ⟨U,compressed_orthogonal_parseval e O ho,?_⟩
  intro i
  rw [← hδ i,VolumePaper.PairTail.pairtail_orient_entry]
  change (∑ j : Fin d, O i (e j)*O i (e j)) = _
  simp only [p,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← Finset.sum_filter]
  rw [filter_mem_eq_inter,univ_inter,matchedPositions,Finset.sum_map]

private theorem cost_constant_frame {n d : ℕ} (hd : 0<d) (U : RMat n d)
    (hu : ∀ i, (U*Uᵀ) i i=(d:ℝ)/n) (J : Finset (Fin n)) (hJ : J.card=d) {t : ℝ} (ht : 0<t) :
    (d:ℝ)/(t+(d:ℝ)/n) ≤ ridgeCost U J t := by
  let A := gram U J
  let hA := VolumePaper.ProjectorLimit.gram_posSemidef U J
  let w := hA.1.eigenvalues
  have htr : A.trace=(d:ℝ)*((d:ℝ)/n) := by
    change (∑ i : J, (gram U J) i i) = _
    have eq i : (gram U J) i i = (U*Uᵀ) i.val i.val := rfl
    simp [eq,hu,hJ]
  have hev : ∑ i, w i = (d:ℝ)*((d:ℝ)/n) := (hA.1.trace_eq_sum_eigenvalues).symm.trans htr
  have hpos (i : J) : 0 < t+w i := add_pos_of_pos_of_nonneg ht (hA.eigenvalues_nonneg i)
  have H := sq_sum_div_le_sum_sq_div (univ : Finset J) (fun _ => (1:ℝ)) (g := fun i => t+w i)
    (fun i _ => hpos i)
  simp only [one_pow,one_div,sum_add_distrib,sum_const,card_univ,Fintype.card_coe,hJ,nsmul_eq_mul,
    mul_one,hev] at H
  change _ ≤ VolumePaper.ProjectorLimit.ridgeCost U J t
  rw [VolumePaper.ProjectorLimit.ridgeCost_eq U J ht]
  convert H using 1
  have hdp : (d:ℝ)≠0 := by exact_mod_cast hd.ne'
  rw [← mul_add]
  field_simp

theorem matched_ridge_large_lower {n q d : ℕ} (hn : q+d=n) (hd : 0<d) (e : Fin d ↪ Fin n)
    {t : ℝ} (ht : 0<t) : (d:ℝ)/(t+(d:ℝ)/n) ≤ ridgeMaximum n d t := by
  obtain ⟨U,hU,hu⟩ := constant_frame hd e
  have hbd : BddAbove {r | ∃ V : RMat n d, Parseval V ∧ r = ridgeMinimum V t} := by
    refine ⟨(d:ℝ)*((n:ℝ)-d+1),?_⟩
    rintro _ ⟨V,hV,rfl⟩
    apply le_trans _ (VolumePaper.Ridge.basisCost_upper V hV hd (by omega))
    simpa [ridgeMinimum,VolumePaper.ProjectorLimit.ridgeMinimum,VolumePaper.ProjectorLimit.costSet,
      ridgeCost,VolumePaper.ProjectorLimit.ridgeCost] using
      VolumePaper.ProjectorLimit.ridgeMinimum_le (VolumePaper.ProjectorLimit.parseval_hasBasis V hV) ht
  apply le_trans (b := ridgeMinimum U t) _ (le_csSup hbd ⟨U,hU,rfl⟩)
  obtain ⟨I,hi,_⟩ := VolumePaper.ProjectorLimit.parseval_hasBasis U hU
  apply le_csInf
  · exact ⟨_,I,hi,rfl⟩
  · rintro _ ⟨J,hJ,rfl⟩
    exact cost_constant_frame hd U hu J hJ ht

/-- Fixed-count omission and selection games both satisfy this finite bound. -/
theorem matched_large_contrast {n q d : ℕ} (hn : q+d=n) (hd : 0<d) (hq : d≤q)
    (e : Fin d ↪ Fin n) {t : ℝ} (ht : 0<t) :
    let L := t/(t+(d:ℝ)/n)
    L ≤ rho (matchedSpectrum e t) q ∧ L ≤ rho (complementSpectrum e t) d := by
  let L := t/(t+(d:ℝ)/n)
  have hL : 0≤L := by dsimp [L]; positivity
  have hL1 : L≤1 := (div_le_one (add_pos_of_pos_of_nonneg ht (by positivity))).mpr (le_add_of_nonneg_right (by positivity))
  have hg := matched_ridge_large_lower hn hd e ht
  have hym := matched_mean_le_rank_div hn hd e ht
  have hpM i : 0<matchedSpectrum e t i := by unfold matchedSpectrum; split <;> positivity
  have hpC i : 0<complementSpectrum e t i := by unfold complementSpectrum; split <;> positivity
  have yM := VolumePaper.Diffuse.y_pos (by omega : q<n) _ hpM
  have yC := VolumePaper.Diffuse.y_pos (by omega : d<n) _ hpC
  have om : L*y (matchedSpectrum e t) q ≤ ridgeMaximum n d t := by
    apply le_trans (mul_le_mul_of_nonneg_left hym hL)
    convert hg using 1
    dsimp [L]
    field_simp
  refine ⟨(le_div_iff₀ yM).mpr (by rwa [matched_numerator e hn ht]),?_⟩
  apply (le_div_iff₀ yC).mpr
  rw [VolumePaper.MatchedRay.matched_complement_y (by omega : d+q=n) hd hq e ht,
    complement_numerator_general hd e (by omega) ht, mul_add]
  have hnR : (n:ℝ)=q+d := by exact_mod_cast hn.symm
  rw [show (n:ℝ)-2*d=q-d by rw [hnR]; ring]
  apply add_le_add _ om
  have shift : 0 ≤ ((q:ℝ)-d)/(1+t) := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hq)) (by linarith)
  simpa using mul_le_mul_of_nonneg_right hL1 shift

/-- For fixed d, any path with n*t tending to infinity gives ratio one
on both the d-omission and d-selection sides, even with changing embeddings. -/
theorem matched_large_contrast_limit {ι : Type*} {l : Filter ι} {d : ℕ} (hd : 0<d)
    (n q : ι → ℕ) (hn : ∀ i, q i+d=n i) (hq : ∀ i, d≤q i)
    (e : (i : ι) → Fin d ↪ Fin (n i)) (t : ι → ℝ) (ht : ∀ i, 0<t i)
    (hbig : Filter.Tendsto (fun i => (n i:ℝ)*t i) l Filter.atTop) :
    Filter.Tendsto (fun i => rho (matchedSpectrum (e i) (t i)) (q i)) l (𝓝 1) ∧
    Filter.Tendsto (fun i => rho (complementSpectrum (e i) (t i)) d) l (𝓝 1) := by
  have hsmall : Filter.Tendsto (fun i => (d:ℝ)/((n i:ℝ)*t i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hbig
  have hlow : Filter.Tendsto (fun i => t i/(t i+(d:ℝ)/n i)) l (𝓝 1) := by
    have H := ((tendsto_const_nhds (x := (1:ℝ))).add hsmall).inv₀ (by norm_num)
    simp only [add_zero,inv_one] at H
    apply H.congr
    intro i
    have hni : 0<(n i:ℝ) := by exact_mod_cast (show 0<n i by have := hn i; omega)
    have ht' := ht i
    field_simp
  have bounds i := matched_large_contrast (hn i) hd (hq i) (e i) (ht i)
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun i => (bounds i).1)
    intro i
    have hp j : 0<matchedSpectrum (e i) (t i) j := by unfold matchedSpectrum; have := ht i; split <;> positivity
    have hqn : q i<n i := by have := hn i; omega
    exact (div_le_one (VolumePaper.Diffuse.y_pos hqn _ hp)).mpr (VolumePaper.Diffuse.x_le_volume_mean hqn _ hp)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun i => (bounds i).2)
    intro i
    have hp j : 0<complementSpectrum (e i) (t i) j := by unfold complementSpectrum; have := ht i; split <;> positivity
    have hdn : d<n i := by have := hn i; have := hq i; omega
    exact (div_le_one (VolumePaper.Diffuse.y_pos hdn _ hp)).mpr (VolumePaper.Diffuse.x_le_volume_mean hdn _ hp)

#print axioms matched_large_contrast
#print axioms matched_large_contrast_limit
end
end VolumePaper.FixedMatched
