import VolumePaper.FixedMeanBounds
import VolumePaper.RidgeSquareEstimate
import VolumePaper.DesignBasis

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay Matrix Finset Set
open scoped BigOperators

private theorem ridge_block_lower {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card=d) {t : ℝ} (ht : 0<t) :
    basisCost U/(1+t*basisCost U) ≤ ridgeCost U J t := by
  let b := basisCost U
  have hb : 0≤b := VolumePaper.Ridge.basisCost_nonneg U
  let y (i : J) := (ProjectorLimit.gram_posSemidef U J).1.eigenvalues i
  let W (i : J) := (t+y i)⁻¹
  have hy (i) : 0≤y i := (ProjectorLimit.gram_posSemidef U J).eigenvalues_nonneg i
  have he : ridgeCost U J t = ∑ i, W i := ProjectorLimit.ridgeCost_eq U J ht
  by_cases h : (gram U J).det=0
  · have hn : ¬ ∀ i, y i≠0 := by
      intro hall
      exact (ProjectorLimit.det_iff_eigs U J).mpr hall h
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have H := single_le_sum (f := W) (fun j _ =>
      inv_nonneg.mpr (add_nonneg ht.le (hy j))) (mem_univ i)
    have hi' : W i=t⁻¹ := by simp [W,hi]
    rw [hi'] at H
    have hb' : b/(1+t*b) ≤ t⁻¹ := by
      apply (div_le_iff₀ (show 0<1+t*b by positivity)).2
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ ht).2
      nlinarith
    rw [he]
    exact hb'.trans H
  · let X (i : J) := (y i)⁻¹
    let S := ∑ i, X i
    have hx (i) : 0≤X i := inv_nonneg.mpr (hy i)
    have hS : 0≤S := sum_nonneg (fun i _ => hx i)
    have hv (i) : y i ≠ 0 := (ProjectorLimit.det_iff_eigs U J).mp h i
    have hbS : b≤S := by
      have H := VolumePaper.Design.basisCost_le_of_basis U J hJ h
      rw [ProjectorLimit.inverseTrace_eq U J h] at H
      exact H
    have H (i : J) : X i/(1+t*S) ≤ W i := by
      have hXS := single_le_sum (f := X) (fun j _ => hx j) (mem_univ i)
      have hh : X i/(1+t*X i) = W i := by
        dsimp only [X,W]
        have hz : 0<t+y i := add_pos_of_pos_of_nonneg ht (hy i)
        have hh : 0<1+t*(y i)⁻¹ := add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg ht.le (inv_nonneg.mpr (hy i)))
        rw [add_comm t (y i)]
        field_simp [(hv i),hz.ne',hh.ne', (add_pos_of_nonneg_of_pos (hy i) ht).ne']
      rw [←hh]
      exact div_le_div_of_nonneg_left (hx i)
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hx i)))
        (by linarith only [mul_le_mul_of_nonneg_left hXS ht.le])
    have K : S/(1+t*S) ≤ ∑ i, W i := by
      dsimp only [S] at *
      rw [sum_div]
      exact sum_le_sum fun i _ => H i
    rw [he]
    exact (positive_fraction_monotone hb hbS ht.le).trans K

theorem ridgeMaximum_near_zero {n d : ℕ} (hn : d≤n) {t : ℝ} (ht : 0<t) :
    B n d/(1+t*B n d) ≤ ridgeMaximum n d t ∧ ridgeMaximum n d t≤B n d := by
  let b := B n d
  let H := ridgeMaximum n d t
  let costs := {r | ∃ U : RMat n d, Parseval U ∧ r=ridgeMinimum U t}
  have Hmin (U : RMat n d) : ridgeMinimum U t = ProjectorLimit.ridgeMinimum U t := by
    unfold ridgeMinimum ProjectorLimit.ridgeMinimum ProjectorLimit.costSet
    congr 1
    ext r
    simp [ridgeCost, ProjectorLimit.ridgeCost]
  have hne : costs.Nonempty := by
    obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval hn
    exact ⟨_,U,hU,rfl⟩
  have hub : ∀ r ∈ costs, r≤b := by
    rintro _ ⟨U,hU,rfl⟩
    rw [Hmin]
    exact (ProjectorLimit.ridgeMinimum_le (ProjectorLimit.parseval_hasBasis U hU) ht).trans
      (le_csSup (ProjectorLimit.basisCost_bddAbove n d) ⟨U,hU,rfl⟩)
  have hH : H≤b := csSup_le hne hub
  have hlow (U : RMat n d) (hU : Parseval U) : basisCost U/(1+t*basisCost U) ≤ H := by
    have hm : basisCost U/(1+t*basisCost U) ≤ ridgeMinimum U t := by
      unfold ridgeMinimum
      apply le_csInf
      · obtain ⟨J,hJ,_⟩ := ProjectorLimit.parseval_hasBasis U hU
        exact ⟨_,J,hJ,rfl⟩
      · rintro _ ⟨J,hJ,rfl⟩
        exact ridge_block_lower U J hJ ht
    exact hm.trans (le_csSup ⟨b,hub⟩ (show ridgeMinimum U t ∈ costs from ⟨U,hU,rfl⟩))
  have hb : 0≤b := by
    unfold b B
    exact Real.sSup_nonneg (by rintro _ ⟨U,_,rfl⟩; exact VolumePaper.Ridge.basisCost_nonneg U)
  refine ⟨?_, hH⟩
  change b/(1+t*b)≤H
  by_cases h : t*H≥1
  · apply (div_le_iff₀ (show 0<1+t*b by positivity)).2
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr h),
      (show 0≤H from nonneg_of_mul_nonneg_right (zero_le_one.trans h) ht)]
  · have hp : 0 < 1-t*H := by linarith
    have K : b ≤ H/(1-t*H) := by
      unfold b B
      apply csSup_le
      · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval hn
        exact ⟨_,U,hU,rfl⟩
      · rintro _ ⟨U,hU,rfl⟩
        have hU' := VolumePaper.Ridge.basisCost_nonneg U
        have hl := (div_le_iff₀ (show 0<1+t*basisCost U by positivity)).1 (hlow U hU)
        exact (le_div_iff₀ hp).2 (by nlinarith only [hl])
    have hf := (le_div_iff₀ hp).1 K
    exact (div_le_iff₀ (show 0<1+t*b by positivity)).2 (by nlinarith only [hf])

end VolumePaper.Design
