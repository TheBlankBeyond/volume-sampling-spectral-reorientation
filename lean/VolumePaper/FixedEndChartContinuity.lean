import VolumePaper.FixedEndChartScorePenalty
import VolumePaper.FixedEndChartMax

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set VolumePaper.Model
open scoped Topology
noncomputable section

theorem chart_fixed_score_lower_semicontinuous {n k : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (Hk : H.card≤k) (kn : k≤n) (O : Square n) (hO : Orthogonal O) :
    LowerSemicontinuous (fun z : closedChart H p => chartFixedScore (k:=k) H z.val O) := by
  classical
  intro z b hb
  let w := z.val
  let F (q : closedChart H p) := chartFixedScore (k:=k) H q.val O
  have nonneg (q : closedChart H p) : 0≤F q := by
    apply le_csInf (chart_costs_nonempty H q.val O hO Hk kn)
    rintro _ ⟨I,D,_,rfl⟩
    apply sum_nonneg
    intro i _
    have wp : 0≤chartSpectrum H q.val i := by
      unfold chartSpectrum
      split <;> first | exact q.property.1.1 i | exact inv_nonneg.mpr (q.property.1.1 i)
    exact mul_nonneg wp (sum_nonneg (fun j _ => sq_nonneg _))
  by_cases bneg : b<0
  · exact Eventually.of_forall (fun q => bneg.trans_le (nonneg q))
  let L : ℝ := (b+F z)/2
  have b0 : 0≤b := le_of_not_gt bneg
  have Lp : 0<L := by dsimp [L]; linarith only [hb,b0]
  have bL : b<L := by dsimp [L]; linarith only [hb]
  have LF : L<F z := by dsimp [L]; linarith only [hb]
  have blo : b/L<1 := (div_lt_iff₀ Lp).mpr (by simpa using bL)
  obtain ⟨α,αl,αu⟩ := exists_between blo
  have αp : 0<α := (div_nonneg b0 Lp.le).trans_lt αl
  have αt : b<α*L := (div_lt_iff₀ Lp).mp αl
  obtain ⟨M,hold⟩ := chart_score_finite_penalty H w O (fun i => z.property.1.1 i) L LF
  let G := chartHard H w
  let p₀ (i : Fin n) : ℝ := if i∈G then (M:ℝ)+1 else chartSpectrum H w i
  have aw (i : Fin n) : ∀ᶠ q : closedChart H p in 𝓝 z,
      (i∈G ∧ q.val i=0) ∨ α*p₀ i≤chartSpectrum H q.val i := by
    have h : Continuous (fun q : closedChart H p => q.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    by_cases g : i∈G
    · have hw0 : w i=0 := (mem_filter.mp g).2
      have inH : i∈H := (mem_filter.mp g).1
      have mp : 0<α*((M:ℝ)+1) := by positivity
      have ea := h.continuousAt.eventually_lt_const (show w i<(α*((M:ℝ)+1))⁻¹ from hw0 ▸ inv_pos.mpr mp)
      filter_upwards [ea] with t ht
      by_cases ez : t.val i=0
      · exact Or.inl ⟨g,ez⟩
      · have vp : 0<t.val i := lt_of_le_of_ne (t.property.1.1 i) (Ne.symm ez)
        right
        simp only [p₀,if_pos g,chartSpectrum,if_pos inH]
        exact (lt_inv_comm₀ vp mp).mp ht |>.le
    · by_cases ev : 0<chartSpectrum H w i
      · have cm : ContinuousAt (fun q : closedChart H p => chartSpectrum H q.val i) z := by
          by_cases hi : i∈H
          · have nz : w i≠0 := fun e => g (mem_filter.mpr ⟨hi,e⟩)
            simpa only [chartSpectrum,if_pos hi] using h.continuousAt.inv₀ nz
          · simpa only [chartSpectrum,if_neg hi] using h.continuousAt
        have lt : α*p₀ i<chartSpectrum H w i := by
          simp only [p₀,if_neg g]
          simpa using (mul_lt_mul_of_pos_right αu ev)
        exact (cm.tendsto.eventually_const_lt lt).mono (fun _ h => Or.inr h.le)
      · have dz : chartSpectrum H w i=0 := by
          apply le_antisymm (le_of_not_gt ev)
          by_cases hi : i∈H
          · simpa only [chartSpectrum,if_pos hi] using inv_nonneg.mpr (z.property.1.1 i)
          · simpa only [chartSpectrum,if_neg hi] using z.property.1.1 i
        apply Eventually.of_forall
        intro q
        right
        simp only [p₀,if_neg g,dz,mul_zero]
        by_cases hi : i∈H
        · simpa only [chartSpectrum,if_pos hi] using inv_nonneg.mpr (q.property.1.1 i)
        · simpa only [chartSpectrum,if_neg hi] using q.property.1.1 i
  filter_upwards [Filter.eventually_all.mpr aw] with q hq
  have floors (I : Fin k↪Fin n) (D : RMat k n)
      (fit : ∀ i∈chartHard H q.val,∀ j,chartError O I D i j=0) :
      α*L≤chartLoss H q.val O I D := by
    have terms (i : Fin n) :
        α*(p₀ i*chartRowError O I D i)≤chartSpectrum H q.val i*chartRowError O I D i := by
      have p := chart_row_error_nonneg O I D i
      rcases hq i with ⟨hi,hzero⟩|h
      · have qq : i∈chartHard H q.val := mem_filter.mpr ⟨(mem_filter.mp hi).1,hzero⟩
        have zz : chartRowError O I D i=0 := by simp [chartRowError,fit i qq]
        rw [zz,mul_zero,mul_zero,mul_zero]
      · rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right h p
    have eq : (∑ i,p₀ i*chartRowError O I D i)=
        ((M:ℝ)+1)*chartHardError H w O I D+chartLoss H w O I D := by
      have h : (∑ i∈G,p₀ i*chartRowError O I D i)=((M:ℝ)+1)*chartHardError H w O I D := by
        unfold chartHardError
        rw [mul_sum]
        exact sum_congr rfl (fun i hm => by
          have ha : i∈G := hm
          simp only [p₀,if_pos ha])
      have hb : (∑ i∈Gᶜ,p₀ i*chartRowError O I D i)=chartLoss H w O I D := by
        change _=∑ i,chartSpectrum H w i*chartRowError O I D i
        rw [←sum_add_sum_compl G (fun i => chartSpectrum H w i*chartRowError O I D i)]
        have zz : (∑ i∈G,chartSpectrum H w i*chartRowError O I D i)=0 := by
          apply sum_eq_zero
          intro i hi
          have hh := mem_filter.mp hi
          simp [chartSpectrum,hh.1,hh.2]
        rw [zz,zero_add]
        exact sum_congr rfl (fun i hm => by simp only [p₀,if_neg (mem_compl.mp hm)])
      rw [←sum_add_sum_compl G,h,hb]
    have comp : α*(∑ i,p₀ i*chartRowError O I D i)≤chartLoss H q.val O I D := by
      rw [mul_sum]
      exact sum_le_sum (fun i _ => terms i)
    rw [eq] at comp
    exact (mul_le_mul_of_nonneg_left (hold I D).le αp.le).trans comp
  have lower : α*L ≤ F q := by
    apply le_csInf (chart_costs_nonempty H q.val O hO Hk kn)
    rintro _ ⟨I,D,fit,rfl⟩
    exact floors I D fit
  exact αt.trans_le lower

/-- The actual constrained physical maximin on every singular spectral
face is a continuous function, with a maximizing real orientation at
every point of the closed chart. -/
theorem chart_active_optimum_continuous {n k : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (Hk : H.card≤k) (kn : k≤n) :
    let Y := {O : Square n | Orthogonal O}
    let F (q : closedChart H p) (O : Y) := chartFixedScore (k:=k) H q.val O.val
    (∀ q,∃ O : Y, sSup (Set.range (F q))=F q O) ∧
    Continuous (fun q => sSup (Set.range (F q))) := by
  let Y := {O : Square n | Orthogonal O}
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp (ProjectorLimit.compact_parseval n n)
  letI : Nonempty Y := ⟨⟨1,by change (1 : Square n)ᵀ*1=1; simp⟩⟩
  exact chart_compact_maximum_continuous _
    (chart_fixed_score_upper_semicontinuous H p Hk kn)
    (fun O => chart_fixed_score_lower_semicontinuous H p Hk kn O.val O.property)

#print axioms chart_fixed_score_lower_semicontinuous
#print axioms chart_active_optimum_continuous
end
end VolumePaper.FixedEnd
