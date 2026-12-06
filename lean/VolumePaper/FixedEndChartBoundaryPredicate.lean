import VolumePaper.FixedEndChartExtension
import VolumePaper.FixedEndChartActiveMinor
import VolumePaper.FixedEndChartClosedPredicate

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set VolumePaper.Model
open scoped Topology
noncomputable section

private theorem chart_raised_tends {n : ℕ} (w : Fin n→ℝ) (wp : ∀ i,0≤w i) :
    Tendsto (fun a : ℝ => fun i => max a (w i)) (𝓝[>] (0:ℝ)) (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have t : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  simpa only [max_eq_right (wp i)] using t.max (tendsto_const_nhds (x:=w i))

private theorem chart_early_positive {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (w : Fin n→ℝ) (wmem : w∈closedChart H p) :
    ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),(fun i => max a (w i))∈positiveChart H p := by
  have a : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),0<a := self_mem_nhdsWithin
  have idT : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left inf_le_left
  have h := idT.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  filter_upwards [a,h] with a ha h1
  exact chart_raised_coordinates wmem ha h1.le

set_option maxHeartbeats 1500000 in
/-- Once the boundary principal polynomial is positive, its normalized
cofactor sum is no larger than any feasible limiting fitted loss. -/
theorem chart_principal_ratio_le_fit {n k : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (w : Fin n→ℝ) (wm : w∈closedChart H p) (O : Square n) (hO : Orthogonal O)
    (I : Fin k↪Fin n) (D : RMat k n) (fit : ∀ i∈chartHard H w,∀ j,chartError O I D i j=0)
    (pos : 0<chartPrincipal H (matchedPositions I) w O) :
    chartExtensionSum H (matchedPositions I) w O/chartPrincipal H (matchedPositions I) w O
      ≤chartLoss H w O I D := by
  let J := matchedPositions I
  let P (u : Fin n→ℝ) := chartPrincipal H J u O
  let Q (u : Fin n→ℝ) := chartExtensionSum H J u O
  have pp : Continuous P := (chart_principal_continuous H J).comp (continuous_id.prodMk continuous_const)
  have qp : Continuous Q := by
    unfold Q chartExtensionSum
    exact continuous_finsetSum _ (fun j _ =>
      (chart_principal_continuous H (insert j J)).comp (continuous_id.prodMk continuous_const))
  by_contra! h
  obtain ⟨t,ht₁,ht₂⟩ := exists_between h
  let u (a : ℝ) i := max a (w i)
  have tu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) := chart_raised_tends w (fun i => wm.1.1 i)
  have qt : Tendsto Q (𝓝 w) (𝓝 (Q w)) := qp.continuousAt.tendsto
  have pt : Tendsto P (𝓝 w) (𝓝 (P w)) := pp.continuousAt.tendsto
  have red := ((qt.div pt (show P w≠0 from pos.ne')).comp tu).eventually_const_lt ht₂
  have pred := (pt.comp tu).eventually_const_lt (show 0<P w from pos)
  have cand := (tu.prodMk_nhds tendsto_const_nhds).eventually (chart_strict_fit_near H w O hO I D fit t ht₁)
  obtain ⟨a,ao,ar,ap,ac⟩ := ((chart_early_positive H p w wm).and (red.and (pred.and cand))).exists
  obtain ⟨D',_,small⟩ := ac
  have h' := (chart_physical_fixed_min H (u a) ao.2 O hO I).2 D'
  have q : Q (u a)=P (u a)*residual (orientation (chartSpectrum H (u a)) O) J :=
    chart_extension_sum_physical H J (u a) ao.2 O hO
  change t<Q (u a)/P (u a) at ar
  have ap' : P (u a)≠0 := ap.ne'
  rw [q,mul_div_cancel_left₀ _ ap'] at ar
  exact (ar.trans_le h').not_ge small.le

private theorem chart_same_active_loss {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (wp : ∀ i,0≤w i) (O : Square n) (I J : Fin k↪Fin n) (D E : RMat k n)
    (same : ∀ i∈chartActive H w,∀ j,chartError O J E i j=chartError O I D i j) :
    chartLoss H w O J E=chartLoss H w O I D := by
  unfold chartLoss
  apply sum_congr rfl
  intro i _
  by_cases a : i∈chartActive H w
  · simp only [same i a]
  · have h : i∉H := fun h => a (mem_union.mpr (Or.inl h))
    have z : w i=0 := le_antisymm (le_of_not_gt (fun p => a
      (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,p⟩))))) (wp i)
    simp [chartSpectrum,h,z]

/-- The exact polynomial superlevel predicate remains faithful on the
singular spectral faces. The zero-determinant inequalities place no
extra condition on the physical maximin. -/
theorem chart_polynomial_superlevel_exact {n : ℕ} (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (hn : H.card<n) (w : Fin n→ℝ) (wm : w∈closedChart H p) (b : ℝ) :
    b≤chartRatio H w ↔ chartPolynomialSuperlevel H w b := by
  constructor
  · intro sub
    let u (a : ℝ) i := max a (w i)
    have tu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) := chart_raised_tends w (fun i => wm.1.1 i)
    have pos := chart_early_positive H p w wm
    have tcd : Tendsto u (𝓝[>] (0:ℝ)) (𝓝[closedChart H p] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨tu,pos.mono (fun _ h => h.1)⟩
    have c := (chart_ratio_continuous H p hp hn w wm).tendsto.comp tcd
    let F (a : ℝ) := (u a,min b (chartRatio H (u a)))
    have tb : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 (w,b)) := by
      have cb : Tendsto (fun _ : ℝ => b) (𝓝[>] (0:ℝ)) (𝓝 b) := tendsto_const_nhds
      simpa only [min_eq_left sub] using tu.prodMk_nhds (cb.min c)
    apply (chart_superlevel_closed_graph H).mem_of_tendsto tb
    filter_upwards [pos] with a ap
    change chartPolynomialSuperlevel H (u a) (min b (chartRatio H (u a)))
    apply (chart_superlevel_positive H hn (u a) ap.2 _).mp
    rw [←chart_ratio_positive H p hp hn (u a) ap.2]
    exact min_le_right _ _
  · rintro ⟨O,hO,gaps⟩
    let Y := {O : Square n | Orthogonal O}
    let F (P : Y) := chartFixedScore (k:=H.card) H w P.val
    have yp : 0<chartMean H w :=
      ((chart_mean_extension H p hp).1 w (fun i => wm.1.1 i) wm.2.1).2
    have T : b*chartMean H w≤F ⟨O,hO⟩ := by
      apply le_csInf (chart_costs_nonempty H w O hO le_rfl hn.le)
      rintro _ ⟨I,D,fit,rfl⟩
      let A := chartActive H w
      have Afit : H.card≤A.card := card_le_card subset_union_left
      obtain ⟨J,E,Jind,Jfit⟩ := chart_padded_active_fit H w O hO Afit I D
      have fit' : ∀ i∈chartHard H w,∀ j,chartError O J E i j=0 := by
        intro i hi j
        rw [Jfit i (chart_hard_active H w hi),fit i hi j]
      have pJ := chart_basis_principal_positive H w (fun i => wm.1.1 i) O hO J E fit' Jind
      have eq := chart_same_active_loss H w (fun i => wm.1.1 i) O I J D E Jfit
      have u := chart_principal_ratio_le_fit H p w wm O hO J E fit' pJ
      rw [eq] at u
      apply le_trans _ u
      let K := matchedPositions J
      have cc : K.card=H.card := by simp [K,matchedPositions]
      have q := gaps K cc
      have ec := ((chart_denominators H w (fun i => wm.1.1 i) hp wm.2.1).1)
      have ecpos : 0<chartCoefficient H w H.card := zero_lt_one.trans_le ec
      apply (le_div_iff₀ pJ).mpr
      rw [chartMean]
      have e : b*(((H.card:ℝ)+1)*chartCoefficient H w (H.card+1)/chartCoefficient H w H.card)*
          chartPrincipal H K w O=
        (b*((H.card:ℝ)+1)*chartCoefficient H w (H.card+1)*chartPrincipal H K w O)/
          chartCoefficient H w H.card := by ring
      rw [e]
      exact (div_le_iff₀ ecpos).mpr (q.trans_eq (mul_comm _ _))
    have hd : BddAbove (Set.range F) := by
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp (ProjectorLimit.compact_parseval _ _)
      have diagonal : Continuous (fun z : Y => ((⟨w,wm⟩ : closedChart H p),z)) :=
        continuous_const.prodMk continuous_id
      have upper := (chart_fixed_score_upper_semicontinuous H p le_rfl hn.le).comp diagonal
      obtain ⟨y,_,hy⟩ := upper.upperSemicontinuousOn Set.univ |>.exists_isMaxOn
        ⟨⟨O,hO⟩,Set.mem_univ _⟩ isCompact_univ
      exact ⟨F y,by rintro _ ⟨x,rfl⟩; exact hy (Set.mem_univ _)⟩
    unfold chartRatio chartOptimum
    apply (le_div_iff₀ yp).mpr
    exact T.trans (le_csSup hd ⟨⟨O,hO⟩,rfl⟩)

/-- The coefficient in the chart mean equals the sum of the exact
principal polynomials, including at zero reciprocal heads and tails. -/
theorem chart_coefficient_sum_principal {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (w : Fin n→ℝ) (wm : w∈closedChart H p) (O : Square n) (hO : Orthogonal O) (j : ℕ) :
    chartCoefficient H w j =
      ∑ J∈(univ : Finset (Fin n)).powersetCard j,chartPrincipal H J w O := by
  let A := (univ : Finset (Fin n)).powersetCard j
  have exact_positive (u : Fin n→ℝ) (up : ∀ i,0<u i) :
      chartCoefficient H u j=∑ J∈A,chartPrincipal H J u O := by
    let a := chartSpectrum H u
    have h := VolumePaper.Ridge.minorSum_weighted_gram Oᵀ a j
    rw [transpose_transpose,show Oᵀ*O=1 from hO] at h
    have minor_one (J : Finset (Fin n)) : VolumePaper.Ridge.minor (1 : Square n) J=1 := by
      change ((1 : Square n).submatrix (Subtype.val : J→Fin n) Subtype.val).det=1
      rw [Matrix.submatrix_one _ Subtype.val_injective,Matrix.det_one]
    have eq : (univ.filter (fun J : Finset (Fin n) => J.card=j))=A := by
      ext J
      simp [A,mem_powersetCard]
    simp only [minor_one,mul_one] at h
    change VolumePaper.Ridge.minorSum j (orientation a O)=_ at h
    unfold VolumePaper.Ridge.minorSum at h
    rw [eq] at h
    rw [chart_coefficient_physical H u (fun i _ => (up i).ne')]
    simp only [chart_principal_physical H _ u (fun i _ => (up i).ne'),←mul_sum]
    change (∏ i∈H,u i)*elementary a j=(∏ i∈H,u i)*(∑ J∈A,VolumePaper.Ridge.minor (orientation a O) J)
    rw [h]
    rfl
  let u (a : ℝ) i := max a (w i)
  have tu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 w) := chart_raised_tends w (fun i => wm.1.1 i)
  have ep : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),
      chartCoefficient H (u a) j=∑ J∈A,chartPrincipal H J (u a) O :=
    (chart_early_positive H p w wm).mono (fun a ha => exact_positive (u a) ha.2)
  have l := (chart_coefficient_continuous H j).continuousAt.tendsto.comp tu
  have r : Continuous (fun w => ∑ J∈A,chartPrincipal H J w O) :=
    continuous_finsetSum _ (fun J _ =>
      (chart_principal_continuous H J).comp (continuous_id.prodMk continuous_const))
  exact tendsto_nhds_unique_of_eventuallyEq l (r.continuousAt.tendsto.comp tu) ep

#print axioms chart_principal_ratio_le_fit
#print axioms chart_polynomial_superlevel_exact
#print axioms chart_coefficient_sum_principal
end
end VolumePaper.FixedEnd
