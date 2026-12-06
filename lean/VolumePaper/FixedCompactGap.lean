import VolumePaper.FixedBlockGap
import VolumePaper.FixedMatchedInfima
import VolumePaper.MatchedComplementMean

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay Filter Set
open scoped Topology

private theorem exists_basis_above {n d : ℕ} (hn : d≤n) {s : ℝ} (hs : s<B n d) :
    ∃ U : RMat n d, Parseval U ∧ s<basisCost U := by
  by_contra! h
  apply (not_le_of_gt hs)
  unfold B
  apply csSup_le
  · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval hn
    exact ⟨_,U,hU,rfl⟩
  · rintro _ ⟨U,hU,rfl⟩
    exact h U hU

theorem normalized_zero_ridge_limit {d : ℕ} (hd : 0<d) :
    Tendsto (fun n : ℕ => B n d/((d:ℝ)*((n-d:ℕ)+1))) atTop (𝓝 (beta d/(d:ℝ))) := by
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hP : Tendsto (fun n : ℕ => (d:ℝ)*(1-(d:ℝ)/n+1/(n:ℝ))) atTop (𝓝 (d:ℝ)) := by
    have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (h0 d)).add (h0 1)).const_mul (d:ℝ)
    simpa using h
  apply ((scaled_basis_tendsto d).div hP hD.ne').congr'
  filter_upwards [eventually_ge_atTop (d+1)] with n hn
  change (B n d/(n:ℝ))/((d:ℝ)*(1-(d:ℝ)/n+1/(n:ℝ))) =
    B n d/((d:ℝ)*((n-d:ℕ)+1))
  have hN : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have he : ((n-d:ℕ):ℝ)=(n:ℝ)-d := Nat.cast_sub (by omega)
  rw [he]
  field_simp [hN.ne']
  <;> ring

private theorem select_mix_mono {l y d c a : ℝ}
    (hL : l≤1) (hy : 0<y) (hd : 0<d) (hyd : y≤d)
    (ha : 0≤a) (hac : a≤c) :
    (l*d+a)/(d+a) ≤ (l*y+c)/(y+c) := by
  have hn : 0≤d*c-y*a := by
    have h1 := mul_le_mul_of_nonneg_right hyd ha
    have h2 := mul_le_mul_of_nonneg_left hac hd.le
    linarith only [h1,h2]
  apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg hd ha)
    (add_pos_of_pos_of_nonneg hy (ha.trans hac))).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hL) hn]

/-- Uniform strict separation from each limiting value when n*t stays
in a prescribed positive compact interval. -/
theorem fixed_compact_gap {d : ℕ} (hd : 0<d) (hβ : 0<beta d) (hβd : beta d<(d:ℝ))
    {a A : ℝ} (ha : 0<a) (haA : a≤A) :
    ∃ ε>0, ∀ᶠ n : ℕ in atTop, ∀ t>0, a≤(n:ℝ)*t → (n:ℝ)*t≤A →
      beta d/(d:ℝ)+ε≤fixedPair d n false t ∧
      (1+beta d)/(1+(d:ℝ))+ε≤fixedPair d n true t := by
  let D := (d:ℝ)
  let l := beta d/D
  let G := (l*(1-l)/4)*(D*a/2)/((1+D*A)^2*(4*D+4+3*A))
  let κ := min (G/4) ((1-l)/4)
  let e0 := min (l/2) κ
  let E := κ*D/(2*(1+D))
  have hD : 1≤D := by dsimp [D]; exact_mod_cast (by omega : 1≤d)
  have hDp : 0<D := by linarith
  have hLp : 0<l := div_pos hβ hDp
  have hL1 : l<1 := (div_lt_one hDp).2 hβd
  have hA : 0<A := ha.trans_le haA
  have hG : 0<G := by dsimp [G]; positivity
  have hκ : 0<κ := lt_min (by positivity) (by linarith)
  have he0 : 0<e0 := lt_min (by positivity) hκ
  have hE : 0<E := by dsimp [E]; positivity
  have hEκ : E≤κ := by
    dsimp [E]
    apply (div_le_iff₀ (by positivity : 0<2*(1+D))).2
    nlinarith only [hκ, mul_nonneg hκ.le hDp.le]
  have hκ1 : l+κ≤1 := by have h := min_le_right (G/4) ((1-l)/4); change κ≤_ at h; linarith
  let cmin (n : ℕ) := (1-2*D/n)/(1+A/n)
  let Lsel := (1+beta d)/(1+D)
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 (b : ℝ) : Tendsto (fun n : ℕ => b/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hcmin : Tendsto cmin atTop (𝓝 1) := by
    simpa [cmin] using (((tendsto_const_nhds (x := (1:ℝ))).sub (h0 (2*D))).div
      ((tendsto_const_nhds (x := (1:ℝ))).add (h0 A)) (by norm_num))
  have hsel : Tendsto (fun n => ((l+κ)*D+cmin n)/(D+cmin n)) atTop (𝓝 (Lsel+2*E)) := by
    have hh := ((tendsto_const_nhds (x := (l+κ)*D)).add hcmin).div
      ((tendsto_const_nhds (x := D)).add hcmin) (by positivity)
    convert hh using 1
    congr 1
    unfold Lsel E l
    field_simp [hDp.ne',show 1+D≠0 by positivity,show D+1≠0 by positivity]
    <;> ring
  have hwlim := normalized_zero_ridge_limit hd
  have hwlow := (tendsto_order.1 hwlim).1 (l-e0) (by linarith)
  have hwup := (tendsto_order.1 hwlim).2 ((1+l)/2) (by linarith)
  have hsel' := (tendsto_order.1 hsel).1 (Lsel+E) (by linarith)
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_ge_atTop (d+d),hwlow,hwup,hsel'] with n hn hlw huw hsl
  intro t ht htlow htup
  let M := D*((n-d:ℕ)+1)
  let e : Fin d ↪ Fin n := Fin.castLEEmb (by omega)
  let H := ridgeMaximum n d t
  let Y := logDerivative (meanPolynomial (n-d) d) t
  let c := ((n:ℝ)-2*D)/(1+t)
  have hM : 0<M := by dsimp [M]; positivity
  have hnr : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have hnD : 2*D≤(n:ℝ) := by dsimp [D]; exact_mod_cast (by omega : 2*d≤n)
  have hcast : ((n-d:ℕ):ℝ)=(n:ℝ)-D := Nat.cast_sub (by omega)
  have hMlo : D*(n:ℝ)/2≤M := by
    dsimp [M]; rw [hcast]
    nlinarith only [mul_nonneg hDp.le (sub_nonneg.mpr hnD),hDp]
  have hMhi : M≤D*(n:ℝ) := by
    dsimp [M]; rw [hcast]
    nlinarith only [mul_nonneg hDp.le (sub_nonneg.mpr hD)]
  change (l-e0)<B n d/M at hlw
  change B n d/M<(1+l)/2 at huw
  obtain ⟨U,hU,hgood⟩ := exists_basis_above (by omega : d≤n) ((lt_div_iff₀ hM).1 hlw)
  let w := basisCost U/M
  have hwlo : l-e0<w := (lt_div_iff₀ hM).2 hgood
  have hwhi : w≤(1+l)/2 := by
    have h := le_csSup (ProjectorLimit.basisCost_bddAbove n d) ⟨U,hU,rfl⟩
    exact (div_le_div_of_nonneg_right h hM.le).trans huw.le
  have hw : l/2≤w := by
    have h := min_le_left (l/2) κ
    change e0≤_ at h
    linarith
  have hw1 : (1-l)/2≤1-w := by linarith
  have hww : l*(1-l)/4≤w*(1-w) := by
    have h := mul_le_mul hw hw1 (by linarith) (by linarith)
    nlinarith only [h]
  have hlow : D*a/2≤M*t := by
    have E1 := mul_le_mul_of_nonneg_right hMlo ht.le
    have E2 := mul_le_mul_of_nonneg_left htlow hDp.le
    nlinarith only [E1,E2]
  have hhigh : M*t≤D*A := by
    have E1 := mul_le_mul_of_nonneg_right hMhi ht.le
    have E2 := mul_le_mul_of_nonneg_left htup hDp.le
    nlinarith only [E1,E2]
  have htt : t≤A := by nlinarith only [htup,mul_nonneg ht.le (sub_nonneg.mpr hn1)]
  let Q := (1+t*M)^2*(4*D+4+((n:ℝ)+2)*t)
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hQle : Q≤(1+D*A)^2*(4*D+4+3*A) := by
    dsimp [Q]
    apply mul_le_mul
    · apply pow_le_pow_left₀ (by positivity) _ 2
      nlinarith only [hhigh]
    · nlinarith only [htup,htt]
    · positivity
    · positivity
  let gap := w*(1-w)*(M*t)/Q
  have hGgap : G≤gap := by
    dsimp only [G,gap]
    apply (div_le_div_iff₀ (by positivity) hQ).2
    apply mul_le_mul
    · exact mul_le_mul hww hlow (by positivity)
        (mul_nonneg (by linarith) (by linarith))
    · exact hQle
    · exact hQ.le
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have hlg : l+κ≤w+gap := by
    have H1 := min_le_left (G/4) ((1-l)/4)
    have H2 := min_le_right (l/2) κ
    change κ≤G/4 at H1
    change e0≤κ at H2
    linarith only [hwlo,hGgap,H1,H2,hG]
  have hY : 0<Y := div_pos (mean_derivative_positive hd ht) (mean_positive ht)
  have hHY : (l+κ)*Y≤H := by
    have hmin : (l+κ)*Y≤ridgeMinimum U t := by
      unfold ridgeMinimum
      apply le_csInf
      · obtain ⟨J,hJ,_⟩ := ProjectorLimit.parseval_hasBasis U hU
        exact ⟨_,J,hJ,rfl⟩
      · rintro _ ⟨J,hJ,rfl⟩
        exact (mul_le_mul_of_nonneg_right hlg hY.le).trans
          (ridge_block_strict_gap (by omega : n-d+d=n) hd U hU J hJ ht)
    have hbd : BddAbove {x | ∃ U : RMat n d, Parseval U ∧ x=ridgeMinimum U t} := by
      refine ⟨B n d,?_⟩
      rintro _ ⟨U',hU',rfl⟩
      have hre : ridgeMinimum U' t=ProjectorLimit.ridgeMinimum U' t := by
        unfold ridgeMinimum ProjectorLimit.ridgeMinimum ProjectorLimit.costSet
        congr 1
        ext r
        simp [ridgeCost,ProjectorLimit.ridgeCost]
      rw [hre]
      exact (ProjectorLimit.ridgeMinimum_le (ProjectorLimit.parseval_hasBasis U' hU') ht).trans
        (le_csSup (ProjectorLimit.basisCost_bddAbove n d) ⟨U',hU',rfl⟩)
    exact hmin.trans (le_csSup hbd ⟨U,hU,rfl⟩)
  have hYdef : y (matchedSpectrum e t) (n-d)=Y :=
    matched_y_eq (by omega) hd e ht
  constructor
  · simp only [fixedPair,dif_pos (show d≤n by omega),Bool.false_eq_true,if_false]
    rw [rho, hYdef,matched_numerator e (by omega) ht]
    exact (add_le_add_right hEκ l).trans ((le_div_iff₀ hY).2 hHY)
  · simp only [fixedPair,dif_pos (show d≤n by omega),if_true]
    rw [rho,complement_numerator_general hd e (by omega) ht,
      matched_complement_y (by omega : d+(n-d)=n) hd (by omega) e ht,hYdef,hcast,
      sub_sub,←two_mul]
    change Lsel+E≤(c+H)/(c+Y)
    have hc : 0≤c := div_nonneg (sub_nonneg.mpr hnD) (by positivity)
    have he : c/(n:ℝ)=(1-2*D/n)/(1+t) := by
      dsimp [c]
      field_simp [hnr.ne', show 1+t≠0 by positivity]
    have hcm : 0≤cmin n := by
      dsimp [cmin]
      exact div_nonneg (sub_nonneg.mpr ((div_le_one hnr).2 hnD)) (by positivity)
    have hcl : cmin n≤c/(n:ℝ) := by
      rw [he]
      apply div_le_div_of_nonneg_left (sub_nonneg.mpr ((div_le_one hnr).2 hnD))
        (by positivity)
      have h := (le_div_iff₀ hnr).2 (by nlinarith only [htup] : t*(n:ℝ)≤A)
      linarith
    have hyd : Y/(n:ℝ)≤D :=
      (div_le_iff₀ hnr).2 ((matched_mean_near_zero (n-d) d ht).2.trans hMhi)
    have hm := select_mix_mono hκ1 (div_pos hY hnr) hDp hyd hcm hcl
    have hre : ((l+κ)*(Y/(n:ℝ))+c/(n:ℝ))/(Y/(n:ℝ)+c/(n:ℝ)) =
        ((l+κ)*Y+c)/(c+Y) := by
      rw [←mul_div_assoc,←add_div,←add_div,div_div_div_cancel_right₀ hnr.ne',add_comm Y c]
    rw [hre] at hm
    exact hsl.le.trans (hm.trans
      (div_le_div_of_nonneg_right (by linarith only [hHY]) (add_nonneg hc hY.le)))

end VolumePaper.Design
