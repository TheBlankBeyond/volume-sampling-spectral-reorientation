import VolumePaper.DesignRounding
import VolumePaper.MatchedRayAssembly
import VolumePaper.MatchedComplementGeneral

namespace VolumePaper.Design
open Filter Set VolumePaper.Model VolumePaper.MatchedRay
open scoped Topology

theorem scaled_basis_tendsto (d : ℕ) :
    Tendsto (fun n : ℕ => B n d/(n:ℝ)) atTop (𝓝 (beta d)) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hdiv : Tendsto (fun n : ℕ => Real.sqrt d/Real.sqrt (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS
  have hL : Tendsto (fun n : ℕ => (1-Real.sqrt d/Real.sqrt (n:ℝ))^2*beta d)
      atTop (𝓝 (beta d)) := by
    have H := ((tendsto_const_nhds (x := (1:ℝ))).sub hdiv).pow 2 |>.mul_const (beta d)
    simpa using H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (d+1)] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have hr : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hp
    have hs := Real.sq_sqrt hp.le
    have hh := (design_round (by omega : d<n)).1
    have he : (1-Real.sqrt d/Real.sqrt (n:ℝ))^2 * (n:ℝ) =
        (Real.sqrt n-Real.sqrt d)^2 := by
      calc
        _ = (1-Real.sqrt d/Real.sqrt (n:ℝ))^2 * (Real.sqrt (n:ℝ))^2 := by rw [hs]
        _ = _ := by field_simp [hr.ne']
    apply (le_div_iff₀ hp).2
    rw [mul_right_comm,he]
    exact hh
  · filter_upwards [eventually_ge_atTop (d+1)] with n hn
    have hp : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
    exact (div_le_iff₀ hp).2 (by rw [mul_comm]; exact (design_round (by omega : d<n)).2)

theorem complement_basis_identity {n d : ℕ} (hd : 0<d) (hn : d+d≤n)
    (e : Fin d ↪ Fin n) :
    B n (n-d) = (n:ℝ)-2*d+B n d := by
  obtain ⟨f,hf⟩ := exists_complement_embedding e
  have HL : Tendsto (fun t : ℝ => x (complementSpectrum e t) d) (𝓝[>] 0) (𝓝 (B n (n-d))) := by
    have H := ProjectorLimit.ridgeSup_tendsto (n := n) (d := n-d) (by omega)
    apply Tendsto.congr' (f₁ := ProjectorLimit.ridgeSup n (n-d)) ?_ H
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    rw [hf t,matched_numerator f (by omega) ht]
    unfold ProjectorLimit.ridgeSup ridgeMaximum
    congr 1
    ext r
    simp [ridgeMinimum, ProjectorLimit.ridgeMinimum, ProjectorLimit.costSet,
      ridgeCost, ProjectorLimit.ridgeCost]
  have HR : Tendsto (fun t : ℝ => x (complementSpectrum e t) d) (𝓝[>] 0)
      (𝓝 ((n:ℝ)-2*d+B n d)) := by
    have H := ProjectorLimit.ridgeSup_tendsto (n := n) (d := d) (by omega)
    have hcont : Tendsto (fun t : ℝ => ((n:ℝ)-2*d)/(1+t)) (𝓝[>] 0)
        (𝓝 ((n:ℝ)-2*d)) := by
      have h := (tendsto_const_nhds (x := ((n:ℝ)-2*d))).div
        (tendsto_const_nhds.add (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))) (by norm_num : (1:ℝ)+0≠0)
      exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h)
    apply (hcont.add H).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0<t at ht
    rw [complement_numerator_general hd e (by omega) ht]
    congr 1
    unfold ProjectorLimit.ridgeSup ridgeMaximum
    congr 1
    ext r
    simp [ridgeMinimum, ProjectorLimit.ridgeMinimum, ProjectorLimit.costSet,
      ridgeCost, ProjectorLimit.ridgeCost]
  exact tendsto_nhds_unique HL HR

theorem selected_matched_infimum {n d : ℕ} (hd : 0<d) (hn : d+d≤n)
    (e : Fin d ↪ Fin n) :
    sInf {r | ∃ t>0, r = rho (complementSpectrum e t) d} =
      ((n:ℝ)-2*d+B n d)/(((n-d:ℕ):ℝ)*(d+1)) := by
  obtain ⟨f,hf⟩ := exists_complement_embedding e
  simp_rw [hf]
  rw [matched_ray (by omega : d+(n-d)=n) (by omega) (by omega) f,
      complement_basis_identity hd hn e]

noncomputable def fixedPair (d n : ℕ) (side : Bool) (t : ℝ) : ℝ :=
  if h : d≤n then
    let e := Fin.castLEEmb h
    if side then rho (complementSpectrum e t) d else rho (matchedSpectrum e t) (n-d)
  else 0

noncomputable def fixedInfimum (d n : ℕ) (side : Bool) : ℝ :=
  sInf {r | ∃ t>0, r = fixedPair d n side t}

theorem fixed_infima_limits {d : ℕ} (hd : 0<d) :
    Tendsto (fun n : ℕ => fixedInfimum d n false) atTop (𝓝 (beta d/(d:ℝ))) ∧
      Tendsto (fun n : ℕ => fixedInfimum d n true) atTop (𝓝 ((1+beta d)/(1+(d:ℝ)))) := by
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB := scaled_basis_tendsto d
  have hn0 (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  let P (n : ℕ) := 1-(d:ℝ)/n
  have hP : Tendsto P atTop (𝓝 1) := by
    simpa [P] using (tendsto_const_nhds (x := (1:ℝ))).sub (hn0 d)
  have hP' : Tendsto (fun n : ℕ => P n + 1/(n:ℝ)) atTop (𝓝 1) := by
    simpa using hP.add (hn0 1)
  have hQ : Tendsto (fun n : ℕ => 1-2*(d:ℝ)/n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hn0 (2*(d:ℝ)))
  constructor
  · have hnlim : Tendsto (fun n : ℕ => (B n d/(n:ℝ))/((d:ℝ)*(P n+1/(n:ℝ))))
        atTop (𝓝 (beta d/(d:ℝ))) := by
      simpa using hB.div (hP'.const_mul (d:ℝ)) (by simpa using hD.ne')
    apply hnlim.congr'
    filter_upwards [eventually_ge_atTop (d+1)] with n hn
    have hcast : ((n-d:ℕ):ℝ) = (n:ℝ)-(d:ℝ) := Nat.cast_sub (by omega)
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    rw [fixedInfimum]
    simp only [fixedPair,dif_pos (show d≤n by omega),Bool.false_eq_true,if_false]
    rw [matched_ray (by omega : (n-d)+d=n) (by omega) hd, hcast]
    dsimp only [P]
    field_simp [hn'.ne']
  · have hnlim : Tendsto (fun n : ℕ =>
      ((1-2*(d:ℝ)/n)+B n d/(n:ℝ))/(P n*(1+(d:ℝ)))) atTop (𝓝 ((1+beta d)/(1+(d:ℝ)))) := by
      simpa using (hQ.add hB).div (hP.mul_const (1+(d:ℝ))) (by positivity)
    apply hnlim.congr'
    filter_upwards [eventually_ge_atTop (d+d)] with n hn
    have hcast : ((n-d:ℕ):ℝ) = (n:ℝ)-(d:ℝ) := Nat.cast_sub (by omega)
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    rw [fixedInfimum]
    simp only [fixedPair,dif_pos (show d≤n by omega),if_true]
    rw [selected_matched_infimum hd hn,hcast]
    dsimp only [P]
    field_simp [hn'.ne']
    <;> ring

end VolumePaper.Design
