import VolumePaper.DesignAspect

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay

noncomputable def prescribedRatio (d q : ℕ) (p : ℝ)
    (e : Fin d ↪ Fin (d+q)) (select : Bool) : ℝ :=
  if select then rho (complementSpectrum e (finiteContrast d q p)) d
  else rho (matchedSpectrum e (finiteContrast d q p)) q

theorem normalized_finite_test {d q : ℕ} (hd : 1≤d) (hq : d≤q)
    {p : ℝ} (hp : 1<p) (hp' : p<2) (e : Fin d ↪ Fin (d+q)) (select : Bool) :
    let z := prescribedRatio d q p e select / (d:ℝ)^(p/2-1)
    let b := B (d+d) d / (d:ℝ)^p
    0≤z ∧ z≤128*b+8 ∧ b≤2304*z+20736*z^2 := by
  let z := prescribedRatio d q p e select / (d:ℝ)^(p/2-1)
  let b := B (d+d) d / (d:ℝ)^p
  let c := finiteContrast d q p * B (d+q) d
  have hcmp := aspect_at_contrast hd hq p
  change c≤16*b ∧ b≤32*c at hcmp
  have H : 0≤z ∧ z≤8*c+8 ∧ c≤72*z+648*z^2 := by
    cases select with
    | false =>
      have h := omission_finiteContrast_test rfl hd hq e hp hp'
      dsimp only at h
      simp only [z,prescribedRatio,Bool.false_eq_true,if_false]
      have hnon := h.1
      have hs := sq_nonneg (rho (matchedSpectrum e (finiteContrast d q p)) q / (d:ℝ)^(p/2-1))
      exact ⟨h.1, by linarith only [h.2.1], by linarith only [h.2.2,hnon,hs]⟩
    | true =>
      obtain ⟨ht,ht1,hqt,hs,hscale⟩ := finiteContrast_scaling hd hq hp hp'
      have h := complement_finite_test rfl hd hq e ht ht1 hqt hs
      dsimp only at h
      have hpD : 0<(d:ℝ)^(p/2-1) := Real.rpow_pos_of_pos
        (by exact_mod_cast (by omega : 0<d)) _
      have he := (eq_div_iff hpD.ne').2 hscale
      rw [he,one_div,mul_comm ((d:ℝ)^(p/2-1))⁻¹,←div_eq_mul_inv] at h
      simpa [z,prescribedRatio,c] using h
  exact ⟨H.1,by linarith only [H.2.1,hcmp.1], by linarith only [H.2.2,hcmp.2]⟩

def balancedGrowth (p : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ d₀ : ℕ, ∀ d≥d₀, B (d+d) d ≤ C*(d:ℝ)^p

def uniformRatioGrowth (p : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ d₀ : ℕ, ∀ d≥d₀, ∀ q≥d,
    ∀ (e : Fin d ↪ Fin (d+q)) (side : Bool),
      prescribedRatio d q p e side ≤ C*(d:ℝ)^(p/2-1)

def oneAspectRatioGrowth (p : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ d₀ : ℕ, ∀ d≥d₀, ∃ q≥d,
    ∃ (e : Fin d ↪ Fin (d+q)) (side : Bool),
      prescribedRatio d q p e side ≤ C*(d:ℝ)^(p/2-1)

/-- The three original eventual growth assertions, including the reverse
implication from an arbitrary one aspect and side per rank. -/
theorem frame_exponent {p : ℝ} (hp : 1<p) (hp' : p<2) :
    (balancedGrowth p ↔ uniformRatioGrowth p) ∧
      (uniformRatioGrowth p ↔ oneAspectRatioGrowth p) := by
  have forward : balancedGrowth p → uniformRatioGrowth p := by
    rintro ⟨C,hC,d₀,hb⟩
    refine ⟨128*C+8,by positivity,max 1 d₀,?_⟩
    intro d hd q hq e side
    have hd1 := (le_max_left 1 d₀).trans hd
    have hd0 := (le_max_right 1 d₀).trans hd
    have hpD : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
    have H := (normalized_finite_test hd1 hq hp hp' e side).2.1
    have hc := (div_le_iff₀ (Real.rpow_pos_of_pos hpD p)).2 (hb d hd0)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hpD _)).1
    linarith only [H,hc]
  have middle : uniformRatioGrowth p → oneAspectRatioGrowth p := by
    rintro ⟨C,hC,d₀,hb⟩
    refine ⟨C,hC,d₀,?_⟩
    intro d hd
    exact ⟨d,le_rfl,Fin.castLEEmb (by omega),false,hb d hd d le_rfl _ _⟩
  have backward : oneAspectRatioGrowth p → balancedGrowth p := by
    rintro ⟨C,hC,d₀,h⟩
    refine ⟨2304*C+20736*C^2,by positivity,max 1 d₀,?_⟩
    intro d hd
    have hd1 := (le_max_left 1 d₀).trans hd
    obtain ⟨q,hq,e,side,hz⟩ := h d ((le_max_right 1 d₀).trans hd)
    let z := prescribedRatio d q p e side/(d:ℝ)^(p/2-1)
    have hpD : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
    have hle : z≤C := (div_le_iff₀ (Real.rpow_pos_of_pos hpD _)).2 hz
    have ht := normalized_finite_test hd1 hq hp hp' e side
    change 0≤z ∧ _ ∧ B (d+d) d/(d:ℝ)^p≤2304*z+20736*z^2 at ht
    have hsq := pow_le_pow_left₀ ht.1 hle 2
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hpD p)).1
    linarith only [ht.2.2,hle,hsq]
  exact ⟨⟨forward,backward ∘ middle⟩,⟨middle,forward ∘ backward⟩⟩

end VolumePaper.Design
