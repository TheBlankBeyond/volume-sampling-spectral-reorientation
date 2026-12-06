import VolumePaper.DesignRounding
import VolumePaper.PositiveContrastScaling
import VolumePaper.ComplementFiniteTest

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay

private theorem design_lower_simple {n d : ℕ} (hd : 1≤d) (hn : d+d≤n) :
    (n:ℝ)/16*beta d ≤ B n d := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h := (design_round (by omega : d<n)).1
  let a := Real.sqrt (n:ℝ)
  let b := Real.sqrt (d:ℝ)
  have ha : 0<a := Real.sqrt_pos.2 hn'
  have hb : 0≤b := Real.sqrt_nonneg _
  have ha2 : a^2=n := Real.sq_sqrt hn'.le
  have hb2 : b^2=d := Real.sq_sqrt (Nat.cast_nonneg _)
  have hnd : 2*(d:ℝ)≤n := by exact_mod_cast (by omega : 2*d≤n)
  have hab : b≤3*a/4 := by
    by_contra! he
    have hh := mul_pos (sub_pos.mpr he) (show 0<b+3*a/4 by linarith)
    nlinarith only [ha2,hb2,hnd,hh,hn']
  have hcmp : (n:ℝ)/16≤(a-b)^2 := by
    have hh := mul_nonneg (show 0≤a-b-a/4 by linarith) (show 0≤a-b+a/4 by linarith)
    nlinarith only [hh,ha2]
  have hbeta : 0≤beta d := by
    unfold beta
    apply Real.sSup_nonneg
    rintro _ ⟨m,p,V,_,rfl⟩
    exact VolumePaper.Ridge.basisCost_nonneg V
  exact (mul_le_mul_of_nonneg_right hcmp hbeta).trans h

theorem aspect_compare {d q : ℕ} (hd : 1≤d) (hq : d≤q) :
    B (d+q) d/(q:ℝ) ≤ 16*(B (d+d) d/(d:ℝ)) ∧
      B (d+d) d/(d:ℝ) ≤ 32*(B (d+q) d/(q:ℝ)) := by
  have hD : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hQ : 0<(q:ℝ) := by exact_mod_cast (by omega : 0<q)
  have hle : (d:ℝ)≤q := by exact_mod_cast hq
  have hb : 0≤beta d := by
    unfold beta
    apply Real.sSup_nonneg
    rintro _ ⟨m,p,V,_,rfl⟩
    exact VolumePaper.Ridge.basisCost_nonneg V
  have h11 := design_lower_simple hd (le_refl (d+d))
  have h12 := (design_round (by omega : d<d+d)).2
  have h21 := design_lower_simple hd (by omega : d+d≤d+q)
  have h22 := (design_round (by omega : d<d+q)).2
  push_cast at h11 h12 h21 h22
  constructor
  · have L : B (d+q) d/(q:ℝ)≤2*beta d := by
      apply (div_le_iff₀ hQ).2
      have h := mul_le_mul_of_nonneg_right (show (d:ℝ)+q≤2*q by linarith) hb
      nlinarith only [h,h22]
    have R : 2*beta d≤16*(B (d+d) d/(d:ℝ)) := by
      rw [←mul_div_assoc]
      exact (le_div_iff₀ hD).2 (by nlinarith only [h11])
    exact L.trans R
  · have L : B (d+d) d/(d:ℝ)≤2*beta d :=
      (div_le_iff₀ hD).2 (by nlinarith only [h12])
    have R : 2*beta d≤32*(B (d+q) d/(q:ℝ)) := by
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hQ).2
      nlinarith only [h21,mul_nonneg hD.le hb]
    exact L.trans R

theorem aspect_at_contrast {d q : ℕ} (hd : 1≤d) (hq : d≤q) (p : ℝ) :
    finiteContrast d q p * B (d+q) d ≤ 16*(B (d+d) d / (d:ℝ)^p) ∧
      B (d+d) d / (d:ℝ)^p ≤ 32*(finiteContrast d q p * B (d+q) d) := by
  have hD : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
  have hP : 0 < (d:ℝ)^(p-1) := Real.rpow_pos_of_pos hD _
  have h := aspect_compare hd hq
  have he : (d:ℝ)^p = (d:ℝ)*(d:ℝ)^(p-1) := by
    calc
      _ = (d:ℝ)^(1+(p-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hD,Real.rpow_one]
  have h1 : finiteContrast d q p*B (d+q) d = (B (d+q) d/(q:ℝ))/((d:ℝ)^(p-1)) := by
    rw [finiteContrast, ←div_eq_inv_mul, div_div]
  have h2 : B (d+d) d/(d:ℝ)^p = (B (d+d) d/(d:ℝ))/((d:ℝ)^(p-1)) := by rw [div_div,he]
  rw [h1,h2]
  exact ⟨by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h.1 hP.le,
    by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h.2 hP.le⟩

end VolumePaper.Design
