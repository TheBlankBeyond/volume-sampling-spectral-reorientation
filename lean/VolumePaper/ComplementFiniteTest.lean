import VolumePaper.MatchedFiniteTest
import VolumePaper.MatchedComplementMean

namespace VolumePaper.MatchedRay
open VolumePaper.Model Polynomial

/-- The corresponding positive contrast comparison when the smaller
count is the selection count. Both constants are uniform in the aspect. -/
theorem complement_finite_test {n d q : ℕ} (hn : d+q=n) (hd : 1≤d) (hq : d≤q)
    (e : Fin d ↪ Fin n) {t : ℝ} (ht : 0<t) (ht1 : t≤1)
    (hqt : (q:ℝ)*t≤1) (hs : 1≤(d:ℝ)*q*t) :
    let z := Real.sqrt ((d:ℝ)*q*t) * rho (complementSpectrum e t) d
    0 ≤ z ∧ z ≤ 8*(t*B n d)+8 ∧ t*B n d ≤ 72*z+648*z^2 := by
  let D := (d:ℝ)
  let Q := (q:ℝ)
  let s := Real.sqrt (D*Q*t)
  let N := Real.sqrt (D*Q/t)
  let Y := y (matchedSpectrum e t) q
  let H := ridgeMaximum n d t
  let c := (Q-D)/(1+t)
  let zo := s * rho (matchedSpectrum e t) q
  let zp := s * rho (complementSpectrum e t) d
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast (by omega : 0<q)
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hQD : D ≤ Q := by dsimp [D,Q]; exact_mod_cast hq
  have hN : 0 < N := Real.sqrt_pos.2 (div_pos (mul_pos (by linarith) hQ) ht)
  have hs' : 0 < s := Real.sqrt_pos.2 (mul_pos (mul_pos (by linarith) hQ) ht)
  have he : s = t*N := by
    have h := Real.sq_sqrt (show 0≤D*Q*t from (mul_pos (mul_pos (by linarith) hQ) ht).le)
    have k := Real.sq_sqrt (show 0≤D*Q/t from (div_pos (mul_pos (by linarith) hQ) ht).le)
    change s^2 = _ at h
    change N^2 = _ at k
    have htemp : s^2=(t*N)^2 := by rw [mul_pow,k,h]; field_simp
    nlinarith only [htemp, hs', mul_pos ht hN,
      mul_nonneg (show 0≤s+t*N by positivity) (sq_nonneg (s-t*N))]
  have hy := mean_of_log_curvature hd hq ht ht1 hqt hs (matched_mean_log_curvature q d ht)
  dsimp only at hy
  have hym : Y = (meanPolynomial q d).derivative.eval t / (meanPolynomial q d).eval t :=
    matched_y_eq (by omega) (by omega) e ht
  rw [← hym] at hy
  have hY : 0<Y := (show 0<N/8 by linarith).trans_le hy.1
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hQD) (by linarith)
  have hcQ : c ≤ Q := by
    apply (div_le_iff₀ (show 0<1+t by linarith)).2
    nlinarith only [mul_nonneg hQ.le ht.le, hD]
  have hQN : Q ≤ N := by
    have h := Real.sq_sqrt (show 0≤D*Q/t from (div_pos (mul_pos (by linarith) hQ) ht).le)
    change N^2=D*Q/t at h
    have h' : Q^2 ≤ D*Q/t := by
      apply (le_div_iff₀ ht).2
      change Q*t≤1 at hqt
      nlinarith only [mul_le_mul_of_nonneg_left (hqt.trans hD) hQ.le]
    rw [← h] at h'
    by_contra! h''
    nlinarith only [h', mul_pos (sub_pos.mpr h'') (add_pos hQ hN)]
  have hYr : 0 < Y+c := add_pos_of_pos_of_nonneg hY hc
  have ho : zo = s*H/Y := by unfold zo rho; rw [matched_numerator e (by omega) ht, mul_div_assoc]
  have hp : zp = s*(H+c)/(Y+c) := by
    unfold zp rho
    rw [complement_numerator_general (by omega : 0<d) e (by omega) ht,
      matched_complement_y hn (by omega) hq e ht, mul_div_assoc]
    have heq : (n:ℝ) = D+Q := by dsimp [D,Q]; exact_mod_cast hn.symm
    rw [heq]
    change s*(((D+Q-2*D)/(1+t)+H)/((Q-D)/(1+t)+Y))=_
    rw [show D+Q-2*D=Q-D by ring]
    simp only [c, add_comm Y, add_comm H]
  have bnd : 0≤zo ∧ zo ≤ 8*(t*B n d) ∧ t*B n d ≤ 8*zo+8*zo^2 :=
    matched_finite_test hn hd hq e ht ht1 hqt hs
  have hH : 0≤H := by
    rw [ho] at bnd
    have hprod : 0≤s*H := by
      rw [← div_mul_cancel₀ (s*H) hY.ne']
      exact mul_nonneg bnd.1 hY.le
    exact nonneg_of_mul_nonneg_right hprod hs'
  have hp0 : 0≤zp := by rw [hp]; positivity
  have tmp : zp ≤ s*(H+c)/Y := by
    rw [hp]
    exact div_le_div_of_nonneg_left (mul_nonneg hs'.le (add_nonneg hH hc)) hY
      (le_add_of_nonneg_right hc)
  have hcu : s*c/Y≤8 := by
    apply (div_le_iff₀ hY).2
    rw [he]
    have htc : t*c≤1 := by
      change Q*t≤1 at hqt
      simpa only [mul_comm t Q] using
        (mul_le_mul_of_nonneg_left hcQ ht.le).trans (by simpa only [mul_comm t Q] using hqt)
    nlinarith only [mul_le_mul_of_nonneg_right htc hN.le, hy.1]
  have hzup : zp≤zo+8 := by
    rw [ho]
    exact tmp.trans (by rw [mul_add,add_div]; exact add_le_add_right hcu _)
  have hzrel : zo≤9*zp := by
    have hcc := hcQ.trans hQN
    have hcY : Y+c≤9*Y := by linarith only [hcc,hy.1]
    have h1 := mul_le_mul_of_nonneg_left hcY hp0
    have h2 : zp*(Y+c) = s*(H+c) := (eq_div_iff hYr.ne').mp hp
    rw [h2] at h1
    have h3 := mul_nonneg hs'.le hc
    rw [ho]
    exact (div_le_iff₀ hY).2 (by nlinarith only [h1,h3])
  change 0≤zp ∧ zp≤8*(t*B n d)+8 ∧ t*B n d≤72*zp+648*zp^2
  have h4 := pow_le_pow_left₀ bnd.1 hzrel 2
  exact ⟨hp0, by linarith [bnd.2.1], by nlinarith only [bnd.2.2, hzrel, h4]⟩

end VolumePaper.MatchedRay
