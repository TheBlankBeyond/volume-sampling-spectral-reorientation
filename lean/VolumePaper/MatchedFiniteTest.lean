import VolumePaper.MatchedContrastEstimate
import VolumePaper.MatchedMeanScale

namespace VolumePaper.MatchedRay
open VolumePaper.Model Polynomial

/-- An explicit two-sided comparison at a single strictly positive
contrast, before aspect-ratio comparison with the balanced frame problem. -/
theorem matched_finite_test {n d q : ℕ} (hn : d+q=n) (hd : 1≤d) (hq : d≤q)
    (e : Fin d ↪ Fin n) {t : ℝ} (ht : 0<t) (ht1 : t≤1)
    (hqt : (q:ℝ)*t≤1) (hs : 1≤(d:ℝ)*q*t) :
    let z := Real.sqrt ((d:ℝ)*q*t) * rho (matchedSpectrum e t) q
    0 ≤ z ∧ z ≤ 8*(t*B n d) ∧ t*B n d ≤ 8*z+8*z^2 := by
  let D := (d:ℝ)
  let Q := (q:ℝ)
  let s := Real.sqrt (D*Q*t)
  let N := Real.sqrt (D*Q/t)
  let Y := y (matchedSpectrum e t) q
  let H := ridgeMaximum n d t
  let z := s * rho (matchedSpectrum e t) q
  have hq' : 0<Q := by dsimp [Q]; exact_mod_cast (by omega : 0<q)
  have hd' : 0<D := by dsimp [D]; exact_mod_cast (by omega : 0<d)
  have hN : 0<N := Real.sqrt_pos.2 (div_pos (mul_pos hd' hq') ht)
  have hs' : 0<s := Real.sqrt_pos.2 (mul_pos (mul_pos hd' hq') ht)
  have he : s=t*N := by
    have h := Real.sq_sqrt (show 0≤D*Q*t from (mul_pos (mul_pos hd' hq') ht).le)
    have k := Real.sq_sqrt (show 0≤D*Q/t from (div_pos (mul_pos hd' hq') ht).le)
    change s^2 = _ at h
    change N^2 = _ at k
    have htemp : s^2=(t*N)^2 := by
      rw [mul_pow,k,h]
      field_simp
    nlinarith only [htemp, hs', mul_pos ht hN,
      mul_nonneg (show 0≤s+t*N by positivity) (sq_nonneg (s-t*N))]
  have hy := mean_of_log_curvature hd hq ht ht1 hqt hs (matched_mean_log_curvature q d ht)
  dsimp only at hy
  have hym : Y = (meanPolynomial q d).derivative.eval t / (meanPolynomial q d).eval t :=
    matched_y_eq (by omega) (by omega) e ht
  rw [← hym] at hy
  have hY : 0<Y := (show 0<N/8 by linarith).trans_le hy.1
  have hR : z = s*H/Y := by unfold z rho; rw [matched_numerator e (by omega) ht, mul_div_assoc]
  have hH : 0≤H := by
    unfold H ridgeMaximum
    apply Real.sSup_nonneg
    rintro _ ⟨U,_,rfl⟩
    unfold ridgeMinimum
    apply Real.sInf_nonneg
    rintro _ ⟨J,_,rfl⟩
    change 0 ≤ ProjectorLimit.ridgeCost U J t
    rw [ProjectorLimit.ridgeCost_eq U J ht]
    exact Finset.sum_nonneg (fun i _ => inv_nonneg.mpr
      (add_nonneg ht.le ((ProjectorLimit.gram_posSemidef U J).eigenvalues_nonneg i)))
  have hB := VolumePaper.Ridge.ridgeMaximum_comparison (by omega : 0<d) (by omega : 2*d≤n) ht
  change H ≤ B n d ∧ B n d ≤
    (1+((n:ℝ)-2*D+2)*t)*H + t*(1+t)*H^2 at hB
  have hnon : 0≤z := by rw [hR]; exact div_nonneg (mul_nonneg hs'.le hH) hY.le
  have hEq : z*Y=(t*H)*N := by rw [hR,he,div_mul_cancel₀ _ hY.ne']; ring
  have hzup : z≤8*(t*H) := by
    have hh := mul_le_mul_of_nonneg_left hy.1 hnon
    rw [hEq] at hh
    apply le_of_mul_le_mul_right _ hN
    nlinarith only [hh]
  have hHu : t*H≤2*z := by
    have hh := mul_le_mul_of_nonneg_left hy.2 hnon
    rw [hEq] at hh
    apply le_of_mul_le_mul_right _ hN
    nlinarith only [hh]
  have hA : 1+((n:ℝ)-2*D+2)*t ≤ 4 := by
    have hmul := mul_nonneg hd'.le ht.le
    have hre : (n:ℝ)=D+Q := by dsimp [D,Q]; exact_mod_cast hn.symm
    rw [hre]
    change Q*t≤1 at hqt
    nlinarith only [ht1,hqt,hmul]
  change 0 ≤ z ∧ z ≤ 8*(t*B n d) ∧ t*B n d ≤ 8*z+8*z^2
  refine ⟨hnon, hzup.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hB.1 ht.le) (by norm_num)), ?_⟩
  have hF := mul_le_mul_of_nonneg_left hB.2 ht.le
  have hA' := mul_le_mul_of_nonneg_right hA (mul_nonneg ht.le hH)
  have hA'' := mul_le_mul_of_nonneg_right (show 1+t≤2 by linarith) (sq_nonneg (t*H))
  have hQ' := pow_le_pow_left₀ (mul_nonneg ht.le hH) hHu 2
  nlinarith only [hF,hA',hA'',hHu,hQ']

end VolumePaper.MatchedRay
