import VolumePaper.MultiEndElementaryFloor

namespace VolumePaper.MultiEnd
open VolumePaper.Model

/-- All three finite estimates of Theorem 8.3 hold without the Gaussian
input on every aspect ratio whenever the smaller physical count is ≤450².
Both the omission and selection games use the actual prescribed spectrum. -/
theorem finite_lower_scale_small_count {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (small : min k m≤450^2) (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) :
    max (Real.sqrt k/(450*(k+1:ℝ))) (1/(2000*Real.sqrt (min k m:ℕ)))≤rho v k ∧
    (16*m<k → 1/(1000*Real.sqrt m)≤rho v k) := by
  have positive : 0<(k:ℝ)+1 := by positivity
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have ksq := Real.sq_sqrt kp.le
  have msq := Real.sq_sqrt mp.le
  have sk := Real.sqrt_pos.mpr kp
  have sm := Real.sqrt_pos.mpr mp
  obtain ⟨basic,first,second⟩ := finite_lower_scale_screen hk hm v hv
  by_cases km : k≤m
  · rw [min_eq_left km] at small ⊢
    have kbound : Real.sqrt (k:ℝ)≤450 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by exact_mod_cast small⟩
    have one : 1≤Real.sqrt (k:ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤k by exact_mod_cast hk)
    have multi := mul_le_mul_of_nonneg_right kbound sk.le
    have sec := second (by rw [min_eq_left km]; nlinarith only [ksq,one,multi])
    exact ⟨max_le (first small) (by simpa [min_eq_left km] using sec),fun impossible=>False.elim (by omega)⟩
  · have mk : m≤k := by omega
    rw [min_eq_right mk] at small ⊢
    have mbound : Real.sqrt (m:ℝ)≤450 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num,by exact_mod_cast small⟩
    have size := mul_le_mul_of_nonneg_right mbound sm.le
    have mroot : (m:ℝ)≤450*Real.sqrt m := by nlinarith only [size,msq]
    have rr := Real.sqrt_le_sqrt (show (m:ℝ)≤k by exact_mod_cast mk)
    have left : Real.sqrt k/(450*(k+1:ℝ))≤1/m := by
      apply (div_le_div_iff₀ (by positivity) mp).mpr
      have p := mul_le_mul_of_nonneg_left (mroot.trans (mul_le_mul_of_nonneg_left rr (by norm_num))) sk.le
      nlinarith only [p,ksq]
    have right : 1/(1000*Real.sqrt (m:ℝ))≤1/m := one_div_le_one_div_of_le mp (by linarith)
    have larger : 1/(2000*Real.sqrt (m:ℝ))≤1/(1000*Real.sqrt (m:ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have omission := elementary_omission_floor hk hm v hv
    exact ⟨max_le (left.trans omission) (larger.trans (right.trans omission)),fun _=>right.trans omission⟩

#print axioms finite_lower_scale_small_count
end VolumePaper.MultiEnd
