import VolumePaper.FixedMatchedInfima
import VolumePaper.FixedRidgeBounds
import VolumePaper.MatchedComplementMean
import VolumePaper.FixedRiccati

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay Filter
open scoped Topology

theorem fixed_at_small_contrast {d : ℕ} (hd : 0<d) (t : ℕ → ℝ) (ht : ∀ n, 0<t n)
    (hsmall : Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop (𝓝 0)) :
    Tendsto (fun n => fixedPair d n false (t n)) atTop (𝓝 (beta d/(d:ℝ))) ∧
      Tendsto (fun n => fixedPair d n true (t n)) atTop (𝓝 ((1+beta d)/(1+(d:ℝ)))) := by
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB := scaled_basis_tendsto d
  have ht0 : Tendsto t atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall ?_ ?_
    · exact Filter.Eventually.of_forall fun n => (ht n).le
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_mul_of_one_le_left (ht n).le (by exact_mod_cast hn)
  let M (n : ℕ) := (d:ℝ)*((n-d:ℕ)+1)
  let H (n : ℕ) := ridgeMaximum n d (t n)
  let Y (n : ℕ) := logDerivative (meanPolynomial (n-d) d) (t n)
  let c (n : ℕ) := ((n:ℝ)-2*d)/(1+t n)
  have hM : Tendsto (fun n => M n/(n:ℝ)) atTop (𝓝 (d:ℝ)) := by
    have hh : Tendsto (fun n : ℕ => (1-(d:ℝ)/n)+1/(n:ℝ)) atTop (𝓝 1) := by
      have E (a : ℝ) : Tendsto (fun n : ℕ => a/(n:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hN
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (E d)).add (E 1)
    have HH := hh.const_mul (d:ℝ)
    apply (by simpa only [mul_one] using HH :
        Tendsto (fun n : ℕ => (d:ℝ)*((1-(d:ℝ)/n)+1/(n:ℝ))) atTop (𝓝 (d:ℝ))).congr'
    filter_upwards [eventually_ge_atTop (d+1)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    dsimp [M]
    rw [Nat.cast_sub (by omega)]
    field_simp [hn'.ne']
    <;> ring
  have hsmallB : Tendsto (fun n => t n*B n d) atTop (𝓝 0) := by
    apply (by simpa only [zero_mul] using hsmall.mul hB :
       Tendsto (fun n : ℕ => ((n:ℝ)*t n)*(B n d/(n:ℝ))) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    field_simp [hn'.ne']
    <;> ring
  have hsmallM : Tendsto (fun n => t n*M n) atTop (𝓝 0) := by
    apply (by simpa only [zero_mul] using hsmall.mul hM :
       Tendsto (fun n : ℕ => ((n:ℝ)*t n)*(M n/(n:ℝ))) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    field_simp [hn'.ne']
    <;> ring
  have hH : Tendsto (fun n => H n/(n:ℝ)) atTop (𝓝 (beta d)) := by
    have h1 := hB.div ((tendsto_const_nhds (x := (1:ℝ))).add hsmallB) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1) hB ?_ ?_
    · filter_upwards [eventually_ge_atTop (d+1)] with n hn
      have Hh := (ridgeMaximum_near_zero (by omega : d≤n) (ht n)).1
      have hhh := div_le_div_of_nonneg_right Hh (Nat.cast_nonneg n)
      rwa [div_right_comm] at hhh
    · filter_upwards [eventually_ge_atTop (d+1)] with n hn
      exact div_le_div_of_nonneg_right (ridgeMaximum_near_zero (by omega : d≤n) (ht n)).2
        (Nat.cast_nonneg n)
  have hY : Tendsto (fun n => Y n/(n:ℝ)) atTop (𝓝 (d:ℝ)) := by
    have h1 := hM.div ((tendsto_const_nhds (x := (1:ℝ))).add hsmallM) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1) hM ?_ ?_
    · filter_upwards [eventually_ge_atTop (d+1)] with n hn
      have Hh := (matched_mean_near_zero (n-d) d (ht n)).1
      have hhh := div_le_div_of_nonneg_right Hh (Nat.cast_nonneg n)
      change M n/(1+t n*M n)/(n:ℝ)≤Y n/(n:ℝ) at hhh
      rwa [div_right_comm] at hhh
    · exact Filter.Eventually.of_forall fun n =>
        div_le_div_of_nonneg_right (matched_mean_near_zero (n-d) d (ht n)).2 (Nat.cast_nonneg n)
  have hc : Tendsto (fun n => c n/(n:ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => 2*(d:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
    have HH := ((tendsto_const_nhds (x := (1:ℝ))).sub h0).div
      ((tendsto_const_nhds (x := (1:ℝ))).add ht0) (by norm_num)
    apply (by simpa using HH :
       Tendsto (fun n : ℕ => (1-2*(d:ℝ)/n)/(1+t n)) atTop (𝓝 1)).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    dsimp [c]
    field_simp [hn'.ne',show 1+t n≠0 by linarith [ht n]]
  constructor
  · apply (hH.div hY hD.ne').congr'
    filter_upwards [eventually_ge_atTop (d+1)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    simp only [fixedPair,dif_pos (show d≤n by omega),Bool.false_eq_true,if_false]
    rw [rho, matched_numerator _ (by omega) (ht n),
      matched_y_eq (by omega : n-d+d=n) hd _ (ht n)]
    change (H n/(n:ℝ))/(Y n/(n:ℝ))=H n/Y n
    exact div_div_div_cancel_right₀ hn'.ne' _ _
  · apply ((hc.add hH).div (hc.add hY) (by positivity)).congr'
    filter_upwards [eventually_ge_atTop (d+d)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
    simp only [fixedPair,dif_pos (show d≤n by omega),if_true]
    rw [rho,complement_numerator_general hd _ (by omega) (ht n),
      matched_complement_y (by omega : d+(n-d)=n) hd (by omega) _ (ht n),
      matched_y_eq (by omega : n-d+d=n) hd _ (ht n)]
    have hcast : ((n-d:ℕ):ℝ)=(n:ℝ)-d := Nat.cast_sub (by omega)
    rw [hcast,sub_sub,←two_mul]
    change (c n/(n:ℝ)+H n/(n:ℝ))/(c n/(n:ℝ)+Y n/(n:ℝ)) =
      (c n+H n)/(c n+Y n)
    rw [←add_div,←add_div,div_div_div_cancel_right₀ hn'.ne']

end VolumePaper.Design
