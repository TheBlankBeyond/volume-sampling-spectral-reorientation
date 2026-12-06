import VolumePaper.PairEndCounts

namespace VolumePaper.PairEnd
open Filter
open scoped Topology

noncomputable def primaryHalf (p : ℝ) (D : ℕ) := ⌊p*D/6⌋₊

theorem primary_half_fits {p : ℝ} (hp : 0≤p) (hp' : p≤1) (D : ℕ) :
    3*(2*primaryHalf p D)≤D := by
  have h := Nat.floor_le (show 0≤p*(D:ℝ)/6 by positivity)
  have hd := mul_le_mul_of_nonneg_right hp' (show 0≤(D:ℝ) by positivity)
  change 3*(2*⌊p*D/6⌋₊)≤D
  exact_mod_cast (show (3:ℝ)*(2*⌊p*D/6⌋₊)≤D by linarith only [h,hd])

theorem odd_group_count_limits {p : ℝ} (hp : 0≤p) (D N : ℕ → ℕ)
    (hD : Tendsto D atTop atTop) (hN : Tendsto N atTop atTop)
    (hshare : Tendsto (fun j => (D j:ℝ)/N j) atTop (𝓝 1)) :
    Tendsto (fun j => ((2*primaryHalf p (D j):ℕ):ℝ)/D j) atTop (𝓝 (p/3)) ∧
    Tendsto (fun j => ((2*primaryHalf p (D j)+1:ℕ):ℝ)/N j) atTop (𝓝 (p/3)) := by
  have hd : Tendsto (fun j => (D j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hD
  have hn : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have small := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop hd
  have H : Tendsto (fun j => ((2*primaryHalf p (D j):ℕ):ℝ)/D j) atTop (𝓝 (p/3)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun j => p/3-2/(D j:ℝ)) atTop (𝓝 (p/3)) by simpa using tendsto_const_nhds.sub small)
      (tendsto_const_nhds (x:=p/3))
    · filter_upwards [hd.eventually_gt_atTop 0] with j hj
      have hi := Nat.lt_floor_add_one (p*(D j:ℝ)/6)
      dsimp only [primaryHalf]
      push_cast
      field_simp
      linarith only [hi]
    · filter_upwards [hd.eventually_gt_atTop 0] with j hj
      have hi := Nat.floor_le (show 0≤p*(D j:ℝ)/6 by positivity)
      dsimp only [primaryHalf]
      push_cast
      field_simp
      linarith only [hi]
  refine ⟨H,?_⟩
  have hlim := (H.mul hshare).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn)
  simp only [mul_one,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hd.eventually_gt_atTop 0] with j hj
  push_cast
  field_simp

end VolumePaper.PairEnd
