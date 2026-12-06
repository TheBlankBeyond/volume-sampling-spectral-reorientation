import VolumePaper.MultiEndWishartScalarRate

namespace VolumePaper.MultiEnd
open Filter Real
open scoped Topology

theorem floor_over_growing_scale {X f : ℕ→ℝ} {a : ℝ} (grow : Tendsto X atTop atTop)
    (fn : ∀ᶠ n in atTop,0≤f n) (lim : Tendsto (fun n=>f n/X n) atTop (𝓝 a)) :
    Tendsto (fun n=>(⌊f n⌋₊:ℝ)/X n) atTop (𝓝 a) := by
  have small : Tendsto (fun n=>1/X n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop grow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lim.sub small) lim
  · filter_upwards [grow.eventually_gt_atTop 0] with n xp
    rw [←one_div,←sub_div]
    apply div_le_div_of_nonneg_right _ xp.le
    linarith only [Nat.lt_floor_add_one (f n)]
  · filter_upwards [grow.eventually_gt_atTop 0,fn] with n xp fp
    exact div_le_div_of_nonneg_right (Nat.floor_le fp) xp.le

theorem ceil_over_growing_scale {X f : ℕ→ℝ} {a : ℝ} (grow : Tendsto X atTop atTop)
    (fn : ∀ᶠ n in atTop,0≤f n) (lim : Tendsto (fun n=>f n/X n) atTop (𝓝 a)) :
    Tendsto (fun n=>(⌈f n⌉₊:ℝ)/X n) atTop (𝓝 a) := by
  have small : Tendsto (fun n=>1/X n) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop grow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim (by simpa using lim.add small)
  · filter_upwards [grow.eventually_gt_atTop 0] with n xp
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) xp.le
  · filter_upwards [grow.eventually_gt_atTop 0,fn] with n xp fp
    rw [←one_div,←add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one fp).le xp.le

theorem floor_growing_multiple {X : ℕ→ℝ} (grow : Tendsto X atTop atTop) {c : ℝ} (cn : 0≤c) :
    Tendsto (fun n=>(⌊c*X n⌋₊:ℝ)/X n) atTop (𝓝 c) := by
  apply floor_over_growing_scale grow
  · filter_upwards [grow.eventually_gt_atTop 0] with n xp
    exact mul_nonneg cn xp.le
  · apply tendsto_const_nhds.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with n xp
    rw [mul_div_cancel_right₀ _ xp.ne']

theorem inverse_sqrt_dimension {r : ℕ→ℕ} (grow : Tendsto r atTop atTop) :
    Tendsto (fun n=>1/sqrt (r n)) atTop (𝓝 (0:ℝ)) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow))

#print axioms floor_over_growing_scale
#print axioms ceil_over_growing_scale
end VolumePaper.MultiEnd

