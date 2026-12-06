import VolumePaper.MultiEndWishartRounding

namespace VolumePaper.MultiEnd
open Finset Filter Real
open scoped BigOperators Topology

noncomputable def bandCut (c : ℝ) (r : ℕ) := ⌊c*(r:ℝ)⌋₊
noncomputable def profileLength (K : ℝ) (r : ℕ) := ⌊K*sqrt r⌋₊
noncomputable def profileCeiling (θ g β : ℝ) (r : ℕ) :=
  ⌈θ/((1-(bandCut β r:ℝ)/r)*g^2)*sqrt r⌉₊

theorem band_cut_limit {r : ℕ→ℕ} (grow : Tendsto r atTop atTop) {c : ℝ} (cn : 0≤c) :
    Tendsto (fun n=>(bandCut c (r n):ℝ)/(r n)) atTop (𝓝 c) :=
  floor_growing_multiple (tendsto_natCast_atTop_atTop.comp grow) cn

theorem profile_length_limit {r : ℕ→ℕ} (grow : Tendsto r atTop atTop) {K : ℝ} (kn : 0≤K) :
    Tendsto (fun n=>(profileLength K (r n):ℝ)/sqrt (r n)) atTop (𝓝 K) :=
  floor_growing_multiple (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)) kn

theorem profile_ceiling_limit {r : ℕ→ℕ} (grow : Tendsto r atTop atTop) {θ g β : ℝ}
    (tn : 0≤θ) (gp : 0<g) (bn : 0≤β) (bl : β<1) :
    Tendsto (fun n=>(profileCeiling θ g β (r n):ℝ)/sqrt (r n)) atTop (𝓝 (θ/((1-β)*g^2))) := by
  have xb := band_cut_limit grow bn
  have R := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp grow
  have X := Real.tendsto_sqrt_atTop.comp R
  have lb : ∀ᶠn in atTop,(bandCut β (r n):ℝ)/(r n)<1 := xb.eventually_lt_const bl
  apply ceil_over_growing_scale X
  · filter_upwards [lb] with n low
    exact mul_nonneg (div_nonneg tn (mul_nonneg (sub_nonneg.mpr low.le) (sq_nonneg _))) (sqrt_nonneg _)
  · have lim := (tendsto_const_nhds (x:=θ)).div (((tendsto_const_nhds (x:=(1:ℝ))).sub xb).mul (tendsto_const_nhds (x:=g^2)))
      (mul_ne_zero (sub_ne_zero.mpr (ne_of_gt bl)) (pow_ne_zero _ gp.ne'))
    apply lim.congr'
    filter_upwards [X.eventually_gt_atTop 0] with n xn
    change 0<sqrt (r n) at xn
    exact (mul_div_cancel_right₀ _ xn.ne').symm

theorem band_cut_monotone {c v : ℝ} (le : c≤v) (r : ℕ) : bandCut c r≤bandCut v r :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))

theorem chosen_moment_covers {r : ℕ} (rp : 0<r) {θ g β : ℝ} (gp : 0<g) :
    (θ*sqrt r)*((1/((r:ℝ)-bandCut β r))/(g/sqrt r)^2)≤profileCeiling θ g β r := by
  have rr : 0<(r:ℝ) := by exact_mod_cast rp
  have xp := sqrt_pos.mpr rr
  have sq := Real.sq_sqrt rr.le
  have den : 1-(bandCut β r:ℝ)/r=((r:ℝ)-bandCut β r)/r := by field_simp
  apply le_trans (le_of_eq ?_) (Nat.le_ceil _)
  dsimp only [profileCeiling]
  rw [den]
  rw [div_pow,sq]
  simp only [div_div_eq_mul_div]
  field_simp <;> ring

#print axioms profile_ceiling_limit
#print axioms chosen_moment_covers
end VolumePaper.MultiEnd

