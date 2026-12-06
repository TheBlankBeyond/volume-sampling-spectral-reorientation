import VolumePaper.MultiEndWishartRoundedBand

namespace VolumePaper.MultiEnd
open Finset Filter Real
open scoped BigOperators Topology

private theorem sqrt_rescale (r : ℕ) (u : ℝ) : (u/sqrt r)*(1/sqrt r)=u/(r:ℝ) := by
  calc
    _ = u*((sqrt (r:ℝ))^2)⁻¹ := by rw [←inv_pow]; ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; rfl

theorem rounded_band_feasible {r s : ℕ→ℕ} (grow : Tendsto r atTop atTop)
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (r n)) atTop (𝓝 0)) {α β K γ θ : ℝ}
    (an : 0≤α) (ab : α<β) (bb : β<1) (kn : 0≤K) (gp : 0<γ) (tn : 0≤θ) :
    ∀ᶠn in atTop,
      let R := r n
      let a := bandCut α R
      let b := bandCut β R
      let l := profileLength K R
      let p := profileCeiling θ γ β R
      a+l≤b ∧ b<R ∧ γ<sqrt R ∧ (l:ℝ)*(s n)/((R:ℝ)-b)≤1 ∧ 2*(p:ℝ)<(R:ℝ)-b := by
  have bn := an.trans ab.le
  have A := band_cut_limit grow an
  have B := band_cut_limit grow bn
  have L := profile_length_limit grow kn
  have P := profile_ceiling_limit grow tn gp bn bb
  have E := inverse_sqrt_dimension grow
  have gap := (tendsto_const_nhds (x:=(1:ℝ))).sub B
  have lt1 := (A.add (L.mul E)).eventually_lt B (by simpa using ab)
  have lt2 := B.eventually_lt_const bb
  have lt3 := ((tendsto_const_nhds (x:=(2:ℝ))).mul (P.mul E)).eventually_lt gap (by simpa using (sub_pos.mpr bb))
  have lt4 := (L.mul ex).eventually_lt gap (by simpa using (sub_pos.mpr bb))
  have grows := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  filter_upwards [lt1,lt2,lt3,lt4,grows.eventually_gt_atTop γ,grow.eventually_gt_atTop 0] with n m1 m2 m3 m4 m5 rp
  let R := r n
  let a := bandCut α R
  let b := bandCut β R
  let l := profileLength K R
  let p := profileCeiling θ γ β R
  have rr : 0<(R:ℝ) := by exact_mod_cast rp
  have xp := Real.sqrt_pos.mpr rr
  have sq := Real.sq_sqrt rr.le
  change (a:ℝ)/R+((l:ℝ)/sqrt R)*(1/sqrt R)<(b:ℝ)/R at m1
  change (b:ℝ)/R<1 at m2
  change 2*(((p:ℝ)/sqrt R)*(1/sqrt R))<1-(b:ℝ)/R at m3
  change ((l:ℝ)/sqrt R)*((s n:ℝ)/sqrt R)<1-(b:ℝ)/R at m4
  rw [sqrt_rescale,←add_div,div_lt_div_iff_of_pos_right rr] at m1
  rw [div_lt_one rr] at m2
  have den : 0<(R:ℝ)-b := sub_pos.mpr m2
  rw [sqrt_rescale,←mul_div_assoc] at m3
  have norm : 1-(b:ℝ)/R=((R:ℝ)-b)/R := by field_simp
  rw [norm,div_lt_div_iff_of_pos_right rr] at m3
  rw [div_mul_div_comm,←pow_two,sq,norm,div_lt_div_iff_of_pos_right rr] at m4
  refine ⟨by exact_mod_cast m1.le,by exact_mod_cast m2,m5,?_,m3⟩
  exact (div_le_one den).mpr m4.le

#print axioms rounded_band_feasible
end VolumePaper.MultiEnd

