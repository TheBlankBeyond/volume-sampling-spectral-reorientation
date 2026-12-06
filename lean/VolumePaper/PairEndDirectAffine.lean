import VolumePaper.PairEndDirectDeterminant

namespace VolumePaper.PairEnd
noncomputable section

theorem determinant_den_pos {b h g η : ℝ} (bp : 0<b) (hp : 0≤h) (gp : 0≤g) (ge : g≤η) :
    0<determinantDenominator b h g η := by
  have t : 0≤determinantT h g η := by
    dsimp [determinantT]
    nlinarith only [gp,ge,mul_nonneg hp gp,mul_nonneg hp (gp.trans ge)]
  unfold determinantDenominator
  positivity

/-- The guarded determinant merit is linear-fractional in the interpolation
trace. Testing its two endpoints proves the same lower bound throughout. -/
theorem determinant_endpoint_interpolation (b h A g u v η K : ℝ) (bp : 0<b)
    (hp : 0≤h) (gp : 0≤g) (gu : g≤u) (ue : u≤η) (ev : η≤v)
    (left : K≤1+determinantMerit b h A g u) (right : K≤1+determinantMerit b h A g v) :
    K≤1+determinantMerit b h A g η := by
  let P (t : ℝ) := determinantNumerator b h A g t-(K-1)*determinantDenominator b h g t
  have step (t : ℝ) (ge : g≤t) : K≤1+determinantMerit b h A g t ↔ 0≤P t := by
    dsimp only [P,determinantMerit]
    rw [←sub_le_iff_le_add',le_div_iff₀ (determinant_den_pos bp hp gp ge),sub_nonneg]
  rw [step _ gu] at left
  rw [step _ (gu.trans (ue.trans ev))] at right
  rw [step _ (gu.trans ue)]
  rcases eq_or_lt_of_le (ue.trans ev) with eq|lt
  · rw [le_antisymm (ev.trans_eq eq.symm) ue]
    exact left
  · have ident : (v-η)*P u+(η-u)*P v=(v-u)*P η := by
      dsimp [P,determinantNumerator,determinantDenominator,determinantT]
      ring
    have lower := add_nonneg (mul_nonneg (sub_nonneg.mpr ev) left) (mul_nonneg (sub_nonneg.mpr ue) right)
    rw [ident] at lower
    exact nonneg_of_mul_nonneg_right lower (sub_pos.mpr lt)

end
end VolumePaper.PairEnd
