import VolumePaper.FixedEndPairFortyFive

namespace VolumePaper.FixedEnd.PairLocal
open VolumePaper.Model VolumePaper.PairEnd
noncomputable section

/-- The repeated balanced physical frame supplies the sharp lower side in
the exceptional five-row dimension as well. -/
theorem balanced_five_frame_lower : (9+Real.sqrt 17)/2≤B 5 2 := by
  have H := balanced_physical_frame_lower (n:=5) (by decide)
  have p : singletonCount 5=1 := by decide
  have h : doubleCount 5=2 := by decide
  rw [balancedFrameRoot,h,p] at H
  have sc : Real.sqrt (17/25)=Real.sqrt 17/5 := by
    rw [show (17/25:ℝ)=17/(5:ℝ)^2 by norm_num,
      Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ)≤5)]
  norm_num only [Nat.cast_ofNat,Nat.cast_one,occupancyRoot] at H
  rw [sc] at H
  linarith only [H]

end
end VolumePaper.FixedEnd.PairLocal
