import VolumePaper.PairEndDirectSoulesRays

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Angle and normalized-difference fraction for the two signs of the
binary contrast. Only the group-mass imbalance is used. -/
theorem soules_contrast_angle {b A s t : ℝ} (bp : 0<b) (ap : 0≤A) (a1 : A≤1)
    (sp : 0<s) (tp : 0<t) (norm : s^2+t^2=1) (balance : |s^2-t^2|≤A/(1+2*b)) :
    let δ := 2*b*(1+2*b)/((1+2*b)^2-A^2)
    0≤δ ∧ δ≤1 ∧
    b*((t/s+s/t)/2)^2/((1+2*b)/2)≤δ := by
  let B := 1+2*b
  have pos : 0<B := by dsimp [B];positivity
  have big : 0<B^2-A^2 := by dsimp [B]; nlinarith only [bp,sq_nonneg b,mul_nonneg (show 0≤1+A by linarith) (sub_nonneg.mpr a1)]
  let δ := 2*b*B/(B^2-A^2)
  change 0≤δ ∧ δ≤1 ∧ _≤δ
  refine ⟨div_nonneg (by positivity) big.le,(div_le_one big).mpr ?_,?_⟩
  · dsimp [B];nlinarith only [bp,mul_nonneg (show 0≤1+A by linarith) (sub_nonneg.mpr a1)]
  have bs : |s^2-t^2| * B≤A := (le_div_iff₀ pos).mp balance
  have bs2 := sq_le_sq' ((neg_nonpos.mpr ap).trans (mul_nonneg (abs_nonneg _) pos.le)) bs
  rw [mul_pow,sq_abs] at bs2
  have cap : B^2-A^2≤4*s^2*t^2*B^2 := by
    have z := congrArg (fun q => q^2*B^2) norm
    nlinarith only [z,bs2]
  have expr : (t/s+s/t)/2=1/(2*s*t) := by
    field_simp [sp.ne',tp.ne'];nlinarith only [norm]
  change b*((t/s+s/t)/2)^2/(B/2)≤2*b*B/(B^2-A^2)
  rw [expr,div_le_div_iff₀ (by positivity) big]
  field_simp [sp.ne',tp.ne']
  nlinarith only [cap,mul_le_mul_of_nonneg_left cap bp.le]

end
end VolumePaper.PairEnd

