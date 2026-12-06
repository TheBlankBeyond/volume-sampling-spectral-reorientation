import VolumePaper.MultiEndNormalize
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

noncomputable def aspectEntropy (x : ℝ) := x*Real.log x-(x-1)*Real.log (x-1)
noncomputable def aspectCoefficient (x : ℝ) := (1-x⁻¹)*Real.sqrt (27/(64*aspectEntropy x))
noncomputable def universalCoefficient := sSup (aspectCoefficient '' Set.Ioi 1)

theorem entropy_decomposition {x : ℝ} (hx : 1<x) :
    aspectEntropy x=Real.log x+(x-1)*Real.log (x/(x-1)) := by
  rw [aspectEntropy,Real.log_div (by linarith) (by linarith)]
  ring

theorem entropy_floor {x : ℝ} (hx : 1<x) :
    0<1-x⁻¹ ∧ 1-x⁻¹≤Real.log x ∧ Real.log x≤aspectEntropy x := by
  have xp : 0<x := by linarith
  have den : 0<x-1 := by linarith
  have ratio : 1≤x/(x-1) := (one_le_div den).mpr (by linarith)
  refine ⟨sub_pos.mpr ((inv_lt_one₀ xp).mpr hx),Real.one_sub_inv_le_log_of_pos xp,?_⟩
  rw [entropy_decomposition hx]
  exact le_add_of_nonneg_right (mul_nonneg den.le (Real.log_nonneg ratio))

theorem coefficient_square {x : ℝ} (hx : 1<x) :
    0<aspectCoefficient x ∧ (aspectCoefficient x)^2*aspectEntropy x=(1-x⁻¹)^2*(27/64) ∧
    (aspectCoefficient x)^2≤1-x⁻¹ := by
  obtain ⟨u,log,ent⟩ := entropy_floor hx
  have eh := u.trans_le (log.trans ent)
  have ep : 0<27/(64*aspectEntropy x) := by positivity
  have factor := Real.sq_sqrt ep.le
  have eq : (aspectCoefficient x)^2*aspectEntropy x=(1-x⁻¹)^2*(27/64) := by
    rw [aspectCoefficient,mul_pow,factor]
    field_simp
  refine ⟨mul_pos u (Real.sqrt_pos.mpr ep),eq,?_⟩
  apply le_of_mul_le_mul_right (a:=aspectEntropy x) _ eh
  rw [eq]
  have pair := mul_le_mul_of_nonneg_left (log.trans ent) u.le
  nlinarith only [pair,sq_nonneg (1-x⁻¹)]

/-- Rational certificate at integer aspect six for the manuscript's
numerical lower threshold, evaluated by proven logarithm remainder bounds. -/
theorem coefficient_six : (32919:ℝ)/100000<aspectCoefficient 6 := by
  have l2 := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 6
  have l32 := Real.log_div_le_sum_range_add (x:=1/5) (by norm_num) (by norm_num) 4
  have l65 := Real.log_div_le_sum_range_add (x:=1/11) (by norm_num) (by norm_num) 3
  norm_num [sum_range_succ] at l2 l32 l65
  have six : Real.log 6=Real.log (3/2)+2*Real.log 2 := by
    rw [show (6:ℝ)=(3/2)*2^2 by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  have ent := entropy_decomposition (by norm_num : (1:ℝ)<6)
  norm_num only [show (6:ℝ)-1=5 by norm_num] at ent
  have upper : aspectEntropy 6<27035/10000 := by linarith
  obtain ⟨pos,eq,_⟩ := coefficient_square (by norm_num : (1:ℝ)<6)
  by_contra! small
  have mult := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le small 2)
    (show 0≤aspectEntropy 6 from (entropy_floor (by norm_num : (1:ℝ)<6)).2.2.trans' (Real.log_nonneg (by norm_num)))
  have score := mul_lt_mul_of_pos_left upper (show 0<((32919:ℝ)/100000)^2 by norm_num)
  norm_num at eq mult score
  linarith

theorem coefficient_universal_lower : (32919:ℝ)/100000<universalCoefficient := by
  apply coefficient_six.trans_le
  apply le_csSup _ (show aspectCoefficient 6 ∈ aspectCoefficient '' Set.Ioi 1 from ⟨6,by norm_num,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨lo,_,hi⟩ := coefficient_square hx
  have inv : 0≤x⁻¹ := inv_nonneg.mpr (by change 1<x at hx; linarith)
  nlinarith only [lo,hi,inv,sq_nonneg (aspectCoefficient x-1)]

#print axioms coefficient_six
#print axioms coefficient_universal_lower
end VolumePaper.MultiEnd
