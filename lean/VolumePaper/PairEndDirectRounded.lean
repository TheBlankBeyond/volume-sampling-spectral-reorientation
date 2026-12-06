import VolumePaper.PairEndDirectPartition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace VolumePaper.PairEnd.DirectCover
noncomputable section

def realUnit (x : ℤ) : ℝ := (x:ℝ)/(S:ℝ)
theorem fixedScale_pos : 0<(S:ℝ) := by norm_num [S]
@[simp] theorem realUnit_zero : realUnit 0=0 := by simp [realUnit]
@[simp] theorem realUnit_scale : realUnit S=1 := div_self fixedScale_pos.ne'
@[simp] theorem realUnit_add (x y : ℤ) : realUnit (x+y)=realUnit x+realUnit y := by simp [realUnit,add_div]
@[simp] theorem realUnit_sub (x y : ℤ) : realUnit (x-y)=realUnit x-realUnit y := by simp [realUnit,sub_div]
@[simp] theorem realUnit_neg (x : ℤ) : realUnit (-x)= -realUnit x := by simp [realUnit,neg_div]
@[simp] theorem realUnit_min (x y : ℤ) : realUnit (min x y)=min (realUnit x) (realUnit y) := by simp [realUnit,min_div_div_right fixedScale_pos.le]
@[simp] theorem realUnit_max (x y : ℤ) : realUnit (max x y)=max (realUnit x) (realUnit y) := by simp [realUnit,max_div_div_right fixedScale_pos.le]
theorem realUnit_mono {x y : ℤ} (xy : x≤y) : realUnit x≤realUnit y :=
  div_le_div_of_nonneg_right (by exact_mod_cast xy) fixedScale_pos.le
theorem realUnit_pos {y : ℤ} (hp : 0<y) : 0<realUnit y := div_pos (by exact_mod_cast hp) fixedScale_pos
theorem enclosed_real {x : ℝ} {l u : ℤ} (h : encl l u x) : realUnit l≤x ∧ x≤realUnit u := by
  simpa only [encl,realUnit,div_le_iff₀ fixedScale_pos,le_div_iff₀ fixedScale_pos,mul_comm x] using h

theorem rounded_ratio_lower {x y : ℤ} (yp : 0<y) : realUnit (rd x y)≤realUnit x/realUnit y := by
  have h := Int.ediv_mul_le (x*S) yp.ne'
  have cast : ((x*S/y : ℤ):ℝ)*(y:ℝ)≤(x:ℝ)*(S:ℝ) := by exact_mod_cast h
  have pos : 0<(y:ℝ) := by exact_mod_cast yp
  unfold rd realUnit
  rw [div_div_div_cancel_right₀ fixedScale_pos.ne',div_le_div_iff₀ fixedScale_pos pos]
  exact cast

theorem rounded_ratio_upper {x y : ℤ} (yp : 0<y) : realUnit x/realUnit y≤realUnit (ru x y) := by
  have h := rounded_ratio_lower (x:=-x) yp
  have eq : ru x y= -(rd (-x) y) := by simp [ru,rd,updiv]
  rw [eq,realUnit_neg,←neg_le_neg_iff,neg_neg,←neg_div,←realUnit_neg]
  exact h

theorem rounded_product_lower (x y : ℤ) : realUnit (md x y)≤realUnit x*realUnit y := by
  have h := Int.ediv_mul_le (x*y) (show S≠0 by decide)
  have cast : ((x*y/S : ℤ):ℝ)*(S:ℝ)≤(x:ℝ)*(y:ℝ) := by exact_mod_cast h
  unfold md realUnit
  apply (div_le_iff₀ fixedScale_pos).mpr
  apply (le_div_iff₀ fixedScale_pos).mpr at cast
  convert cast using 1 <;> field_simp [fixedScale_pos.ne']

theorem rounded_product_upper (x y : ℤ) : realUnit x*realUnit y≤realUnit (mu x y) := by
  have h := rounded_product_lower (-x) y
  have eq : mu x y= -(md (-x) y) := by simp [mu,md,updiv]
  rw [eq,realUnit_neg,←neg_le_neg_iff,neg_neg,←neg_mul,←realUnit_neg]
  exact h

theorem rounded_divisor_lower (x : ℤ) {y : ℕ} (yp : 0<y) : realUnit (x/(y:ℤ))≤realUnit x/y := by
  have h := Int.ediv_mul_le x (show (y:ℤ)≠0 by exact_mod_cast yp.ne')
  have cast : ((x/(y:ℤ) : ℤ):ℝ)*(y:ℝ)≤(x:ℝ) := by exact_mod_cast h
  apply (le_div_iff₀ (by exact_mod_cast yp : 0<(y:ℝ))).mpr
  rw [realUnit,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right cast fixedScale_pos.le

theorem rounded_divisor_upper (x : ℤ) {y : ℕ} (yp : 0<y) : realUnit x/y≤realUnit (updiv x y) := by
  have h := rounded_divisor_lower (-x) yp
  change realUnit x/y≤realUnit (-((-x)/(y:ℤ)))
  rw [realUnit_neg,←neg_le_neg_iff,neg_neg,←neg_div,←realUnit_neg]
  exact h

end
end VolumePaper.PairEnd.DirectCover

