import VolumePaper.PairEndDirectRoundedBracket
import VolumePaper.PairEndOriginalFour

namespace VolumePaper.PairEnd
open VolumePaper.Model

/-- In the compact branch the uniform ratio surplus covers the exact rounded
    correction for all tail counts starting at 149. -/
theorem rounded_compact_onset {m : ℕ} (hm : 149 ≤ m) :
    (7:ℝ)/9 + 2 / (9 * (roundedTailCount m : ℝ)) < 7/9 + 3/2000 := by
  have large : 149 ≤ roundedTailCount m :=
    hm.trans (rounded_tail_count_bounds (by omega : 1≤m)).1
  have h : (149:ℝ) ≤ (roundedTailCount m : ℝ) := by exact_mod_cast large
  apply add_lt_add_right
  apply (div_lt_iff₀ (by linarith only [h])).mpr
  linarith only [h]

/-- The sharp four-dimensional theorem implies the strict rounded bracket. -/
theorem rounded_four_lower : (7:ℝ)/9 + 2/(9*(roundedTailCount 2 : ℝ)) < C 4 2 := by
  rw [unrestricted_four_sharp]
  have s := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have p := Real.sqrt_nonneg (5:ℝ)
  norm_num [roundedTailCount]
  nlinarith only [s,p]

end VolumePaper.PairEnd
