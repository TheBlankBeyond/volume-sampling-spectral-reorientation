import VolumePaper.PairEndTerminalOccupancyUpper
import VolumePaper.PairEndTerminalSmallTail
import VolumePaper.PairEndTerminalMediumTail

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The complete unbounded branch of the exact terminal-prefix lower
bound, at the dimension threshold covered by the finite spectral sieve. -/
theorem terminal_large_head_physical {m : ℕ} (hm : 22≤m+1)
    (v : Fin (2+(m+1))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : ∑ j : Fin (m+1), v (j.natAdd 2)=1)
    (big : 54≤v ((Fin.last 1).castAdd (m+1))) :
    (2+normalizedPrefix m)/3<rho v 2 := by
  let b := v ((Fin.last 1).castAdd (m+1))
  let A := v ((0 : Fin (m+1)).natAdd 2)
  let c := (2+normalizedPrefix m)/3
  by_cases sm : A≤7/100
  · exact terminal_low_tail_physical v vp ord mass big sm
  · have up := terminal_high_tail_physical v vp ord mass big (le_of_lt (lt_of_not_ge sm))
    have n := normalizedPrefix_upper m
    have hM : 22≤(m:ℝ)+1 := by exact_mod_cast hm
    have bp : 0<b := vp _
    have py := universal_y_positive (by omega : 2<2+(m+1)) v vp
    have yy := direct_normalized_mean (r:=1) v vp mass
    norm_num at yy
    change y v 2≤3*(b+1/2)/(b+1) at yy
    have u3 : y v 2≤3 := yy.trans ((div_le_iff₀ (by linarith : 0<b+1)).mpr (by linarith))
    have vcc : c-7/9≤1/99 := by
      have low : (2:ℝ)/((m:ℝ)+1)≤2/22 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM
      dsimp [c]
      linarith only [n,low]
    have bound : (c-7/9)*y v 2≤1/33 := by
      have h := mul_le_mul vcc u3 py.le (by norm_num : 0≤(1:ℝ)/99)
      linarith only [h]
    change c<rho v 2
    exact (lt_div_iff₀ py).mpr (by linarith only [up,bound])

#print axioms terminal_large_head_physical
end
end VolumePaper.PairEnd
