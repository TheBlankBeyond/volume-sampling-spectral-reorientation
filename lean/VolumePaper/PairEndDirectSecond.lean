import VolumePaper.PairEndDirectLarge
import VolumePaper.PairEndDirectEscaping
import VolumePaper.FixedEndLargeTail

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped BigOperators Classical Topology
noncomputable section

/-- The large-second-head lower estimate in the actual ratio and original
spectral scale. The quadratic error is uniform over every subordinate scale. -/
theorem direct_second_pointwise {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (big : 21*S₂ v≤v ((Fin.last 1).castAdd (m+1))) :
    let A := v ((0 : Fin (m+1)).natAdd 2)/S₂ v
    let H := S₂ v/v ((Fin.last 1).castAdd (m+1))
    (7/3+2*A/3-8*A^2-(10/9+6*A)*H)/3≤rho v 2 := by
  let S := S₂ v
  let w := fun i => v i/S
  have mass : S=(∑j : Fin (m+1),v (j.natAdd 2)) := by
    rw [show S=S₂ v from rfl,direct_tail_sum (Nat.le_add_right _ _),sum_beyond_initial]
  have sp : 0<S := mass ▸ sum_pos (fun i _ => vp _) univ_nonempty
  have wp i : 0<w i := div_pos (vp i) sp
  have ord : Antitone w := fun _ _ h => div_le_div_of_nonneg_right (order h) sp.le
  have unit : (∑j : Fin (m+1),w (j.natAdd 2))=1 := by simp only [w,←sum_div,←mass,div_self sp.ne']
  have bpos : 0<w ((Fin.last 1).castAdd (m+1)) := wp _
  have bbig : 21≤w ((Fin.last 1).castAdd (m+1)) := (le_div_iff₀ sp).mpr big
  have lower := (direct_large_pair_gap w wp ord unit bbig).2.1
  have yupper := direct_normalized_mean (r:=1) w wp unit
  norm_num at yupper
  let b := w ((Fin.last 1).castAdd (m+1))
  change y w 2≤3*(b+1/2)/(b+1) at yupper
  have yup : y w 2≤3 := yupper.trans ((div_le_iff₀ (by linarith : 0<b+1)).mpr (by linarith))
  have ypositive := universal_y_positive (by omega : 2<2+(m+1)) w wp
  have basic : x w 2/3≤rho w 2 := div_le_div_of_nonneg_left (universal_x_nonnegative (by omega) w wp) ypositive yup
  have sc : w=fun j => S⁻¹*v j := by funext j; simp [w,div_eq_inv_mul]
  have mean : y (fun j => S⁻¹*v j) 2=S⁻¹*y v 2 := by
    simp only [y,universal_elementary_scale,pow_succ]
    field_simp [sp.ne',(universal_elementary_positive (by omega : 2≤2+(m+1)) v vp).ne']
  have eq : rho w 2=rho v 2 := by
    rw [sc,rho,physical_maximin_scale (by omega) v vp _ (inv_pos.mpr sp),mean,
      mul_div_mul_left _ _ (inv_ne_zero sp.ne')]
    rfl
  rw [eq] at basic
  apply le_trans _ basic
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [show (10/9+6*w ((0 : Fin (m+1)).natAdd 2))/w ((Fin.last 1).castAdd (m+1))=
      (10/9+6*w ((0 : Fin (m+1)).natAdd 2))*(S/v ((Fin.last 1).castAdd (m+1))) by
        rw [div_eq_mul_inv,show (w ((Fin.last 1).castAdd (m+1)))⁻¹=S/v ((Fin.last 1).castAdd (m+1)) from inv_div _ _]] at lower
  exact lower

/-- The two optimal spectral conditions give the full two-term expansion of
the actual maximin ratio for any sequence of positive decreasing spectra. -/
theorem direct_second_sufficiency {m : ℕ → ℕ} (v : ∀j,Fin (2+(m j+1)) → ℝ)
    (vp : ∀j i,0<v j i) (order : ∀j,Antitone (v j))
    (grow : Tendsto (fun j => (m j:ℝ)+1) atTop atTop)
    (tail : Tendsto (fun j => ((m j:ℝ)+1)*(v j ((0 : Fin (m j+1)).natAdd 2)/S₂ (v j))) atTop (𝓝 1))
    (head : Tendsto (fun j => ((m j:ℝ)+1)*(S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1)))) atTop (𝓝 0)) :
    Tendsto (fun j => ((m j:ℝ)+1)*(rho (v j) 2-(7/9+2/(9*((m j:ℝ)+1))))) atTop (𝓝 0) := by
  let M := fun j => (m j:ℝ)+1
  let A := fun j => v j ((0 : Fin (m j+1)).natAdd 2)/S₂ (v j)
  let H := fun j => S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1))
  have mp j : 0<M j := by dsimp [M]; positivity
  have al : Tendsto A atTop (𝓝 0) := (tail.div_atTop grow).congr
    (fun j => by change M j*A j/M j=A j; exact mul_div_cancel_left₀ _ (mp j).ne')
  have hl : Tendsto H atTop (𝓝 0) := (head.div_atTop grow).congr
    (fun j => by change M j*H j/M j=H j; exact mul_div_cancel_left₀ _ (mp j).ne')
  have lowlim : Tendsto (fun j => 2*(M j*A j-1)/9-(8/3)*(M j*A j)*A j-
      (10/9+6*A j)*(M j*H j)/3) atTop (𝓝 0) := by
    convert ((((tail.sub_const 1).const_mul 2).div_const 9).sub (((tail.const_mul (8/3)).mul al))).sub
      ((((tendsto_const_nhds (x:=(10/9:ℝ))).add (al.const_mul 6)).mul head).div_const 3) using 1 <;> norm_num
  have NN j : (3:ℕ)≤2+(m j+1) := by omega
  let N := fun j => 2+(m j+1)
  have ident j : (N j:ℝ)-2=M j := by simp [N,M]
  have upper := direct_second_upper NN v vp order ((tendsto_congr (fun j => (ident j).symm)).mp grow)
    ((tendsto_congr (fun j => show M j*A j=(_-2)*_ by rw [ident]; rfl)).mp tail)
    ((tendsto_congr (fun j => show M j*H j=(_-2)*_ by rw [ident]; rfl)).mp head)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    filter_upwards [lowlim.eventually_const_lt ht,hl.eventually_lt_const (show (0:ℝ)<1/21 by norm_num)] with j small cond
    have pos := vp j ((Fin.last 1).castAdd (m j+1))
    have big : 21*S₂ (v j)≤v j ((Fin.last 1).castAdd (m j+1)) := by
      have h := (div_lt_iff₀ pos).mp cond
      linarith
    have lower := direct_second_pointwise (v j) (vp j) (order j) big
    change (7/3+2*A j/3-8*A j^2-(10/9+6*A j)*H j)/3≤rho (v j) 2 at lower
    apply small.trans_le
    have cancel : M j*(2/(9*M j))=2/9 := by field_simp [(mp j).ne']
    nlinarith only [mul_le_mul_of_nonneg_left lower (mp j).le,cancel]
  · intro t ht
    filter_upwards [upper t ht] with j hj
    rw [show ((2+(m j+1):ℕ):ℝ)-2=M j from ident j] at hj
    exact hj

end
end VolumePaper.PairEnd
