import VolumePaper.PairEndDirectSecond

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped BigOperators Classical Topology
noncomputable section

/-- Original-scale bounds on both spectral deviations from equality whenever
the second head is at least 54 times the tail. The second inequality retains
the exact coefficient of the largest tail atom. -/
theorem large_pair_ratio_reserves {m : ℕ} (v : Fin (2+(m+1)) → ℝ)
    (vp : ∀i,0<v i) (order : Antitone v)
    (large : 54*S₂ v≤v ((Fin.last 1).castAdd (m+1))) :
    let A := v ((0 : Fin (m+1)).natAdd 2)/S₂ v
    let H := S₂ v/v ((Fin.last 1).castAdd (m+1))
    A/6+H/40≤3*(rho v 2-7/9) ∧
    A*(2/3-8*A-6*H)+H/40≤3*(rho v 2-7/9) := by
  let S := S₂ v
  let w := fun i => v i/S
  have mass : S=(∑j : Fin (m+1),v (j.natAdd 2)) := by
    rw [show S=S₂ v from rfl,direct_tail_sum (Nat.le_add_right _ _),sum_beyond_initial]
  have sp : 0<S := mass ▸ sum_pos (fun i _ => vp _) univ_nonempty
  have wp i : 0<w i := div_pos (vp i) sp
  have ord : Antitone w := fun _ _ h => div_le_div_of_nonneg_right (order h) sp.le
  have unit : (∑j : Fin (m+1),w (j.natAdd 2))=1 := by simp only [w,←sum_div,←mass,div_self sp.ne']
  let b := w ((Fin.last 1).castAdd (m+1))
  let A := w ((0 : Fin (m+1)).natAdd 2)
  have bp : 0<b := wp _
  have ap : 0<A := wp _
  have ub : 54≤b := (le_div_iff₀ sp).mpr large
  obtain ⟨rough,sharp,strict⟩ := direct_large_pair_gap w wp ord unit (by linarith : 21≤b)
  change (2/7-6/b)*A+(b-20)/(18*b*(b+1))≤x w 2-7/9*y w 2 at rough
  change 7/3+2*A/3-8*A^2-(10/9+6*A)/b≤x w 2 at sharp
  have yy := direct_normalized_mean (r:=1) w wp unit
  norm_num at yy
  change y w 2≤3*(b+1/2)/(b+1) at yy
  have yup : y w 2≤3 := yy.trans ((div_le_iff₀ (by linarith : 0<b+1)).mpr (by linarith))
  have yposit := universal_y_positive (by omega : 2<2+(m+1)) w wp
  have eq : rho w 2=rho v 2 := by
    have sc : w=fun j => S⁻¹*v j := by funext j; simp [w,div_eq_inv_mul]
    have mean : y (fun j => S⁻¹*v j) 2=S⁻¹*y v 2 := by
      simp only [y,universal_elementary_scale,pow_succ]
      field_simp [sp.ne',(universal_elementary_positive (by omega : 2≤2+(m+1)) v vp).ne']
    rw [sc,rho,physical_maximin_scale (by omega) v vp _ (inv_pos.mpr sp),mean,
      mul_div_mul_left _ _ (inv_ne_zero sp.ne')]
    rfl
  have gap : x w 2-7/9*y w 2≤3*(rho v 2-7/9) := calc
    _ = y w 2*(rho w 2-7/9) := by unfold rho; field_simp [yposit.ne']
    _ ≤ 3*(rho w 2-7/9) := mul_le_mul_of_nonneg_right yup (sub_nonneg.mpr strict.le)
    _ = _ := by rw [eq]
  have hd : b⁻¹/40≤(b-20)/(18*b*(b+1)) := by
    rw [le_div_iff₀ (by positivity)]
    field_simp [bp.ne']
    linarith only [ub]
  have roughc : (1:ℝ)/6≤2/7-6/b := by
    have h : 6/b≤2/7-1/6 := (div_le_iff₀ bp).mpr (by linarith only [ub])
    linarith
  have sharpen : A*(2/3-8*A-6*b⁻¹)+(b-20)/(18*b*(b+1))≤x w 2-7/9*y w 2 := by
    have h : A*(2/3-8*A-6*b⁻¹)+(b-20)/(18*b*(b+1))=
        7/3+2*A/3-8*A^2-(10/9+6*A)/b-7/9*(3*(b+1/2)/(b+1)) := by
      field_simp [bp.ne',show b+1≠0 by linarith]; ring
    rw [h]
    linarith only [sharp,yy]
  change A/6+(S/v ((Fin.last 1).castAdd (m+1)))/40≤_ ∧
    A*(2/3-8*A-6*(S/v ((Fin.last 1).castAdd (m+1))))+(S/v ((Fin.last 1).castAdd (m+1)))/40≤_
  rw [←show b⁻¹=S/v ((Fin.last 1).castAdd (m+1)) from inv_div _ _]
  constructor
  · exact (by linarith only [mul_le_mul_of_nonneg_right roughc ap.le,hd] :
      A/6+b⁻¹/40≤(2/7-6/b)*A+(b-20)/(18*b*(b+1))).trans (rough.trans gap)
  · linarith only [hd,sharpen,gap]

end
end VolumePaper.PairEnd

