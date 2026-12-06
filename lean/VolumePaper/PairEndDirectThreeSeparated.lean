import VolumePaper.PairEndDirectFinite
import VolumePaper.PairEndDirectMean
import VolumePaper.FixedEndHomogeneity
import VolumePaper.UniversalNumerical

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

/-- The actual finite three-head ratio is at least five eighths under the
manuscript threshold. All remaining positive tail weights may vary freely. -/
theorem separated_three_heads_normalized {m : ℕ} (v : Fin (3+(m+1)) → ℝ)
    (vp : ∀i,0<v i) (order : Antitone v) (mass : (∑j : Fin (m+1),v (j.natAdd 3))=1)
    (large : 14≤v ((Fin.last 2).castAdd (m+1))) : 5/8≤rho v 3 := by
  let A := v ((0 : Fin (m+1)).natAdd 3)
  let b := v ((Fin.last 2).castAdd (m+1))
  have ap : 0<A := vp _
  have bp : 0<b := vp _
  have a1 : A≤1 := (single_le_sum (s:=univ) (fun i _ => (vp (i.natAdd 3)).le) (mem_univ 0)).trans_eq mass
  have head (j : Fin 3) : b≤v (j.castAdd (m+1)) := order (by
    change j.val≤2; have := j.isLt; omega)
  have tail (j : Fin m) : v (j.succ.natAdd 3)≤A := order (by change 3+0≤3+(j.val+1); omega)
  obtain ⟨Y,z,range,tot,_,zp,root,lower⟩ := cyclic_direct_physical_floor (r:=3) (by decide) v vp order
    mass b A bp head ap.le tail le_rfl
  norm_num at range tot lower
  obtain ⟨gain,eta⟩ := four_load_root Y A z range ap.le zp tot root
  have bound := three_head_correction ap.le a1 large gain eta
  let g := max 0 (1/4-A)
  have geq : max 0 ((1-A-3*A)/4)=g := by congr 1; dsimp [g]; ring
  rw [geq] at lower
  change 5/2*((b+1/2)/(b+1))≤1+(1+z)-(((1+z)-2*g)^2+2*g^2+A*(1+z))/b at bound
  have rep : 5/2*((b+1/2)/(b+1))≤b+(∑i : Fin (m+1),if 3 ≤ i.val then v (i.natAdd 3) else 0) := by
    have ss : 0≤∑i : Fin (m+1),if 3 ≤ i.val then v (i.natAdd 3) else 0 :=
      sum_nonneg (fun i _ => by split_ifs <;> first | exact (vp _).le | exact le_rfl)
    have rat : (b+1/2)/(b+1)≤1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith only [rat,large,ss]
  have xlow : 5/2*((b+1/2)/(b+1))≤x v 3 := by
    rcases lower with H|H
    · exact rep.trans H
    · linarith only [bound,H]
  have yhigh := direct_normalized_mean (r:=2) v vp mass
  norm_num at yhigh
  change y v 3≤4*(b+1/2)/(b+1) at yhigh
  rw [mul_div_assoc] at yhigh
  apply (le_div_iff₀ (universal_y_positive (by omega : 3<3+(m+1)) v vp)).mpr
  nlinarith only [xlow,yhigh]

/-- The full separated-spectrum improvement of Corollary 5.6 for every
selection count at least three, at original scale before deleting any heads. -/
theorem separated_all_counts (a m : ℕ) (v : Fin (a+(3+(m+1))) → ℝ)
    (vp : ∀i,0<v i) (order : Antitone v)
    (large : 14*(∑j : Fin (m+1),v ((j.natAdd 3).natAdd a))≤v (((Fin.last 2).castAdd (m+1)).natAdd a)) :
    (5/2)/((a:ℝ)+4)≤rho v (a+3) := by
  let d := fun i : Fin (3+(m+1)) => v (i.natAdd a)
  let S := ∑j : Fin (m+1),d (j.natAdd 3)
  let w := fun i => d i/S
  have sp : 0<S := sum_pos (fun j _ => vp _) univ_nonempty
  have dp i : 0<d i := vp _
  have wp i : 0<w i := div_pos (dp i) sp
  have ord : Antitone w := fun _ _ h => div_le_div_of_nonneg_right (order (by simpa using h)) sp.le
  have mass : (∑j : Fin (m+1),w (j.natAdd 3))=1 := by simp only [w,←sum_div,show (∑j : Fin (m+1),d (j.natAdd 3))=S from rfl,div_self sp.ne']
  have cap : 14≤w ((Fin.last 2).castAdd (m+1)) := (le_div_iff₀ sp).mpr large
  have floor := separated_three_heads_normalized w wp ord mass cap
  have scale : rho w 3=rho d 3 := by
    have sc : w=fun j => S⁻¹*d j := by funext j; simp [w,div_eq_inv_mul]
    have h := universal_elementary_positive (by omega : 3≤3+(m+1)) d dp
    have mean : y (fun j => S⁻¹*d j) 3=S⁻¹*y d 3 := by
      simp only [y,universal_elementary_scale,pow_succ]
      field_simp [sp.ne',h.ne']
    rw [sc,rho,physical_maximin_scale (by omega) d dp _ (inv_pos.mpr sp),mean,
      mul_div_mul_left _ _ (inv_ne_zero sp.ne')]
    rfl
  rw [scale] at floor
  have pad := sorted_rho_padding a (3+(m+1)) 3 (by omega) v vp order
  apply le_trans _ pad
  change _≤((3+1:ℝ)/((a:ℝ)+3+1))*rho d 3
  calc
    _ = ((3+1:ℝ)/((a:ℝ)+3+1))*(5/8) := by rw [show (a:ℝ)+3+1=a+4 by ring]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left floor (by positivity)

end
end VolumePaper.PairEnd
