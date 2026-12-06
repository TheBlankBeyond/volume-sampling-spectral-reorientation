import VolumePaper.PairEndDirectFinite
import VolumePaper.PairEndDirectMean
import VolumePaper.PairEndDirectSharpLoads

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The finite large-head protector on the original positive ordered spectrum.
Includes both a uniform strict gap and the sharp linear tail gain with a
bounded quadratic remainder. -/
theorem direct_large_pair_gap {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i) (order : Antitone v)
    (mass : (∑j : Fin (m+1),v (j.natAdd 2))=1) (hb : 21≤v ((Fin.last 1).castAdd (m+1))) :
    let b := v ((Fin.last 1).castAdd (m+1))
    let A := v ((0 : Fin (m+1)).natAdd 2)
    (2/7-6/b)*A+(b-20)/(18*b*(b+1))≤x v 2-7/9*y v 2 ∧
    7/3+2*A/3-8*A^2-(10/9+6*A)/b≤x v 2 ∧ 7/9<rho v 2 := by
  let A := v ((0 : Fin (m+1)).natAdd 2)
  let b := v ((Fin.last 1).castAdd (m+1))
  have ap : 0<A := vp _
  have bp : 0<b := vp _
  have a1 : A≤1 := (single_le_sum (s:=univ) (fun i _ => (vp (i.natAdd 2)).le) (mem_univ 0)).trans_eq mass
  have head (j : Fin 2) : b≤v (j.castAdd (m+1)) := order (by
    change j.val≤1; have := j.isLt; omega)
  have tail (j : Fin m) : v (j.succ.natAdd 2)≤A := order (by change 2+0≤2+(j.val+1); omega)
  obtain ⟨Y,z,range,total,_,zp,root,lower⟩ := cyclic_direct_physical_floor (r:=2) (by decide) v vp order
    mass b A bp head ap.le tail le_rfl
  norm_num at range total lower
  obtain ⟨gain,η⟩ := three_load_root Y A z range ap.le zp total root
  have sharp := three_load_sharp_linear Y A z range ap.le zp total root
  let g := max 0 (1/3-A)
  have gr : max 0 ((1-A-2*A)/3)=g := by congr 1; dsimp [g]; ring
  rw [gr] at lower
  have num := two_head_square_budget A (1+z) ap.le a1 (by linarith) (by linarith)
  change (1+z-g)^2+g^2+A*(1+z)≤10/9+6*A at num
  have rep : 1+(1+z)-(10/9+6*A)/b≤
      b+(∑i : Fin (m+1),if 2 ≤ i.val then v (i.natAdd 2) else 0) := by
    have ss : 0≤∑i : Fin (m+1),if 2 ≤ i.val then v (i.natAdd 2) else 0 :=
      sum_nonneg (fun i _ => by split_ifs <;> first | exact (vp _).le | exact le_rfl)
    have loss : 0≤(10/9+6*A)/b := by positivity
    linarith only [η,hb,a1,ss,loss]
  have cross := sub_le_sub_left (div_le_div_of_nonneg_right num bp.le) (1+(1+z))
  have xlow : 1+(1+z)-(10/9+6*A)/b≤x v 2 := by
    rcases lower with H|H
    · exact rep.trans H
    · linarith only [cross,H]
  have yhigh := direct_normalized_mean (r:=1) v vp mass
  norm_num at yhigh
  change y v 2≤3*(b+1/2)/(b+1) at yhigh
  have first : (2/7-6/b)*A+(b-20)/(18*b*(b+1))≤x v 2-7/9*y v 2 := by
    have eq : (2/7-6/b)*A+(b-20)/(18*b*(b+1))=
        7/3+2*A/7-(10/9+6*A)/b-7/9*(3*(b+1/2)/(b+1)) := by
      field_simp [bp.ne',show b+1≠0 by linarith]
      ring
    rw [eq]
    linarith only [xlow,gain,yhigh]
  refine ⟨first,by linarith only [xlow,sharp],?_⟩
  have α : 0≤2/7-6/b := sub_nonneg.mpr ((div_le_iff₀ bp).mpr (by linarith only [hb]))
  have strict : 0<(b-20)/(18*b*(b+1)) := div_pos (by linarith only [hb]) (by positivity)
  exact (lt_div_iff₀ (universal_y_positive (by omega : 2<2+(m+1)) v vp)).mpr
    (by linarith only [first,mul_nonneg α ap.le,strict])

end
end VolumePaper.PairEnd
