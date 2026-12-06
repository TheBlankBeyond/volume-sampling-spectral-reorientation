import VolumePaper.PairEndThree
import Mathlib.Topology.Order.IntermediateValue

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Common root and positive normalized omitted-direction weights for any
number of occupied groups greater than two. The same weights equalize every
possible missing-group interpolation trace. -/
theorem equalizing_group_loads {m : ℕ} (hm : 2<m) (Y : Fin m → ℝ) (pos : ∀i,0<Y i) :
    ∃ z : ℝ,0<z ∧ (∑i,Y i/(z+2*Y i))=1 ∧
      ∃s : Fin m → ℝ,(∀i,0<s i) ∧ (∑i,s i)=1 ∧
        ∀l,(∑i,Y i*s i)/s l=z+2*Y l := by
  let F := fun x : ℝ => ∑i,Y i/(x+2*Y i)
  let M := ∑i,Y i
  letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have mp : 0<M := sum_pos (fun i _ => pos i) univ_nonempty
  have c : ContinuousOn F (Set.Icc 0 M) := by
    apply continuousOn_finset_sum
    intro i _
    apply continuousOn_const.div (continuousOn_id.add continuousOn_const)
    intro t ht
    exact ne_of_gt (by change 0<t+2*Y i; linarith [ht.1,pos i])
  have f0 : F 0=(m:ℝ)/2 := by
    unfold F
    simp only [zero_add,show ∀i,Y i/(2*Y i)=1/2 by intro i; field_simp [(pos i).ne']]
    simp
    ring
  have bound : F M≤1 := by
    have upper := sum_le_sum (s:=univ) (fun i _ => div_le_div_of_nonneg_left (pos i).le mp
      (by linarith [pos i] : M≤M+2*Y i))
    change F M≤_
    rw [←sum_div,show (∑i,Y i)=M from rfl,div_self mp.ne'] at upper
    exact upper
  have hdim : (2:ℝ)<m := by exact_mod_cast hm
  obtain ⟨z,hz,hF⟩ := intermediate_value_Icc' mp.le c (show (1:ℝ)∈Set.Icc (F M) (F 0) from
    ⟨bound,by rw [f0]; linarith⟩)
  have zp : 0<z := lt_of_le_of_ne hz.1 (by rintro rfl; rw [f0] at hF; linarith)
  let a := fun i => (z+2*Y i)⁻¹
  let S := ∑i,a i
  have ap i : 0<a i := inv_pos.mpr (by linarith [pos i])
  have sp : 0<S := sum_pos (fun i _ => ap i) univ_nonempty
  refine ⟨z,zp,hF,fun i => a i/S,fun i => div_pos (ap i) sp,?_,?_⟩
  · rw [←sum_div,show (∑i,a i)=S from rfl,div_self sp.ne']
  · intro l
    have fact : (∑i,Y i*(a i/S))=(1:ℝ)/S := by
      simp_rw [←mul_div_assoc,←sum_div]
      congr 1
    rw [fact,div_div_div_cancel_right₀ sp.ne']
    simp [a,one_div]

/-- Three-bin root lower and upper endpoint bounds in the direct-pair proof. -/
theorem three_load_root (Y : Fin 3 → ℝ) (A z : ℝ)
    (hY : ∀i,1/3≤Y i ∧ Y i≤1) (ha : 0≤A) (hz : 0<z) (mass : ∑i,Y i=1+2*A)
    (root : ∑i,Y i/(z+2*Y i)=1) :
    1/3+2*A/7≤z ∧ z≤(1+2*A)/3 := by
  have hp i : 0<Y i := by linarith [(hY i).1]
  have stage i : 1/3+(Y i-1/3)/7≤Y i/(1/3+2*Y i) := by
    apply (le_div_iff₀ (by linarith [hp i])).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hY i).1) (sub_nonneg.mpr (hY i).2)]
  have F := sum_le_sum (s:=univ) (fun i _ => stage i)
  simp only [sum_add_distrib,←sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mass] at F
  norm_num at F
  have low : 1/3≤z := by
    by_contra! bad
    have lt := sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin 3))) univ_nonempty
      (fun i _ => div_lt_div_of_pos_left (hp i) (by linarith [hp i]) (by linarith : z+2*Y i<1/3+2*Y i))
    linarith [root]
  have rate i : Y i/(1/3+2*Y i)-Y i/(z+2*Y i)≤(z-1/3)/3 := by
    have a : 0<1/3+2*Y i := by linarith [hp i]
    have b : 0<z+2*Y i := by linarith [hp i]
    have u : 3*Y i≤(1/3+2*Y i)*(z+2*Y i) := by
      nlinarith only [mul_nonneg a.le (sub_nonneg.mpr low),
        mul_nonneg (sub_nonneg.mpr (hY i).1) (show 0≤4*Y i-1/3 by linarith [(hY i).1])]
    rw [div_sub_div _ _ a.ne' b.ne',div_le_iff₀ (mul_pos a b)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr u)]
  have H := sum_le_sum (s:=univ) (fun i _ => rate i)
  simp only [sum_sub_distrib,root,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  norm_num at H
  refine ⟨by linarith,?_⟩
  let u := (1+2*A)/3
  have up : 0<u := by dsimp [u]; positivity
  have tan i : Y i/(z+2*Y i)≤u/(z+2*u)+(Y i-u)*z/(z+2*u)^2 := by
    have a : 0<z+2*Y i := by linarith [hp i]
    have b : 0<z+2*u := by positivity
    field_simp
    apply (div_le_iff₀ (by linarith [hp i] : 0<z+Y i*2)).2
    nlinarith only [mul_nonneg hz.le (sq_nonneg (Y i-u))]
  have G := sum_le_sum (s:=univ) (fun i _ => tan i)
  simp only [sum_add_distrib,←sum_div,←sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,root,mass] at G
  norm_num at G
  have defu : 1+2*A-3*u=0 := by dsimp [u]; ring
  rw [defu,zero_mul,zero_div,add_zero] at G
  have H' := (le_div_iff₀ (by positivity : 0<z+2*u)).mp G
  change z≤u
  linarith

end
end VolumePaper.PairEnd
