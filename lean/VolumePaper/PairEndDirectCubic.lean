import VolumePaper.PairEndDirectLoads

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

/-- The three positive interpolation loads obey the exact cubic. -/
theorem three_load_cubic (Y : Fin 3 → ℝ) (A z : ℝ) (yp : ∀i,0<Y i)
    (zp : 0<z) (mass : ∑i,Y i=1+2*A) (root : ∑i,Y i/(z+2*Y i)=1) :
    z^2*(z+1+2*A)=4*(Y 0*Y 1*Y 2) := by
  have pp (i) : 0<z+2*Y i := by linarith only [yp i,zp]
  simp only [Fin.sum_univ_three] at root mass
  let d i := z+2*Y i
  change Y 0/d 0+Y 1/d 1+Y 2/d 2=1 at root
  have H := congrArg (fun t : ℝ => t*(d 0*d 1*d 2)) root
  change (Y 0/d 0+Y 1/d 1+Y 2/d 2)*(d 0*d 1*d 2)=1*(d 0*d 1*d 2) at H
  rw [add_mul,add_mul,one_mul] at H
  have cancel (i j k : Fin 3) : Y i/d i*(d i*d j*d k)=Y i*d j*d k := by
    rw [←mul_assoc,←mul_assoc,div_mul_cancel₀ _ (pp i).ne']
  rw [cancel 0 1 2,show Y 1/d 1*(d 0*d 1*d 2)=Y 1/d 1*(d 1*d 0*d 2) by ring,
    cancel 1 0 2,show Y 2/d 2*(d 0*d 1*d 2)=Y 2/d 2*(d 2*d 0*d 1) by ring,cancel 2 0 1] at H
  dsimp [d] at H
  nlinarith only [H,congrArg (fun t : ℝ => z^2*t) mass]

private theorem product_box_fixed_sum (x y z l u : ℝ) (lp : 0≤l) (xl : l≤x) (yl : l≤y)
    (zl : l≤z) (xu : x≤u) (yu : y≤u) (zu : z≤u) :
    l*u*(x+y+z-l-u)≤x*y*z := by
  rcases eq_or_lt_of_le (xl.trans xu) with eq|lt
  · have xeq := le_antisymm (xu.trans_eq eq.symm) xl
    have yeq := le_antisymm (yu.trans_eq eq.symm) yl
    have zeq := le_antisymm (zu.trans_eq eq.symm) zl
    rw [xeq,yeq,zeq,←eq]
    ring_nf;exact le_rfl
  · have h₁ := mul_nonneg (mul_nonneg (mul_nonneg (lp.trans lt.le) (sub_nonneg.mpr xl))
      (sub_nonneg.mpr yl)) (sub_nonneg.mpr zl)
    have h₂ := mul_nonneg (mul_nonneg (mul_nonneg lp (sub_nonneg.mpr xu))
      (sub_nonneg.mpr yu)) (sub_nonneg.mpr zu)
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr lt)).mp
    nlinarith only [h₁,h₂]

/-- Clip the three original positive loads down to a prescribed feasible
mass and take their sharp product floor with their common box bounds. -/
theorem three_load_product_floor (Y : Fin 3 → ℝ) (L U w : ℝ) (lp : 0≤L)
    (low : ∀i,L≤Y i) (hi : ∀i,Y i≤U) (lw : 3*L≤w) (wY : w≤∑i,Y i) :
    let l := max L (w-2*U)
    let u := min U (w-2*L)
    l*u*(w-l-u)≤Y 0*Y 1*Y 2 := by
  let W := ∑i,Y i
  have shrink : ∃y : Fin 3 → ℝ,(∑i,y i)=w ∧ (∀i,L≤y i) ∧ ∀i,y i≤Y i := by
    rcases eq_or_lt_of_le (lw.trans wY) with eq|lt
    · exact ⟨Y,le_antisymm (eq.ge.trans lw) wY,low,fun _ => le_rfl⟩
    · let c := (w-3*L)/(W-3*L)
      have den : 0<W-3*L := sub_pos.mpr lt
      have cp : 0≤c := div_nonneg (sub_nonneg.mpr lw) den.le
      have c1 : c≤1 := (div_le_one den).mpr (by linarith only [wY])
      have cd : c*(W-3*L)=w-3*L := div_mul_cancel₀ _ den.ne'
      refine ⟨fun i => L+c*(Y i-L),?_,fun i => le_add_of_nonneg_right (mul_nonneg cp (sub_nonneg.mpr (low i))),?_⟩
      · simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        change 3*L+c*(W-3*L)=w
        linarith only [cd]
      · intro i
        nlinarith only [mul_nonneg (sub_nonneg.mpr c1) (sub_nonneg.mpr (low i))]
  obtain ⟨y,total,lo,small⟩ := shrink
  let l := max L (w-2*U)
  let u := min U (w-2*L)
  have upper i := (small i).trans (hi i)
  rw [Fin.sum_univ_three] at total
  have ly (i : Fin 3) : l≤y i := by
    apply max_le (lo i)
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> linarith only [total,upper 0,upper 1,upper 2]
  have yu (i : Fin 3) : y i≤u := by
    apply le_min (upper i)
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> linarith only [total,lo 0,lo 1,lo 2]
  have h := product_box_fixed_sum (y 0) (y 1) (y 2) l u (lp.trans (le_max_left _ _))
    (ly 0) (ly 1) (ly 2) (yu 0) (yu 1) (yu 2)
  rw [total] at h
  apply h.trans
  exact mul_le_mul (mul_le_mul (small 0) (small 1) (lp.trans (lo 1)) ((lp.trans (lo 0)).trans (small 0)))
    (small 2) (lp.trans (lo 2)) (mul_nonneg (lp.trans (low 0)) (lp.trans (low 1)))

end
end VolumePaper.PairEnd
