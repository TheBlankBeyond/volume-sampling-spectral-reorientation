import VolumePaper.MultiEndCoefficient

namespace VolumePaper.MultiEnd
open Filter Set
open scoped Topology

theorem entropy_derivative {x : ℝ} (hx : 1<x) :
    HasDerivAt aspectEntropy (Real.log (x/(x-1))) x := by
  have xp : 0<x := by linarith
  have xm : 0<x-1 := by linarith
  have id := hasDerivAt_id x
  have sub := id.sub_const 1
  have d := (id.mul (Real.hasDerivAt_log xp.ne')).sub (sub.mul (sub.log xm.ne'))
  apply d.congr_deriv
  rw [Real.log_div xp.ne' xm.ne']
  change 1*Real.log x+x*x⁻¹-(1*Real.log (x-1)+(x-1)*(1/(x-1)))=_
  field_simp
  ring

theorem entropy_tangent {x g : ℝ} (hx : 1<x) (hg : 1<g) :
    aspectEntropy x≤aspectEntropy g+(x-g)*Real.log (g/(g-1)) := by
  have xp : 0<x := by linarith
  have gp : 0<g := by linarith
  have xt : 0<x-1 := by linarith
  have gt : 0<g-1 := by linarith
  let u := x*(g-1)/(g*(x-1))
  have up : 0<u := div_pos (mul_pos xp gt) (mul_pos gp xt)
  have one := Real.log_le_sub_one_of_pos (div_pos xp gp)
  have two := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos up) xt.le
  have logs : aspectEntropy x-aspectEntropy g-(x-g)*Real.log (g/(g-1)) =
      Real.log (x/g)+(x-1)*Real.log u := by
    rw [aspectEntropy,aspectEntropy,Real.log_div gp.ne' gt.ne',Real.log_div xp.ne' gp.ne']
    dsimp only [u]
    rw [Real.log_div (mul_pos xp gt).ne' (mul_pos gp xt).ne',
      Real.log_mul xp.ne' gt.ne',Real.log_mul gp.ne' xt.ne']
    ring
  have cancel : x/g-1+(x-1)*(u-1)=0 := by dsimp [u]; field_simp; ring
  linarith only [one,two,logs,cancel]

/-- The explicitly bounded coefficient supremum is an attained maximum on
the open real aspect range. Its maximizing point satisfies the entropy
stationarity identity used for integer replication. -/
theorem aspect_maximizer :
    ∃g : ℝ,1<g ∧ aspectCoefficient g=universalCoefficient ∧
      (∀x : ℝ,1<x → aspectCoefficient x≤aspectCoefficient g) ∧
      Real.log (g/(g-1))*g*(g-1)=2*aspectEntropy g := by
  classical
  let J := Icc (101/100:ℝ) (Real.exp 10)
  have far : (6:ℝ)≤Real.exp 10 := by linarith only [Real.add_one_le_exp (10:ℝ)]
  have mid : (6:ℝ)∈J := ⟨by norm_num,far⟩
  have con : ContinuousOn aspectCoefficient J := by
    intro x hx
    have xl : 1<x := by have := hx.1; norm_num [J] at this; linarith
    have eh := (entropy_floor xl).1.trans_le ((entropy_floor xl).2.1.trans (entropy_floor xl).2.2)
    have entropyCont := (entropy_derivative xl).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold aspectCoefficient
    fun_prop (disch := first | positivity | exact (by linarith : x≠0) |
      exact (entropy_derivative xl).continuousAt)
  obtain ⟨g,hg,maximal⟩ := isCompact_Icc.exists_isMaxOn ⟨6,mid⟩ con
  have gg : 1<g := by linarith only [show (101/100:ℝ)≤g from hg.1]
  have best (x : ℝ) (hx : 1<x) : aspectCoefficient x≤aspectCoefficient g := by
    by_cases jx : x ∈ J
    · exact maximal jx
    · have lo : x<101/100 ∨ Real.exp 10<x := by
        change ¬(_≤x ∧ x≤_) at jx
        grind
      have score := (coefficient_square hx).2
      have xp : 0<x := by linarith
      have norm : aspectCoefficient x≤3/10 := by
        rcases lo with left | right
        · have rat : (9:ℝ)/10≤x⁻¹ := by
            rw [←one_div]
            apply (le_div_iff₀ xp).mpr
            linarith
          have inv' : (99:ℝ)/100≤x⁻¹ := by
            rw [←one_div]
            apply (le_div_iff₀ xp).mpr
            linarith
          nlinarith only [score.2,inv',sq_nonneg (aspectCoefficient x-3/10)]
        · have large : (10:ℝ)<Real.log x := by rwa [←Real.exp_lt_exp,Real.exp_log xp]
          have ent := (entropy_floor hx).2.2
          have sq := (coefficient_square hx).2.1
          have u := (entropy_floor hx).1
          have inv : 0≤x⁻¹ := inv_nonneg.mpr xp.le
          have b := pow_le_pow_left₀ u.le (show 1-x⁻¹≤1 by linarith) 2
          have e := mul_le_mul_of_nonneg_left (show (10:ℝ)≤aspectEntropy x by linarith) (sq_nonneg (aspectCoefficient x))
          nlinarith only [e,sq,b,sq_nonneg (aspectCoefficient x-3/10)]
      exact norm.trans ((show (3:ℝ)/10≤aspectCoefficient 6 by linarith only [coefficient_six]).trans (maximal mid))
  have sup : universalCoefficient=aspectCoefficient g := by
    change sSup (aspectCoefficient '' Ioi 1)=aspectCoefficient g
    apply le_antisymm
    · apply csSup_le (s:=aspectCoefficient '' Ioi 1) ⟨_,⟨g,gg,rfl⟩⟩
      rintro _ ⟨x,hx,rfl⟩; exact best x hx
    · apply le_csSup (s:=aspectCoefficient '' Ioi 1) ⟨aspectCoefficient g,?_⟩ ⟨g,gg,rfl⟩
      rintro _ ⟨x,hx,rfl⟩; exact best x hx
  refine ⟨g,gg,sup.symm,best,?_⟩
  let F (x : ℝ) := (1-x⁻¹)^2/aspectEntropy x
  have eh := (entropy_floor gg).1.trans_le ((entropy_floor gg).2.1.trans (entropy_floor gg).2.2)
  have gp : 0<g := by linarith
  have rep (x : ℝ) (hx : 1<x) : F x=(64/27)*(aspectCoefficient x)^2 := by
    have e := (entropy_floor hx).1.trans_le ((entropy_floor hx).2.1.trans (entropy_floor hx).2.2)
    apply (div_eq_iff e.ne').mpr
    nlinarith only [(coefficient_square hx).2.1]
  have loc : IsLocalMax F g := by
    filter_upwards [Ioi_mem_nhds gg] with x hx
    rw [rep x hx,rep g gg]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coefficient_square hx).1.le (best x hx) 2) (by norm_num)
  have dg := (((hasDerivAt_id g).inv gp.ne').const_sub 1).pow 2
  have dF := dg.div (entropy_derivative gg) eh.ne'
  have zero := loc.hasDerivAt_eq_zero dF
  change (2*(1-g⁻¹)^(2-1)*(-( -(1:ℝ)/g^2))*aspectEntropy g-
    (1-g⁻¹)^2*Real.log (g/(g-1)))/aspectEntropy g^2=0 at zero
  have u := (entropy_floor gg).1
  norm_num only [Nat.reduceSub,pow_one,neg_neg] at zero
  field_simp at zero
  apply mul_left_cancel₀ (show g-1≠0 by linarith)
  nlinarith only [zero]

#print axioms entropy_tangent
#print axioms aspect_maximizer
end VolumePaper.MultiEnd
