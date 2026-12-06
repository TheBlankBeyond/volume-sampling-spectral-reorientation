import VolumePaper.PairEndTerminalSaving

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

/-- Strict comparison with the finite cutoff denominator. Its strictness
    follows from the nonzero squared mass of any finite normalized tail. -/
theorem finite_head_mean_saving (a b R u t U : ℝ) (Rp : 0<R) (bR : R≤b) (ord : b≤a)
    (u0 : 0≤u) (uU : u≤U) (uHalf : u<1/2) (U1 : U<1) (tu : t≤u) :
    let h := b/a
    let y := 3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u))
    3*(1+h)*(1-U)/(1+2/R+1/(2*R^2)) < b*(3-y) := by
  let h := b/a
  let y := 3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u))
  let D := 1+(1+h)/b+h*u/b^2
  let C := 1+2/R+1/(2*R^2)
  have bp := Rp.trans_le bR
  have ap := bp.trans_le ord
  have h0 : 0≤h := div_nonneg bp.le ap.le
  have h1 : h≤1 := (div_le_one ap).mpr ord
  have Dp : 0<D := by dsimp only [D];positivity
  have Cp : 0<C := by dsimp only [C];positivity
  have sq : R^2≤b^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr bR) (add_nonneg bp.le Rp.le)]
  have small : D<C := by
    have p := (div_le_div_of_nonneg_right (show 1+h≤2 by linarith only [h1]) bp.le).trans
      (div_le_div_of_nonneg_left (by norm_num) Rp bR)
    have hu := (mul_le_mul_of_nonneg_right h1 u0).trans_lt (show 1*u<1/2 by simpa using uHalf)
    have s := ((div_lt_div_iff_of_pos_right (by positivity : 0<b^2)).mpr hu).trans_le
      (div_le_div_of_nonneg_left (by norm_num : 0≤(1:ℝ)/2) (by positivity) sq)
    dsimp only [D,C]
    have j : ((1:ℝ)/2)/R^2=1/(2*R^2) := by ring
    linarith only [p,s,j]
  have den : a*b*D=(b+1)*a+(b+u) := by dsimp [D,h]; field_simp [ap.ne',bp.ne'];ring
  have calcY : b*(3-y)=3*((1+h)*(1-u)+(h/b)*(u-t))/D := by
    dsimp only [y]
    rw [←den]
    dsimp [h,D] at *
    field_simp [ap.ne',bp.ne',Dp.ne']
    ring
  change 3*(1+h)*(1-U)/C<b*(3-y)
  rw [calcY]
  have positive : 0<3*(1+h)*(1-U) := by positivity
  refine (div_lt_div_of_pos_left positive Dp small).trans_le ?_
  apply div_le_div_of_nonneg_right _ Dp.le
  nlinarith only [mul_nonneg (div_nonneg h0 bp.le) (sub_nonneg.mpr tu),
    mul_nonneg (show 0≤1+h by linarith only [h0]) (sub_nonneg.mpr uU)]

/-- The two endpoint tests suffice for every intermediate leading ratio,
    since both the saving and the correction bound are affine in it. -/
theorem finite_head_affine (constant linear h : ℝ) (h0 : 0≤h) (h1 : h≤1)
    (atZero : 0≤constant) (atOne : 0≤constant+linear) : 0≤constant+linear*h := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) atZero,mul_nonneg h0 atOne]

theorem finite_head_reconstruct (b R η e lower t y correction saving loss : ℝ)
    (bp : 0<b) (Rp : 0<R) (Rb : R≤b)
    (trLo : lower≤η) (atTarget : t≤lower) (ep : 0<1+t)
    (slack : R*(lower-t)+(1+t)/3*saving≥loss)
    (mean : saving<b*(3-y)) (cov : b*correction≤loss) (base : e=1+η-correction) :
    (1+t)/3*y<e := by
  have gain : R*(lower-t)≤b*(η-t) :=
    mul_le_mul Rb (sub_le_sub_right trLo t) (sub_nonneg.mpr atTarget) bp.le
  have strict := mul_lt_mul_of_pos_left mean (show 0<(1+t)/3 by positivity)
  rw [base]
  apply (mul_lt_mul_iff_right₀ bp).mp
  nlinarith only [gain,slack,strict,cov]

end
end VolumePaper.PairEnd
