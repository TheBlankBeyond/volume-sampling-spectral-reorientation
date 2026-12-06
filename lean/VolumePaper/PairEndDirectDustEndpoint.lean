import VolumePaper.PairEndDirectDustOrder

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

theorem dust_atom_monotone {b h A a B : ℝ} (bp : 0<b) (hp : 0≤h) (h1 : h≤1)
    (ap : 0≤a) (aa : a≤A) (order : A≤b) (jp : 0≤B) (mass : A+B≤1) :
    dustQuot b h A B≤dustQuot b h a B := by
  let U := dustU A B
  let V := dustV A B
  let u := dustU a B
  let t := dustV a B
  obtain ⟨u0,u1,v0,vv⟩ := dust_moment_bounds (ap.trans aa) jp mass
  obtain ⟨t0,_,_,_⟩ := dust_moment_bounds ap jp (by linarith : a+B≤1)
  change 0≤U at u0
  change U≤1 at u1
  change 0≤u at t0
  change V≤U^2 at vv
  have vv' : V≤U := by nlinarith only [vv,mul_nonneg u0 (sub_nonneg.mpr u1)]
  have du : 0≤u-U := by
    dsimp [U,u,dustU]
    nlinarith only [mul_nonneg (sub_nonneg.mpr aa) (show 0≤A+a by linarith)]
  have dt : (1-A)*(u-U)≤t-V := by
    dsimp [U,u,V,t,dustU,dustV]
    nlinarith only [mul_nonneg (sq_nonneg (A-a)) (show 0≤A+2*a by linarith)]
  let D := b*(b+1)+h*(b+U)
  let q := dustQuot b h A B
  have dp : 0<D := by dsimp [D]; positivity
  have qeq : q*D=b*(b+U)+h*(b*U+V) := div_mul_cancel₀ _ dp.ne'
  have q1 : q≤1 := by
    apply (div_le_one dp).mpr
    change b*(b+U)+h*(b*U+V)≤b*(b+1)+h*(b+U)
    nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr u1),
      mul_nonneg (mul_nonneg hp bp.le) (sub_nonneg.mpr u1),mul_nonneg hp (sub_nonneg.mpr vv')]
  have coeff : h*q≤b+h*b+h*(1-A) := by
    nlinarith only [mul_le_mul_of_nonneg_left q1 hp,mul_le_mul_of_nonneg_right h1 (ap.trans aa),order,
      mul_nonneg hp bp.le]
  change q≤(b*(b+u)+h*(b*u+t))/(b*(b+1)+h*(b+u))
  rw [le_div_iff₀ (by positivity)]
  dsimp only [D] at qeq
  nlinarith only [qeq,mul_le_mul_of_nonneg_right coeff du,mul_le_mul_of_nonneg_left dt hp]

/-- The checker's chosen upper-mean endpoint is valid for all points of a
feasible box: raise the two head values, and dilute each of the two retained
tail atoms into the residual dust. The enclosure includes zero head ratio. -/
theorem dust_box_endpoint {b C h H A a B j : ℝ}
    (bp : 0<b) (bc : b≤C) (hl : 0≤h) (hH : h≤H) (H1 : H≤1)
    (a0 : 0≤a) (aa : a≤A) (j0 : 0≤j) (jj : j≤B)
    (head : A≤b) (ordered : B≤A) (mass : A+B≤1) :
    dustQuot b H A B≤dustQuot C h a j := by
  have f := dust_heads_monotone bp bc hl hH (a0.trans aa) (j0.trans jj) mass
  have g := dust_atom_monotone (bp.trans_le bc) hl (hH.trans H1) a0 aa (head.trans bc) (j0.trans jj) mass
  have k := dust_atom_monotone (bp.trans_le bc) hl (hH.trans H1) j0 jj ((ordered.trans head).trans bc) a0
    (by linarith : B+a≤1)
  have symm (a b : ℝ) : dustQuot C h a b=dustQuot C h b a := by
    simp only [dustQuot,dustU,dustV];ring
  exact f.trans (g.trans ((symm a B).le.trans (k.trans (symm j a).le)))

end
end VolumePaper.PairEnd

