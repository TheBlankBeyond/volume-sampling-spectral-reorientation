import VolumePaper.PairEndDirectRelative
import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

/-- The two leading eigenvalues are left unequal in this exact DPP saving.
The tail following both heads is normalized to mass one. -/
theorem exact_saving (a b u t : ℝ) (bp : 21≤b) (o : b≤a)
    (u0 : 0<u) (u1 : u≤1/2) (t0 : 0≤t) (tu : t≤u/3) :
    let h := b/a
    let y := 3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u))
    (1+h)*(1-u)/(1+2/21+1/(2*(21:ℝ)^2))<b*(3-y)/3 := by
  let h := b/a
  let y := 3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u))
  have bp' : 0<b := by linarith only [bp]
  have ap : 0<a := bp'.trans_le o
  have hp : 0<h := div_pos bp' ap
  have h0 : 0≤h := div_nonneg bp'.le ap.le
  have h1 : h≤1 := (div_le_one ap).mpr o
  have yh : 0<1+h := by linarith only [h0]
  let D := 1+(1+h)/b+h*u/b^2
  have Dp : 0<D := by dsimp [D]; positivity
  have str : D≤1+2/21+1/(2*(21:ℝ)^2) := by
    have b2 : 21^2≤b^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr bp) (show 0≤b+21 by linarith only [bp])]
    have first : (1+h)/b≤(2:ℝ)/21 :=
      (div_le_div_of_nonneg_right (by linarith only [h1]) bp'.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) bp)
    have second : h*u/b^2≤(1/2:ℝ)/(21:ℝ)^2 :=
      (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h1 u0.le).trans (by simpa using u1)) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) b2)
    dsimp [D]
    linarith only [first,second]
  have deq : a*b*D=(b+1)*a+(b+u) := by
    dsimp [D,h]; field_simp [ap.ne',bp'.ne']; ring
  have calcY : b*(3-y)/3=((1+h)*(1-u)+(h/b)*(u-t))/D := by
    dsimp only [y]
    rw [←deq]
    dsimp [h,D] at *
    field_simp [ap.ne',bp'.ne',Dp.ne']
    ring
  change (1+h)*(1-u)/(1+2/21+1/(2*(21:ℝ)^2))<b*(3-y)/3
  rw [calcY]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (mul_nonneg yh.le (by linarith only [u1])) Dp str)
  exact (div_lt_div_iff_of_pos_right Dp).mpr (lt_add_of_pos_right _ (mul_pos (div_pos hp bp')
    (by linarith only [tu,u0])))

end
end VolumePaper.PairEnd.FiveWeak
