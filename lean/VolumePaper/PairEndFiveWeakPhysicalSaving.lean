import VolumePaper.PairEndFiveWeakEnclosures
import VolumePaper.PairEndFiveWeakSaving
import VolumePaper.PairEndFiveTailMean

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model VolumePaper.PairEnd.Cover
open scoped BigOperators Classical
noncomputable section

theorem physical_saving (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (p : State) (eA : p.A=v 2) (eB : p.B=v 3) (eF : p.F=v 4) (big : 21≤v 1) :
    (1+v 1/v 0)*saving p<((2+starZ)/3)*v 1*(3-y v 2) := by
  let a := v 0
  let b := v 1
  let u := threeTailU p.A p.B p.F
  let t := threeTailV p.A p.B p.F
  have po : 0<a := vp _
  have pb : 0<b := vp _
  have h0 : 0<u := by
    dsimp [u,threeTailU]
    positivity [p.ap,p.bp,p.fp]
  have tt : 0<t := mul_pos (mul_pos p.ap p.bp) p.fp
  have sum : v 2+v 3+v 4=1 := by rw [←eA,←eB,←eF];exact p.total
  have ud : p.u=u := by
    dsimp [State.u,u,threeTailU]
    nlinarith only [congrArg (fun x : ℝ => x^2) p.total]
  have upper : u≤1/2 := by rw [←ud];dsimp [State.u];nlinarith only [sq_nonneg p.A,sq_nonneg p.B,sq_nonneg p.F]
  have tcap : t≤u/3 := by
    have a1 : p.A≤1 := by linarith only [p.total,p.bp,p.fp]
    have b1 : p.B≤1 := by linarith only [p.total,p.ap,p.fp]
    have f1 : p.F≤1 := by linarith only [p.total,p.ap,p.bp]
    dsimp only [t,u,threeTailU,threeTailV]
    nlinarith only [mul_le_mul_of_nonneg_left a1 (mul_pos p.bp p.fp).le,
      mul_le_mul_of_nonneg_left b1 (mul_pos p.ap p.fp).le,mul_le_mul_of_nonneg_left f1 (mul_pos p.ap p.bp).le]
  have yh := fiveMean_expansion v vp sum
  rw [←eA,←eB,←eF] at yh
  change y v 2=3*exactPairMeanQuot b (b/a) u t at yh
  have eq : y v 2=3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u)) := by
    rw [yh,exactPairMeanQuot]
    field_simp [po.ne',pb.ne',show (b+1)*a+(b+u)≠0 by positivity,
      show b*(b+1)+b/a*(b+u)≠0 by positivity] <;> ring
  have E := exact_saving a b u t big (ord (by decide)) h0 upper tt.le tcap
  dsimp only at E
  rw [←eq] at E
  have constant : 0<2+starZ := by have h := star_holds.1;norm_num [starI,Cover.val,S] at h;linarith
  have H := mul_lt_mul_of_pos_left E constant
  change (1+b/a)*saving p<((2+starZ)/3)*b*(3-y v 2)
  rw [saving,ud]
  convert H using 1 <;> ring

end
end VolumePaper.PairEnd.FiveWeak
