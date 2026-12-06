import VolumePaper.FixedEndPairLocalScale
import Mathlib.Topology.Instances.Real.Lemmas

namespace VolumePaper.FixedEnd.PairLocal
open Filter
open scoped Topology

/-- A finite margin certificate for the perturbation of a cross pair.
The constants leave a positive reserve as the limiting difference is 1/36. -/
theorem cross_noise_strict {s t e e0 B M V θ c di dj pi pj ni nj : ℝ}
    (tp : 0<t) (st : s+t=1) (ep : e0+s*t≤e) (bp : 0≤B)
    (mp : 0≤M) (BV : B=V*M) (merit : s*θ-3*c≤e0*V)
    (coef : 16/100≤s*B-θ*M) (cap : 3*c*M≤t/500)
    (left : -(14/100)≤e*pj-θ*dj) (right : -(14/100)≤e*pi-θ*di)
    (ni0 : 0≤ni) (nj0 : 0≤nj) (noise : ni+nj≤(101/100)*t)
    (quad : θ*ni*nj≤t/500) :
    θ*(M+dj*ni+di*nj+ni*nj)<e*(B+pj*ni+pi*nj) := by
  have a := mul_nonneg (sub_nonneg.mpr ep) bp
  have b := mul_le_mul_of_nonneg_right merit mp
  have id₁ := congrArg (fun x : ℝ => e0*x) BV
  have id₂ := congrArg (fun x : ℝ => θ*M*x) st
  have lb : t*(s*B-θ*M)-3*c*M≤e*B-θ*M := by nlinarith only [a,b,id₁,id₂]
  have l := mul_le_mul_of_nonneg_right left ni0
  have r := mul_le_mul_of_nonneg_right right nj0
  have g := mul_le_mul_of_nonneg_left coef tp.le
  nlinarith only [lb,l,r,g,cap,quad,noise,tp]

/-- All choices of nonnegative scaled diagonal noise in a cross pair
have strictly positive merit eventually. Its allocation between the two
rows need not converge. The two noise weights sum to at most (1+o(1))t. -/
theorem eventual_cross_noise {s t e e0 B M V θ c di dj pi pj δ : ℕ→ℝ}
    (st : ∀ᶠ n in atTop,s n+t n=1 ∧ 0<t n ∧ e0 n+s n*t n≤e n ∧
      0≤B n ∧ 0<M n ∧ B n=V n*M n ∧ s n*θ n-3*c n≤e0 n*V n)
    (sl : Tendsto s atTop (𝓝 1)) (tl : Tendsto t atTop (𝓝 0))
    (el : Tendsto e atTop (𝓝 (1/4))) (bl : Tendsto B atTop (𝓝 (2/9)))
    (ml : Tendsto M atTop (𝓝 (1/12))) (θl : Tendsto θ atTop (𝓝 (2/3)))
    (dil : Tendsto di atTop (𝓝 (1/3))) (djl : Tendsto dj atTop (𝓝 (1/3)))
    (pil : Tendsto pi atTop (𝓝 (1/3))) (pjl : Tendsto pj atTop (𝓝 (1/3)))
    (cl : Tendsto (fun n => c n/t n) atTop (𝓝 0)) (δl : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop,∀ ni nj : ℝ,0≤ni → 0≤nj → ni+nj≤(1+δ n)*t n →
      θ n*(M n+dj n*ni+di n*nj+ni*nj)<e n*(B n+pj n*ni+pi n*nj) := by
  have coef := ((sl.mul bl).sub (θl.mul ml)).eventually_const_lt
    (by norm_num : (16/100:ℝ)<1*(2/9)-(2/3)*(1/12))
  have ll := ((el.mul pjl).sub (θl.mul djl)).eventually_const_lt
    (by norm_num : (-(14/100):ℝ)<(1/4)*(1/3)-(2/3)*(1/3))
  have rr := ((el.mul pil).sub (θl.mul dil)).eventually_const_lt
    (by norm_num : (-(14/100):ℝ)<(1/4)*(1/3)-(2/3)*(1/3))
  have small := (((tendsto_const_nhds (x:=(3:ℝ))).mul cl).mul ml).eventually_lt_const
    (by norm_num : (3:ℝ)*0*(1/12)<1/500)
  have tiny := tl.eventually_lt_const (by norm_num : (0:ℝ)<1/1000)
  have dsmall := δl.eventually_lt_const (by norm_num : (0:ℝ)<1/100)
  have th := θl.eventually_lt_const (by norm_num : (2/3:ℝ)<1)
  filter_upwards [st,coef,ll,rr,small,tiny,dsmall,th] with n h a l r b tsmall delta thh
  obtain ⟨sum,tp,ee,bp,mp,bv,mert⟩ := h
  intro ni nj ni0 nj0 nn
  have noise : ni+nj≤(101/100)*t n := nn.trans (mul_le_mul_of_nonneg_right (by linarith) tp.le)
  have c0 : 3*c n*M n≤t n/500 := by
    change 3*(c n/t n)*M n<1/500 at b
    have k := (div_le_iff₀ tp).mp (show 3*c n*M n/t n≤1/500 by
      convert b.le using 1 <;> ring)
    linarith
  have ni1 : ni≤(101/100)*t n := by linarith
  have nj1 : nj≤(101/100)*(1/1000) := by linarith
  have U := mul_le_mul ni1 nj1 nj0 (show 0≤(101/100)*t n by positivity)
  have quad : θ n*ni*nj≤t n/500 := by
    have T := mul_le_mul_of_nonneg_right thh.le (mul_nonneg ni0 nj0)
    nlinarith only [T,U,tp.le]
  exact cross_noise_strict tp sum ee bp mp.le bv mert a.le c0 l.le r.le ni0 nj0 noise quad

end VolumePaper.FixedEnd.PairLocal

