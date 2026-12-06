import VolumePaper.MultiEndDirectPatternEntropy
import VolumePaper.MultiEndHaarAspectUnion

namespace VolumePaper.MultiEnd
open Real Filter Finset MeasureTheory VolumePaper.Model
open scoped Topology ENNReal BigOperators

/-- Uniform positive-ridge raw event on near-square rows, with arbitrary
actual feature labels and the original rank parameter. -/
theorem direct_raw_window {N q r : ℕ→ℕ} (e : ∀n,Fin (r n) ↪ Fin (N n))
    (fit : ∀n,r n≤N n) (qr : ∀n,q n≤r n) {g h : ℝ} (grow : Tendsto q atTop atTop)
    (gt : 1<g) (shape : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (loss : Tendsto (fun n=>((r n-q n:ℕ):ℝ)/sqrt (q n)) atTop (𝓝 0))
    {u : ℕ→ℝ} (up : ∀ᶠn in atTop,0<u n) (zero : Tendsto u atTop (𝓝 0))
    (hp : 0<h) (below : h<aspectCoefficient g) :
    ∀ᶠn in atTop,haarFrame (N n) (r n) (e n)
      (someHaarMinor (q:=q n) (u n) (h*sqrt (q n))) < ENNReal.ofReal (1/2) := by
  let s (n) := r n-q n
  have eq (n) : s n+q n=r n := Nat.sub_add_cancel (qr n)
  let e' (n) := (finCongr (eq n)).toEmbedding.trans (e n)
  have raw := haar_all_minor_aspect (s:=s) e' (fun n=>by rw [eq]; exact fit n)
    grow gt shape loss up zero hp below (ε:=1/2) (by norm_num)
  have cast (N q a b : ℕ) (E : a=b) (F : Fin b ↪ Fin N) (z t : ℝ) :
      haarFrame N a ((finCongr E).toEmbedding.trans F) (someHaarMinor (q:=q) z t)=
      haarFrame N b F (someHaarMinor (q:=q) z t) := by subst b; rfl
  filter_upwards [raw] with n h
  rwa [←cast (N n) (q n) _ _ (eq n) (e n)]

/-- One fixed rank L beats the complete pattern menu and the original
unweighted near-square failure event simultaneously. -/
theorem direct_probability_scales {N q r : ℕ→ℕ} (e : ∀n,Fin (r n) ↪ Fin (N n))
    (fit : ∀n,r n≤N n) (qr : ∀n,q n≤r n) (K : ℕ) {g h β τ δ : ℝ}
    (grow : Tendsto q atTop atTop) (gt : 1<g) (shape : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (loss : Tendsto (fun n=>((r n-q n:ℕ):ℝ)/sqrt (q n)) atTop (𝓝 0))
    {u c : ℕ→ℝ} (up : ∀ᶠn in atTop,0<u n) (zero : Tendsto u atTop (𝓝 0))
    (broad : Tendsto (fun n=>u n*sqrt (q n)) atTop atTop)
    (hp : 0<h) (below : h<aspectCoefficient g) (bp : 0<β) (dp : 0<δ)
    (cp : ∀ᶠn in atTop,0<c n) (rank : ∀ᶠn in atTop,β*(N n:ℝ)≤τ/c n) :
    ∃L : ℕ,0<L ∧ ∀ᶠn in atTop,
      L≤q n ∧ 1≤h*sqrt (q n) ∧ (L:ℝ)*(u n)⁻¹≤(δ/2)*(h*sqrt (q n)-1) ∧
      let p := ENNReal.ofReal (δ/4)
      let z := (2:ℝ≥0∞)^(K*N n)*(((N n).choose L:ℝ≥0∞)*
        ENNReal.ofReal (exp (-(δ^2/(128*c n))*((L:ℝ)*τ))))
      p*haarFrame (N n) (r n) (e n) (someHaarMinor (q:=q n) (u n) (h*sqrt (q n)))+z<p ∧ z<p := by
  have ng := tendsto_atTop_mono (fun n=>(qr n).trans (fit n)) grow
  obtain ⟨L,lp,all⟩ := direct_pattern_entropy ng K bp dp
  have raw := direct_raw_window e fit qr grow gt shape loss up zero hp below
  have sqg := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)).const_mul_atTop hp
  have d : 0<(δ/4)*h := by positivity
  refine ⟨L,lp,?_⟩
  filter_upwards [grow.eventually_ge_atTop L,cp,rank,all,raw,up,sqg.eventually_ge_atTop 2,
    broad.eventually_ge_atTop ((L:ℝ)/((δ/4)*h))] with n room cp thick menu pass pos tall far
  change 2≤h*sqrt (q n:ℝ) at tall
  have frac := (div_le_iff₀ d).mp far
  have rank' : (L:ℝ)*(u n)⁻¹≤(δ/2)*(h*sqrt (q n)-1) := by
    rw [←div_eq_mul_inv,div_le_iff₀ pos]
    have mult := mul_le_mul_of_nonneg_right (show (δ/4)*(h*sqrt (q n))≤(δ/2)*(h*sqrt (q n)-1) by
      nlinarith only [mul_le_mul_of_nonneg_left tall dp.le]) pos.le
    nlinarith only [mult,frac]
  refine ⟨room,(by change (1:ℝ)≤_; linarith only [tall]),rank',?_⟩
  let z := (2:ℝ≥0∞)^(K*N n)*(((N n).choose L:ℝ≥0∞)*
    ENNReal.ofReal (exp (-(δ^2/(128*c n))*((L:ℝ)*τ))))
  have rate := menu (Fin (2^(K*N n))) (fun _=>N n) (fun _=>τ) (c n) cp (by simp) (fun _=>le_rfl) (fun _=>thick)
  have small : z<ENNReal.ofReal (δ/8) := by simpa [z] using rate
  have rt : ENNReal.ofReal (δ/8)<ENNReal.ofReal (δ/4) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  refine ⟨?_,small.trans rt⟩
  have left := mul_le_mul_left' pass.le (ENNReal.ofReal (δ/4))
  have ad := ENNReal.add_lt_add_of_le_of_lt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) left small
  apply ad.trans_eq
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

#print axioms direct_probability_scales
end VolumePaper.MultiEnd
