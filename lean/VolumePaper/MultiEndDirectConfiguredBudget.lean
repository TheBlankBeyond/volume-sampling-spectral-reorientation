import VolumePaper.MultiEndDirectProbabilityScales
import VolumePaper.MultiEndDirectRankBuffer

namespace VolumePaper.MultiEnd
open Real Filter MeasureTheory VolumePaper.Model
open scoped Topology ENNReal

def DirectMenuReady (N r q K : ℕ) (u c H δ τ : ℝ) : Prop :=
  ∃(e : Fin r ↪ Fin N) (L : ℕ),0<L ∧ L≤q ∧ L≤N-r ∧ 1≤H ∧
    (L:ℝ)*u⁻¹≤(δ/2)*(H-1) ∧
    let p := ENNReal.ofReal (δ/4)
    let z := (2:ℝ≥0∞)^(K*N)*((N.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ))))
    p*haarFrame N r e (someHaarMinor (q:=q) u H)+z<p ∧ z<p

/-- The physical O(1/k) noise price fits both the posterior ridge and
the anisotropic Haar estimate with one fixed set of tolerances. -/
theorem configured_direct_budget {k r q N : ℕ→ℕ} (K : ℕ) (kg : Tendsto k atTop atTop)
    (qg : Tendsto q atTop atTop) (bg : Tendsto (fun n=>N n-r n) atTop atTop) (qr : ∀n,q n≤r n)
    (legal : ∀ᶠn in atTop,r n≤N n) {g h τ δ C M : ℝ} (gt : 1<g)
    (shape : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (originalAspect : Tendsto (fun n=>(N n:ℝ)/k n) atTop (𝓝 g))
    (loss : Tendsto (fun n=>((r n-q n:ℕ):ℝ)/sqrt (q n)) atTop (𝓝 0))
    (sqr : Tendsto (fun n=>sqrt (q n:ℝ)/sqrt (k n:ℝ)) atTop (𝓝 1))
    (cut : ∀ᶠn in atTop,r n≤k n ∧ (k n:ℝ)-r n≤(1+omissionRoot (k n))*M)
    (hp : 0<h) (below : h<aspectCoefficient g) (tp : 0<τ) (dp : 0<δ) (cp : 0<C) (mn : 0≤M) :
    let u (n : ℕ) := (4*(g+1)*C)/omissionRoot (k n)
    ∀ᶠn in atTop,0<u n ∧ 0<C/(k n:ℝ) ∧
      (omissionRoot (k n)/2)⁻¹*(C/k n)≤(u n/N n)/2 ∧
      DirectMenuReady (N n) (r n) (q n) K (u n) (C/k n) (h*sqrt (q n)) δ τ := by
  let N' (n) := max (r n) (N n)
  let e (n) := Fin.castLEEmb (le_max_left (r n) (N n))
  have same : ∀ᶠn in atTop,N' n=N n := legal.mono fun n p=>max_eq_right p
  have shape' : Tendsto (fun n=>(N' n:ℝ)/q n) atTop (𝓝 g) := shape.congr' (same.mono fun n p=>by
    change (N n:ℝ)/q n=(N' n:ℝ)/q n; rw [p])
  let K' := 4*(g+1)*C
  let β := τ/((g+1)*C)
  have gpos : 0<g+1 := by linarith
  have kp : 0<K' := by dsimp [K']; positivity
  have bp : 0<β := div_pos tp (mul_pos gpos cp)
  let y (n) := omissionRoot (k n)
  let u (n) := K'/y n
  have yg := omission_root_grows kg
  have ur : ∀ᶠn in atTop,0<u n := (yg.eventually_gt_atTop 0).mono fun _ p=>div_pos kp p
  have uz : Tendsto u atTop (𝓝 0) := tendsto_const_nhds.div_atTop yg
  have ub := (direct_rank_price_limits kg mn kp cut sqr).2
  have cr : ∀ᶠn in atTop,0<C/(k n:ℝ) := (kg.eventually_gt_atTop 0).mono fun n p=>div_pos cp (Nat.cast_pos.mpr p)
  have count : ∀ᶠn in atTop,(N n:ℝ)≤(g+1)*k n := by
    filter_upwards [originalAspect.eventually_lt_const (by linarith : g<g+1),kg.eventually_gt_atTop 0] with n bound p
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr p)).mp bound).le
  have effective : ∀ᶠn in atTop,β*(N' n:ℝ)≤τ/(C/k n) := by
    filter_upwards [count,same,kg.eventually_gt_atTop 0] with n p eq pos
    rw [eq]
    calc _ ≤ β*((g+1)*k n) := mul_le_mul_of_nonneg_left p bp.le
         _ = _ := by dsimp [β]; field_simp [gpos.ne',cp.ne']
  obtain ⟨L,lp,tests⟩ := direct_probability_scales e (fun n=>le_max_left _ _) qr K qg gt shape' loss ur uz ub
    hp below bp dp cr effective
  filter_upwards [tests,ur,cr,bg.eventually_ge_atTop L,same,count,yg.eventually_gt_atTop 0,
    kg.eventually_gt_atTop 0,qg.eventually_gt_atTop 0,legal] with n test up cpos bf eq nb yp kp' q0 valid
  have small : (y n/2)⁻¹*(C/k n)≤(u n/N n)/2 := by
    have kpos : 0<(k n:ℝ) := Nat.cast_pos.mpr kp'
    have npos : 0<(N n:ℝ) := Nat.cast_pos.mpr (q0.trans_le ((qr n).trans valid))
    change 0<y n at yp
    dsimp only [u,K']
    field_simp
    nlinarith only [nb]
  refine ⟨up,cpos,small,?_⟩
  have enough : L≤N' n-r n := by simpa only [eq] using bf
  have ready : DirectMenuReady (N' n) (r n) (q n) K (u n) (C/k n) (h*sqrt (q n)) δ τ :=
    ⟨e n,L,lp,test.1,enough,test.2.1,test.2.2.1,test.2.2.2⟩
  simpa only [eq,u,K',y] using ready

#print axioms configured_direct_budget
end VolumePaper.MultiEnd
