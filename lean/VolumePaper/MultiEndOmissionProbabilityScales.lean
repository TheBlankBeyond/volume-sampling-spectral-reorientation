import VolumePaper.MultiEndPairingEntropy
import VolumePaper.MultiEndHaarAllDeficits

namespace VolumePaper.MultiEnd
open Real Filter MeasureTheory VolumePaper.Model
open scoped Topology ENNReal

theorem square_haar_eventually_protects {r N : ℕ→ℕ} (e : ∀n,Fin (r n) ↪ Fin (N n))
    (fit : ∀n,r n≤N n) {g h : ℝ} (grow : Tendsto r atTop atTop) (gt : 1<g)
    (aspect : Tendsto (fun n=>(N n:ℝ)/r n) atTop (𝓝 g)) {u : ℕ→ℝ}
    (up : ∀ᶠn in atTop,0<u n) (zero : Tendsto u atTop (𝓝 0)) (hp : 0<h)
    (hc : h<aspectCoefficient g) :
    ∀ᶠn in atTop,haarFrame (N n) (r n) (e n)
      (someHaarMinor (q:=r n) (u n) (h*sqrt (r n)))<1 := by
  let e' (n : ℕ) : Fin (0+r n) ↪ Fin (N n) :=
    (finCongr (Nat.zero_add (r n))).toEmbedding.trans (e n)
  have h₀ := haar_all_minor_aspect (s:=fun _=>0) e' (by simpa using fit) grow gt aspect
    (by simp) up zero hp hc (ε:=1) zero_lt_one
  have cast (N a b : ℕ) (E : a=b) (F : Fin b ↪ Fin N) (z t : ℝ) :
      haarFrame N a ((finCongr E).toEmbedding.trans F) (someHaarMinor (q:=b) z t) =
        haarFrame N b F (someHaarMinor (q:=b) z t) := by subst b; rfl
  filter_upwards [h₀] with n bound
  rw [←cast (N n) (0+r n) (r n) (Nat.zero_add _) (e n)]
  simpa only [ENNReal.ofReal_one,e'] using bound

/-- Choose L once for all row subsets, then obtain the physical rank,
pairing and sharp Haar inputs simultaneously along the original sequence. -/
theorem omission_probability_scales {r N : ℕ→ℕ} (e : ∀n,Fin (r n) ↪ Fin (N n))
    (fit : ∀n,r n≤N n) {g h β δ : ℝ} (grow : Tendsto r atTop atTop) (gt : 1<g)
    (aspect : Tendsto (fun n=>(N n:ℝ)/r n) atTop (𝓝 g)) {u T M : ℕ→ℝ}
    (up : ∀ᶠn in atTop,0<u n) (zero : Tendsto u atTop (𝓝 0))
    (broad : Tendsto (fun n=>u n*sqrt (r n)) atTop atTop)
    (hp : 0<h) (hc : h<aspectCoefficient g) (bp : 0<β) (dp : 0<δ)
    (mp : ∀ᶠn in atTop,0<M n) (mass : ∀ᶠn in atTop,β*(r n:ℝ)≤T n/M n) :
    ∃L : ℕ,0<L ∧ ∀ᶠn in atTop,L≤r n ∧ (L:ℝ)*(u n)⁻¹≤(δ/2)*(h*sqrt (r n)) ∧
      haarFrame (N n) (r n) (e n) (someHaarMinor (q:=r n) (u n) (h*sqrt (r n)))<1 ∧
      (2:ℝ≥0∞)^(N n)*(((r n).choose L:ℝ≥0∞)*
        ENNReal.ofReal (exp (-(δ^2/(128*M n))*((L:ℝ)*T n)))) < ENNReal.ofReal (δ/4) := by
  have card : ∀ᶠn in atTop,(N n:ℝ)≤(g+1)*r n := by
    filter_upwards [aspect.eventually_lt_const (by linarith : g<g+1),grow.eventually_gt_atTop 0] with n b pos
    exact ((div_lt_iff₀ (by exact_mod_cast pos : 0<(r n:ℝ))).mp b).le
  obtain ⟨L,lp,row⟩ := pairing_entropy_eventually grow bp dp card mp mass
  have raw := square_haar_eventually_protects e fit grow gt aspect up zero hp hc
  have ep : 0<(δ/2)*h := mul_pos (by positivity) hp
  refine ⟨L,lp,?_⟩
  filter_upwards [row,raw,up,broad.eventually_ge_atTop ((L:ℝ)/((δ/2)*h))] with n test pass pos num
  refine ⟨test.1,?_,pass,test.2⟩
  rw [←div_eq_mul_inv,div_le_iff₀ pos]
  have hit := (div_le_iff₀ ep).mp num
  linarith only [hit]

#print axioms omission_probability_scales
end VolumePaper.MultiEnd
