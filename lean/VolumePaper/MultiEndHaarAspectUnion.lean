import VolumePaper.MultiEndHaarNormalizedMinor
import VolumePaper.MultiEndHaarAspectScales
import VolumePaper.MultiEndWishartRidgeRate

namespace VolumePaper.MultiEnd
open Matrix Finset Filter Real MeasureTheory VolumePaper.Model
open scoped Topology BigOperators ENNReal

def someHaarMinor {N r q : ℕ} (z H : ℝ) : Set (RMat N r) :=
  ⋃ J : ↥(physicalRowChoices N q),haarRowFailure (r:=r) (physicalRowLabels J) N z H

theorem haar_all_finite_ridge {N r q : ℕ} (e : Fin r ↪ Fin N) (qr : q≤r) (nr : r≤N)
    (qp : 0<q) (room : q+1<N) {u h H : ℝ} (up : 0<u) (hp : 0<H) :
    let t := ((N:ℝ)-q-1)/N
    ENNReal.ofReal (1-(t⁻¹*h)/H)*haarFrame N r e (someHaarMinor (q:=q) u h) ≤
      (N.choose q:ℝ≥0∞)*standardArray r q (smallRidgeTrace r q (t*u) H) := by
  classical
  let I := ↥(physicalRowChoices N q)
  let K (J : I) := haarRowFailure (r:=r) (physicalRowLabels J) N u h
  let p := ENNReal.ofReal (1-((((N:ℝ)-q-1)/N)⁻¹*h)/H)
  let ν := haarFrame N r e
  have union := measure_iUnion_le (μ:=ν) K
  rw [tsum_fintype] at union
  apply (mul_le_mul_left' union p).trans
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun J _=>haar_minor_normalized_comparison e (physicalRowLabels J) qr nr qp room up hp (h:=h))).trans_eq
  simp [I,physicalRowChoices]

/-- The robust Haar protection threshold for all unordered q-row minors
at aspect gamma. The relative rectangular surplus and the positive ridge
may follow arbitrary sequences subject to their stated limits. -/
theorem haar_all_minor_aspect {N q s : ℕ→ℕ} (e : ∀n,Fin (s n+q n) ↪ Fin (N n))
    (fit : ∀n,s n+q n≤N n) {g h : ℝ} (grow : Tendsto q atTop atTop) (aspect : 1<g)
    (sizes : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (q n)) atTop (𝓝 0))
    {u : ℕ→ℝ} (positive : ∀ᶠn in atTop,0<u n) (zero : Tendsto u atTop (𝓝 0))
    (hp : 0<h) (below : h<aspectCoefficient g) {ε : ℝ} (tolerance : 0<ε) :
    ∀ᶠn in atTop, haarFrame (N n) (s n+q n) (e n)
      (someHaarMinor (q:=q n) (u n) (h*sqrt (q n))) < ENNReal.ofReal ε := by
  let τ := 1-g⁻¹
  let t (n : ℕ) := ((N n:ℝ)-q n-1)/N n
  have tp : 0<τ := (entropy_floor aspect).1
  have tl : Tendsto t atTop (𝓝 τ) := haar_whitening_aspect_limit grow aspect sizes (fun n=>(Nat.le_add_left _ _).trans (fit n))
  obtain ⟨A,ap,headroom,rate⟩ := haar_aspect_slack aspect hp below
  obtain ⟨B,en,gap⟩ := exists_between rate
  obtain ⟨D,BD,du⟩ := exists_between gap
  have zlim : Tendsto (fun n=>t n*u n) atTop (𝓝 0) := by simpa using tl.mul zero
  have pos := tl.eventually_const_lt tp
  have zn : ∀ᶠn in atTop,0≤t n*u n := (pos.and positive).mono (fun n both=>(mul_pos both.1 both.2).le)
  have single := gaussian_ridge_inverse_trace_hard_edge grow ex zn zlim ap tendsto_const_nhds
    (show -27/(64*A^2)< -D by rw [neg_div]; linarith only [du])
  let p := (1-τ⁻¹*h/A)/2
  have pp : 0<p := by
    have loss : τ⁻¹*h/A<1 := by
      apply (div_lt_one ap).mpr
      rw [←div_eq_inv_mul]
      exact (div_lt_iff₀ tp).mpr (by simpa [τ,mul_comm] using headroom)
    dsimp [p]; linarith
  have pl : Tendsto (fun n=>1-(t n)⁻¹*h/A) atTop (𝓝 (1-τ⁻¹*h/A)) :=
    tendsto_const_nhds.sub (((tl.inv₀ tp.ne').mul_const h).div_const A)
  have pbelow : p<1-τ⁻¹*h/A := by dsimp [p] at *; linarith only [pp]
  have qr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have escape : Tendsto (fun n=>(q n:ℝ)*(B-D)) atTop atBot :=
    qr.atTop_mul_const_of_neg (sub_neg.mpr BD)
  have decay := (Real.tendsto_exp_atBot.comp escape).eventually_lt_const (mul_pos pp tolerance)
  have room : ∀ᶠ n in atTop,q n+1<N n := by
    have inv : Tendsto (fun n=>(1:ℝ)/q n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop qr
    have lim := sizes.sub inv
    simp only [sub_zero] at lim
    filter_upwards [lim.eventually_const_lt aspect,grow.eventually_gt_atTop 0] with n h hn
    have qpos : 0<(q n:ℝ) := by exact_mod_cast hn
    rw [←sub_div] at h
    have out := (lt_div_iff₀ qpos).mp h
    exact_mod_cast (show (q n:ℝ)+1<N n by linarith)
  filter_upwards [single,physical_count_aspect grow aspect sizes en,pl.eventually_const_lt pbelow,
    decay,positive,room,grow.eventually_gt_atTop 0] with n one count pm endRate up rooms qp
  have x : 0<sqrt (q n:ℝ) := sqrt_pos.mpr (by exact_mod_cast qp)
  have finite := haar_all_finite_ridge (e n) (Nat.le_add_left _ _) (fit n) qp rooms up (mul_pos ap x) (h:=h*sqrt (q n))
  have prob : ENNReal.ofReal p ≤ ENNReal.ofReal (1-(t n)⁻¹*(h*sqrt (q n))/(A*sqrt (q n))) := by
    apply ENNReal.ofReal_le_ofReal
    simpa only [←mul_assoc,mul_div_mul_right _ _ x.ne'] using pm.le
  have cnt := ENNReal.ofReal_le_ofReal count
  simp only [ENNReal.ofReal_natCast] at cnt
  have all := (mul_le_mul_right' prob _).trans (finite.trans (mul_le_mul' cnt one))
  have bound : exp ((q n:ℝ)*B)*exp ((q n:ℝ)*(-D)) < p*ε := by
    rw [←exp_add,←mul_add,←sub_eq_add_neg]
    exact endRate
  rw [←ENNReal.ofReal_mul (exp_pos _).le] at all
  have strict := all.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos pp tolerance)).mpr bound)
  rw [ENNReal.ofReal_mul pp.le] at strict
  exact lt_of_mul_lt_mul_left' strict

#print axioms haar_all_minor_aspect
end VolumePaper.MultiEnd
