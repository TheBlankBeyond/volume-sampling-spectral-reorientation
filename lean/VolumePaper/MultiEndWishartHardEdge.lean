import VolumePaper.MultiEndWishartMeshBands

namespace VolumePaper.MultiEnd
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-- The microscopic one-sided inverse-Wishart deviation rate for genuine
real iid Gaussian arrays with every sub-square-root rectangular excess.
The all-slack eventual exponential estimate is equivalent to the
limsup upper rate bound, without an artificial log(0) convention. -/
theorem gaussian_inverse_trace_hard_edge {r s : ℕ→ℕ} (grow : Tendsto r atTop atTop)
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (r n)) atTop (𝓝 0))
    {H : ℕ→ℝ} {h z : ℝ} (hp : 0<h) (hl : Tendsto H atTop (𝓝 h)) (slack : -27/(64*h^2)<z) :
    ∀ᶠn in atTop,standardArray (s n+r n) (r n) (smallRawTrace (s n+r n) (r n) (H n*sqrt (r n)))≤
      ENNReal.ofReal (exp ((r n:ℝ)*z)) := by
  classical
  let l := 3/(2*h)
  let θ := l^4*(3/l-h)/6
  have lp : 0<l := by simp only [l]; positivity
  have pos : 0<3/l-h := by dsimp [l]; field_simp; positivity
  have tp : 0<θ := by dsimp only [θ]; positivity
  obtain ⟨J,jp,cap⟩ := exists_cut_for_mesh hp slack
  let S := Ico J (J^2)
  let α (c : S) := cubeStart J c.val
  let β (c : S) := cubeEnd J c.val
  let g (c : S) := cubeRate l J c.val
  have info (c : S) := cube_band_facts jp c.property
  have gp (c : S) : 0<g c := div_pos lp (pow_pos (info c).1 _)
  have crit : θ*h+∑c : S,fullBandLimit θ (α c) (β c) (g c)<z := by
    apply lt_of_le_of_lt _ cap
    apply add_le_add_right
    rw [Finset.sum_coe_sort S (fun i=>fullBandLimit θ (cubeStart J i) (cubeEnd J i) (cubeRate l J i))]
    exact cubic_mesh_band_bound jp lp tp.le
  have lim := (tendsto_const_nhds (x:=θ*h)).add
    (tendsto_finset_sum univ (fun (c:S) _=>band_truncation_limit (θ:=θ) (α:=α c) (β:=β c) (gp c)))
  obtain ⟨K,ok,Kp⟩ := ((lim.eventually_lt_const crit).and (eventually_gt_atTop (0:ℝ))).exists
  exact gaussian_asymptotic_profile grow ex hl tp.le Kp.le α β g
    (fun c=>⟨(info c).2.2.2.1,(info c).2.2.2.2.1,(info c).2.2.2.2.2⟩) gp
    (fun c v ne=>cube_disjoint jp (fun h=>ne (Subtype.ext h))) ok

#print axioms gaussian_inverse_trace_hard_edge
end VolumePaper.MultiEnd

