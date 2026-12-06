import VolumePaper.MultiEndCoefficient
import VolumePaper.MultiEndWishartRowEntropy

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology

theorem haar_aspect_slack {g h : ℝ} (aspect : 1<g) (hp : 0<h) (below : h<aspectCoefficient g) :
    ∃A : ℝ, 0<A ∧ h<(1-g⁻¹)*A ∧ aspectEntropy g<27/(64*A^2) := by
  let τ := 1-g⁻¹
  have tp : 0<τ := (entropy_floor aspect).1
  have ep : 0<aspectEntropy g := tp.trans_le ((entropy_floor aspect).2.1.trans (entropy_floor aspect).2.2)
  let M := sqrt (27/(64*aspectEntropy g))
  have div : h/τ<M := (div_lt_iff₀ tp).mpr (by simpa only [aspectCoefficient,τ,M,mul_comm] using below)
  obtain ⟨A,low,high⟩ := exists_between div
  have ap := (div_pos hp tp).trans low
  refine ⟨A,ap,by simpa [mul_comm] using (div_lt_iff₀ tp).mp low,?_⟩
  have sq : A^2<M^2 := by nlinarith only [mul_pos (sub_pos.mpr high) (add_pos (ap.trans high) ap)]
  have eq : M^2=27/(64*aspectEntropy g) := sq_sqrt (by positivity)
  rw [eq] at sq
  apply (lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos ap))).mpr
  have bound := (lt_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<64) ep)).mp sq
  linarith only [bound]

theorem haar_whitening_aspect_limit {N q : ℕ→ℕ} {g : ℝ} (grow : Tendsto q atTop atTop)
    (aspect : 1<g) (sizes : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g)) (fits : ∀n,q n≤N n) :
    Tendsto (fun n=>((N n:ℝ)-q n-1)/N n) atTop (𝓝 (1-g⁻¹)) := by
  have ngrow : Tendsto N atTop atTop := tendsto_atTop_mono fits grow
  have nr := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ngrow
  have inv : Tendsto (fun n=>(1:ℝ)/N n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop nr
  have div := sizes.inv₀ (show g≠0 by linarith)
  have l := ((tendsto_const_nhds (x:=(1:ℝ))).sub div).sub inv
  simp only [sub_zero] at l
  apply l.congr'
  filter_upwards [grow.eventually_gt_atTop 0,ngrow.eventually_gt_atTop 0] with n pq pn
  have np : (N n:ℝ)≠0 := by exact_mod_cast pn.ne'
  have qp : (q n:ℝ)≠0 := by exact_mod_cast pq.ne'
  field_simp

#print axioms haar_aspect_slack
#print axioms haar_whitening_aspect_limit
end VolumePaper.MultiEnd
