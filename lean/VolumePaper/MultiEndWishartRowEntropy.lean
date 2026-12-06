import VolumePaper.MultiEndCoefficient

namespace VolumePaper.MultiEnd
open Finset Filter Real
open scoped Topology BigOperators

/-- Tilting the binomial expansion at a fixed aspect avoids a separate
Stirling approximation for the subset count. -/
theorem physical_choose_entropy {N q : ℕ} (fit : q≤N) {g : ℝ} (aspect : 1<g) :
    (N.choose q : ℝ)≤exp ((N:ℝ)*log g-((N:ℝ)-q)*log (g-1)) := by
  have gp : 0<g := by linarith
  have yp : 0<g-1 := sub_pos.mpr aspect
  have term := Finset.single_le_sum (s:=range (N+1))
    (f:=fun j=> (1:ℝ)^j*(g-1)^(N-j)*(N.choose j:ℝ))
    (fun j _=>by positivity) (show q∈range (N+1) by simp; omega)
  rw [←add_pow,show 1+(g-1)=g by ring] at term
  simp only [one_pow,one_mul] at term
  rw [←Nat.cast_sub fit,exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,exp_log gp,exp_log yp]
  exact (le_div_iff₀ (pow_pos yp _)).mpr (by simpa [mul_comm] using term)

theorem physical_count_aspect {N q : ℕ→ℕ} {g B : ℝ}
    (grow : Tendsto q atTop atTop) (aspect : 1<g)
    (sizes : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g)) (slack : aspectEntropy g<B) :
    ∀ᶠ n in atTop, (Nat.choose (N n) (q n):ℝ)≤exp ((q n:ℝ)*B) := by
  have limit := (sizes.mul_const (log g)).sub ((sizes.sub_const 1).mul_const (log (g-1)))
  change Tendsto (fun n=> (N n:ℝ)/q n*log g-((N n:ℝ)/q n-1)*log (g-1)) atTop (𝓝 (aspectEntropy g)) at limit
  filter_upwards [grow.eventually_gt_atTop 0,sizes.eventually_const_lt aspect,limit.eventually_lt_const slack] with n hp ratio bound
  have qp : 0<(q n:ℝ) := by exact_mod_cast hp
  have fit : q n≤N n := by
    have := (lt_div_iff₀ qp).mp ratio
    exact_mod_cast (show (q n:ℝ)≤N n by linarith)
  apply (physical_choose_entropy fit aspect).trans (exp_le_exp.mpr ?_)
  have t := mul_le_mul_of_nonneg_left bound.le qp.le
  convert t using 1 <;> field_simp

#print axioms physical_count_aspect
end VolumePaper.MultiEnd
