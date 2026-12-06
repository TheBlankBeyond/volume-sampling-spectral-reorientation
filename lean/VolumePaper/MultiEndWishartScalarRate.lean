import VolumePaper.MultiEndCoefficient

namespace VolumePaper.MultiEnd
open Real Filter Set
open scoped Topology

/-- Inverse mean and integrated supporting-line cost for the constrained
square-Wishart equilibrium parameter in the proof companion. -/
noncomputable def wishartInverseMean (u : ℝ) : ℝ := ((u+3)/sqrt (u*(u+2))-1)/2
noncomputable def wishartSupportingCost (u : ℝ) : ℝ := u/2-log (1+u/2)/4
noncomputable def wishartLagrangeParameter (u : ℝ) : ℝ := u*sqrt (u*(u+2))

theorem wishart_parameter_derivatives {u : ℝ} (up : 0<u) :
    let g := sqrt (u*(u+2))
    HasDerivAt wishartInverseMean (-(2*u+3)/(2*g^3)) u ∧
    HasDerivAt wishartSupportingCost ((2*u+3)/(4*(u+2))) u ∧
    (2*u+3)/(4*(u+2))=-(wishartLagrangeParameter u/2)*(-(2*u+3)/(2*g^3)) := by
  let g := sqrt (u*(u+2))
  have gp : 0<g := sqrt_pos.mpr (by positivity)
  have gs : g^2=u*(u+2) := sq_sqrt (by positivity)
  have den : 0<u+2 := by linarith
  have dr := ((hasDerivAt_id u).mul ((hasDerivAt_id u).add_const 2)).sqrt (by positivity : u*(u+2)≠0)
  have db := (((((hasDerivAt_id u).add_const 3).div dr gp.ne').sub_const 1).div_const 2)
  have cu := ((hasDerivAt_id u).div_const 2)
  have de := cu.sub (((cu.const_add 1).log (by positivity : 1+u/2≠0)).div_const 4)
  refine ⟨?_,?_,?_⟩
  · convert db using 1
    dsimp [g] at *
    field_simp
    nlinarith only [gs]
  · convert de using 1
    simp only [id_eq]
    field_simp
    ring
  · dsimp only [wishartLagrangeParameter]
    change (2*u+3)/(4*(u+2))=-(u*g/2)*(-(2*u+3)/(2*g^3))
    rw [pow_succ g 2,gs]
    field_simp <;> norm_num

/-- The parametric cost yields the exact microscopic coefficient
27/64. This scalar endpoint does not assume a random-matrix limit. -/
theorem wishart_parametric_hard_edge :
    Tendsto (fun u : ℝ => wishartInverseMean u^2*wishartSupportingCost u) (𝓝[>] 0) (𝓝 (27/64)) := by
  have right := (self_mem_nhdsWithin : Set.Ioi (0:ℝ)∈𝓝[>] (0:ℝ))
  have mean : Tendsto (fun u : ℝ => wishartInverseMean u^2*u) (𝓝[>] 0) (𝓝 (9/8)) := by
    let F (u : ℝ) := (u+3-sqrt (u*(u+2)))^2/(4*(u+2))
    have cont : ContinuousAt F 0 := by dsimp [F]; fun_prop (disch:=norm_num)
    have ev : (fun u : ℝ => wishartInverseMean u^2*u) =ᶠ[𝓝[>] 0] F := by
      filter_upwards [right] with u up
      change 0<u at up
      have g := sq_sqrt (show 0≤u*(u+2) by positivity)
      have gp : 0<sqrt (u*(u+2)) := sqrt_pos.mpr (by positivity)
      dsimp only [wishartInverseMean,F]
      field_simp
      nlinarith only [g]
    apply Filter.Tendsto.congr' ev.symm
    convert cont.continuousWithinAt.tendsto (s:=Set.Ioi 0) using 1
    norm_num [F]
  have rate : Tendsto (fun u : ℝ=>wishartSupportingCost u/u) (𝓝[>] 0) (𝓝 (3/8)) := by
    let F (u : ℝ) := 1/2-1/(8*(1+u/2))
    have cont : ContinuousAt F 0 := by dsimp [F]; fun_prop (disch:=norm_num)
    have upper : Tendsto F (𝓝[>] 0) (𝓝 (3/8)) := by
      convert cont.continuousWithinAt.tendsto (s:=Set.Ioi 0) using 1
      norm_num [F]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    · filter_upwards [right] with u up
      change 0<u at up
      have lb := Real.log_le_sub_one_of_pos (show 0<1+u/2 by positivity)
      apply (le_div_iff₀ up).mpr
      dsimp only [wishartSupportingCost]
      linarith only [lb]
    · filter_upwards [right] with u up
      change 0<u at up
      apply (div_le_iff₀ up).mpr
      have pos : 0<1+u/2 := by positivity
      have lb := Real.one_sub_inv_le_log_of_pos pos
      dsimp only [wishartSupportingCost,F]
      field_simp at lb ⊢
      nlinarith only [lb]
  have p := mean.mul rate
  have eq : (fun u : ℝ=>wishartInverseMean u^2*wishartSupportingCost u) =ᶠ[𝓝[>] 0]
      (fun u => (wishartInverseMean u^2*u)*(wishartSupportingCost u/u)) := by
    filter_upwards [right] with u up
    change 0<u at up
    field_simp
  apply Filter.Tendsto.congr' eq.symm
  convert p using 1 <;> norm_num

#print axioms wishart_parameter_derivatives
#print axioms wishart_parametric_hard_edge
end VolumePaper.MultiEnd
