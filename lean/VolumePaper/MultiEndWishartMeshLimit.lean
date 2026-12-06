import VolumePaper.MultiEndWishartCubicMesh
import VolumePaper.MultiEndWishartRounding

namespace VolumePaper.MultiEnd
open Finset Filter Real
open scoped BigOperators Topology

noncomputable def meshMass (J : ℕ) : ℝ :=
  ∑j∈Ico J (J^2),3*((j:ℝ)/(J^2:ℕ))*(1/(J^2:ℕ))
noncomputable def meshUpper (J : ℕ) (θ l : ℝ) : ℝ :=
  meshMass J*(-(2*θ/(l*(1+1/(J:ℝ))^3))+2*(1+1/(J:ℝ))^2*θ^2/l^4)

theorem mesh_mass_formula {J : ℕ} (jp : 0<J) :
    meshMass J=(3/2:ℝ)*(1-2*(1/(J:ℝ))^2+(1/(J:ℝ))^3) := by
  have jr : 0<(J:ℝ) := by exact_mod_cast jp
  have JM : J≤J^2 := by nlinarith only [jp,Nat.one_le_pow 2 J jp]
  rw [meshMass,cubic_mesh_total JM (by positivity)]
  push_cast
  field_simp <;> ring

theorem cubic_mesh_upper_limit {θ l : ℝ} (lp : 0<l) :
    Tendsto (fun J=>meshUpper J θ l) atTop (𝓝 (-(3*θ/l)+3*θ^2/l^4)) := by
  have eps : Tendsto (fun n : ℕ=>1/(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ct (c : ℝ) : Tendsto (fun _ : ℕ=>c) atTop (𝓝 c) := tendsto_const_nhds
  have mt := (ct (3/2)).mul ((((ct 1).sub ((ct 2).mul (eps.pow 2)))).add (eps.pow 3))
  have mass : Tendsto meshMass atTop (𝓝 (3/2:ℝ)) := by
    apply (show Tendsto _ _ (𝓝 (3/2:ℝ)) by simpa using mt).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    simpa [one_div,inv_pow] using (mesh_mass_formula np).symm
  have R := (ct 1).add eps
  have a := ((ct (2*θ)).div ((ct l).mul (R.pow 3)) (by simpa using lp.ne')).neg
  have b := (((ct 2).mul (R.pow 2)).mul (ct (θ^2))).div_const (l^4)
  convert mass.mul (a.add b) using 1
  simp only [add_zero,one_pow,mul_one]
  ring

theorem exists_cut_for_mesh {h z : ℝ} (hp : 0<h) (zz : -27/(64*h^2)<z) :
    let l := 3/(2*h)
    let θ := l^4*(3/l-h)/6
    ∃ J : ℕ,0<J ∧ θ*h+meshUpper J θ l<z := by
  let l := 3/(2*h)
  let θ := l^4*(3/l-h)/6
  have lp : 0<l := by dsimp [l]; positivity
  have lim := (tendsto_const_nhds (x:=θ*h)).add (cubic_mesh_upper_limit (θ:=θ) lp)
  have id : θ*h+(-(3*θ/l)+3*θ^2/l^4)= -27/(64*h^2) := by
    have opt := cubic_mesh_rate_optimization hp
    change θ*(3/l-h)-3*θ^2/l^4=27/(64*h^2) at opt
    linear_combination -opt
  have ub := lim.eventually_lt_const (id ▸ zz)
  exact (ub.and (eventually_gt_atTop (0:ℕ))).exists.imp (fun n h=>⟨h.2,h.1⟩)

#print axioms cubic_mesh_upper_limit
#print axioms exists_cut_for_mesh
end VolumePaper.MultiEnd

