import VolumePaper.MultiEndWishartScalarRate

namespace VolumePaper.MultiEnd
open Finset Real Filter
open scoped BigOperators Topology

/-- Cubic intervals make the optimal spatial profile rational in the
mesh variable. The interval starts at x cubed, ends at (x+e) cubed,
and has reciprocal geometric length parameter l/x squared. -/
theorem cubic_mesh_estimates {x e l R : ℝ} (xp : 0<x) (ep : 0<e) (lp : 0<l) (rp : 0<R)
    (ratio : x+e≤R*x) :
    (2*(3*x*e)/(l*R^3)≤2*((x+e)^3-x^3)/((x+e)^3*(l/x^2))) ∧
    (2*((x+e)^3-x^3)/((x^3)^3*(l/x^2)^4)≤2*R^2*(3*x*e)/l^4) := by
  have yp : 0<x+e := by positivity
  have zl : 3*x^2*e≤(x+e)^3-x^3 := by nlinarith only [mul_nonneg xp.le (sq_nonneg e),pow_nonneg ep.le 3]
  have zu : (x+e)^3-x^3≤3*(x+e)^2*e := by nlinarith only [mul_nonneg xp.le (sq_nonneg e),pow_nonneg ep.le 3]
  have r3 := pow_le_pow_left₀ yp.le ratio 3
  have r2 := pow_le_pow_left₀ yp.le ratio 2
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right r3 (by positivity : 0≤3*e),
      mul_le_mul_of_nonneg_right zl (by positivity : 0≤x*R^3)]
  · have den : (x^3)^3*(l/x^2)^4=x*l^4 := by field_simp
    rw [den]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right zu (by positivity : 0≤2*l^4),
      mul_le_mul_of_nonneg_right r2 (by positivity : 0≤6*e*l^4)]

private theorem two_sum_real_range (n : ℕ) :
    2*(∑j∈range n,(j:ℝ))=(n:ℝ)*(n-1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,mul_add,ih,Nat.cast_add_one]; ring

theorem cubic_mesh_total {J M : ℕ} (fit : J≤M) (mp : 0<M) :
    (∑j∈Ico J M,3*((j:ℝ)/M)*(1/M))=
      (3/2:ℝ)*(1-1/(M:ℝ)-((J:ℝ)/M)^2+(J:ℝ)/M^2) := by
  have h := sum_range_add_sum_Ico (fun n : ℕ=>(n:ℝ)) fit
  have sm : (∑j∈Ico J M,(j:ℝ))=((M:ℝ)*(M-1)-(J:ℝ)*(J-1))/2 := by
    linarith only [h,two_sum_real_range M,two_sum_real_range J]
  calc
    _ = (3/(M:ℝ)^2)*(∑j∈Ico J M,(j:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sm]
      have mr : (M:ℝ)≠0 := by exact_mod_cast mp.ne'
      field_simp
      ring

/-- Exact optimization of the limiting tangent/Chernoff rate with the
cubic mesh profile. -/
theorem cubic_mesh_rate_optimization {a : ℝ} (ap : 0<a) :
    let l := 3/(2*a)
    let t := l^4*(3/l-a)/6
    t*(3/l-a)-3*t^2/l^4=27/(64*a^2) := by
  dsimp
  field_simp
  ring

#print axioms cubic_mesh_estimates
#print axioms cubic_mesh_rate_optimization
end VolumePaper.MultiEnd

