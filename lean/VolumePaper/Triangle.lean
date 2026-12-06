import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

namespace VolumeTriangle
open Finset
private def vx (i : Fin 3) : ℝ := if i=0 then 2 else -1
private noncomputable def vy (i : Fin 3) : ℝ := if i=0 then 0 else if i=1 then Real.sqrt 3 else -(Real.sqrt 3)

/-- Achievability by three repeated projective directions, with exactly the
prescribed Parseval identities and a simultaneous guarantee for every pair. -/
theorem triangle (q : ℕ) (hq : 0<q) (t : ℝ) (ht : 0<t) :
    ∃ u v : Fin 3 × Fin q → ℝ,
      (∑ i, u i * u i) = 1 ∧ (∑ i, v i * v i) = 1 ∧
      (∑ i, u i * v i) = 0 ∧
      ∀ i j, (2*(3*(q:ℝ))^2*t+4*(3*q)) / ((3*q)^2*t^2+4*(3*q)*t+3) ≤
        (2*t+(u i^2+v i^2)+(u j^2+v j^2)) /
        (t^2+t*((u i^2+v i^2)+(u j^2+v j^2))+(u i*v j-v i*u j)^2) := by
  let a : ℝ := 1 / Real.sqrt (6*q)
  have hQ : (0:ℝ) < q := by exact_mod_cast hq
  have h6 : (0:ℝ)<6*q := by positivity
  have ha : 6*(q:ℝ)*a^2=1 := by
    dsimp [a]; rw [div_pow,Real.sq_sqrt h6.le]; field_simp
  have h3 : Real.sqrt 3 ^2=3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun i => a*vx i.1, fun i => a*vy i.1, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.sum_prod_type,Fin.sum_univ_three,vx]; nlinarith only [ha]
  · simp [Fintype.sum_prod_type,Fin.sum_univ_three,vy]; nlinarith only [ha, congrArg (fun s:ℝ => (q:ℝ)*a^2*s) h3]
  · simp [Fintype.sum_prod_type,Fin.sum_univ_three,vx,vy]
  · intro i j
    have norm (c:Fin 3) : (a*vx c)^2+(a*vy c)^2=4*a^2 := by
      fin_cases c <;> norm_num [vx,vy,mul_pow,Real.sq_sqrt] <;> ring
    have area (c d:Fin 3) :
        (a*vx c*(a*vy d)-a*vy c*(a*vx d))^2 ≤ 12*a^4 := by
      have H := congrArg (fun s:ℝ => a^4*s) h3
      fin_cases c <;> fin_cases d <;> norm_num [vx,vy] <;> nlinarith [sq_nonneg (a^2)]
    rw [norm,norm]
    have den : 0 < t^2+t*(4*a^2+4*a^2)+(a*vx i.1*(a*vy j.1)-a*vy i.1*(a*vx j.1))^2 := by positivity
    apply (div_le_div_iff₀ (by positivity) den).2
    have hh := mul_le_mul_of_nonneg_left (area i.1 j.1) (show 0≤2*(3*(q:ℝ))^2*t+4*(3*q) by positivity)
    have hq1 : (q:ℝ)*a^2=1/6 := by linarith only [ha]
    calc
      _ ≤ (2*(3*(q:ℝ))^2*t+4*(3*q))*(t^2+t*(4*a^2+4*a^2)+12*a^4) := by linarith only [hh]
      _ = _ := by linear_combination (12*(q:ℝ)*t^2 + (36*(q:ℝ)*a^2+6)*t + 24*a^2) * (ha)
#print axioms triangle
end VolumeTriangle




