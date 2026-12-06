import VolumePaper.MultiEndHaarRowFactors

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

theorem diagonal_ridge_scaled_trace {q : ℕ} (u : Fin q→ℝ) (up : ∀i,0<u i) (H : Square q) (z : ℝ) :
    let D := diagonal u
    let d := fun i=>z/(u i)^2
    (D*H*D+z • (1 : Square q))⁻¹.trace =
      ∑i,(1/(u i)^2)*(H+diagonal d)⁻¹ i i := by
  let D := diagonal u
  let d := fun i=>z/(u i)^2
  let Y := diagonal (fun i=>(u i)⁻¹)
  have dy : D*Y=1 := by
    rw [show D*Y=diagonal u*diagonal (fun i=>(u i)⁻¹) from rfl,diagonal_mul_diagonal]
    ext i j
    by_cases eq : i=j <;> simp [eq,diagonal_apply,Matrix.one_apply,(up _).ne']
  have inv : D⁻¹=Y := Matrix.inv_eq_right_inv dy
  have dz : D*diagonal d*D=z • (1 : Square q) := by
    dsimp only [D]
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    ext i j
    by_cases eq : i=j
    · subst j; simp [d]; field_simp [(up i).ne']
    · simp [diagonal_apply,Matrix.one_apply,eq]
  change (D*H*D+z • (1 : Square q))⁻¹.trace=_
  rw [←dz,←Matrix.add_mul,←Matrix.mul_add,Matrix.mul_inv_rev,Matrix.mul_inv_rev,inv]
  change (∑i,(Y*((H+diagonal d)⁻¹*Y)) i i)=_
  apply Finset.sum_congr rfl; intro i _
  simp [Y,Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem observed_ridge_trace {N r q : ℕ} (X : RMat q r) (A : RMat N r)
    (O : Square q) (ort : Orthogonal O) (u : Fin q→ℝ) (up : ∀i,0<u i)
    (V : RMat r q) (factor : X=O*diagonal u*Vᵀ) (z : ℝ) :
    (X*(Aᵀ*A)*Xᵀ+z • (1 : Square q))⁻¹.trace =
      ∑i,(1/(u i)^2)*((A*V)ᵀ*(A*V)+diagonal (fun i=>z/(u i)^2))⁻¹ i i := by
  let D := diagonal u
  let H := (A*V)ᵀ*(A*V)
  have od : Dᵀ=D := diagonal_transpose _
  have back : O*Oᵀ=1 := mul_eq_one_comm.mp ort
  have eq : X*(Aᵀ*A)*Xᵀ+z • (1 : Square q)=O*(D*H*D+z • 1)*Oᵀ := by
    rw [factor,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,back]
    dsimp only [H,D] at *
    simp only [transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  rw [eq,inverse_trace_rotate _ _ ort]
  exact diagonal_ridge_scaled_trace u up H z

#print axioms observed_ridge_trace
end VolumePaper.MultiEnd
