import VolumePaper.MultiEndPhysicalAnisotropicRidge

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- The unprojected Haar block suffices even after granting noiseless
observations. This retains the individual noise eigenweights and the
rectangular null correction in the direct positive-spectrum posterior. -/
theorem projected_noise_posterior_lower {q r v : ℕ} (R : RMat q r)
    (V : RMat r v) (pv : Parseval V) (O : Square q) (w : Fin q→ℝ)
    (wp : ∀i,0<w i) {D u : ℝ} (dp : 0<D) (up : 0<u) (cap : ∀i,D*w i≤u) :
    let T := diagonal (fun i=>(sqrt (w i))⁻¹)
    let B := Rᵀ*O
    let Y := Vᵀ*B*T
    (∑i,w i*(Bᵀ*B+u • (1 : Square q))⁻¹ i i)+((v:ℝ)-q)/D ≤
      (D • (1 : Square v)+Y*Yᵀ)⁻¹.trace := by
  let B := Rᵀ*O
  let X := Vᵀ*B
  let P := (1 : Square r)-V*Vᵀ
  have sym : Pᵀ=P := by simp [P]
  have square : P*P=P := by
    dsimp only [P]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    rw [Matrix.mul_assoc V Vᵀ,←Matrix.mul_assoc Vᵀ V,show Vᵀ*V=1 from pv,Matrix.one_mul]
    abel
  have ps : P.PosSemidef := by
    have g : (P*Pᵀ).PosSemidef := posSemidef_self_mul_conjTranspose P
    rwa [sym,square] at g
  let C := Xᵀ*X+u • (1 : Square q)
  let E := Bᵀ*B+u • (1 : Square q)
  have pd (Z : RMat v q) : (Zᵀ*Z+u • (1 : Square q)).PosDef := by
    rw [add_comm]; exact (Matrix.PosDef.one.smul up).add_posSemidef (posSemidef_conjTranspose_mul_self Z)
  have ep : E.PosDef := by
    dsimp only [E]; rw [add_comm]
    exact (Matrix.PosDef.one.smul up).add_posSemidef (posSemidef_conjTranspose_mul_self B)
  have gap : (E-C).PosSemidef := by
    have h : (Bᵀ*P*B).PosSemidef := ps.conjTranspose_mul_mul_same B
    simpa only [P,C,E,X,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,transpose_mul,
      transpose_transpose,Matrix.mul_assoc,add_sub_add_right_eq_sub] using h
  have ord := inverse_difference_psd (pd X) ep gap
  have wt : (∑i,w i*E⁻¹ i i)≤∑i,w i*C⁻¹ i i := by
    apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (ord.diag_nonneg (i:=i))) (wp i).le
  exact (add_le_add wt (le_refl (((v:ℝ)-q)/D))).trans (physical_anisotropic_ridge X w wp dp up cap)

#print axioms projected_noise_posterior_lower
end VolumePaper.MultiEnd
