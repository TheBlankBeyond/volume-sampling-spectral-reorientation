import VolumePaper.MultiEndHaarAllDeficits
import VolumePaper.MultiEndKernelRidgeWhitening

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators

theorem dual_ridge_trace_lower {q r : ℕ} (X : RMat q r) {u c : ℝ} (up : 0<u)
    (cp : 0<c) (fit : q≤r) :
    (c • (X*Xᵀ)+u • (1 : Square q))⁻¹.trace≤(c • (Xᵀ*X)+u • (1 : Square r))⁻¹.trace := by
  have tr := rectangular_ridge_trace X up cp
  rw [add_comm (u • (1 : Square q)),add_comm (u • (1 : Square r))] at tr
  apply le_of_mul_le_mul_left (a:=u) _ up
  linarith only [tr,(Nat.cast_le.mpr fit : (q:ℝ)≤r)]

theorem inverse_positive_ridge_eigen_cap {r : ℕ} (G : Square r) (ps : G.PosSemidef) {u : ℝ}
    (up : 0<u) : ∃h : (G+u • (1 : Square r))⁻¹.PosSemidef,
      ∀i,h.isHermitian.eigenvalues i≤u⁻¹ := by
  let Q := G+u • (1 : Square r)
  have pd : Q.PosDef := by dsimp [Q]; rw [add_comm]; exact (Matrix.PosDef.one.smul up).add_posSemidef ps
  let S := pd.inv.posSemidef
  refine ⟨S,?_⟩
  have gap : (Q-u • (1 : Square r)).PosSemidef := by simpa [Q] using ps
  have cmp := inverse_difference_psd (Matrix.PosDef.one.smul up) pd gap
  have one : (u • (1 : Square r))⁻¹=u⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.smul_mul,smul_smul,up.ne']
  rw [one] at cmp
  let V : RealOrthogonal r := S.isHermitian.eigenvectorUnitary
  let a := S.isHermitian.eigenvalues
  have rep : Q⁻¹=V.val*diagonal a*V.valᵀ := by simpa [V,a] using S.isHermitian.spectral_theorem
  have back : V.valᵀ*V.val=1 := V.property.1
  have con : (V.valᵀ*(u⁻¹ • (1 : Square r)-Q⁻¹)*V.val).PosSemidef := cmp.conjTranspose_mul_mul_same V.val
  have eq : V.valᵀ*(u⁻¹ • (1 : Square r)-Q⁻¹)*V.val=u⁻¹ • 1-diagonal a := by
    rw [rep,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,back]
    simp only [Matrix.mul_assoc,back,Matrix.mul_one,←Matrix.mul_assoc,back,Matrix.one_mul]
    rw [Matrix.mul_assoc,back,Matrix.mul_one]
  rw [eq] at con
  intro i
  have d := con.diag_nonneg (i:=i)
  simpa only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,diagonal_apply_eq,
    sub_nonneg] using d

#print axioms dual_ridge_trace_lower
#print axioms inverse_positive_ridge_eigen_cap
end VolumePaper.MultiEnd
