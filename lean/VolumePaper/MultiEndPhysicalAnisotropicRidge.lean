import VolumePaper.MultiEndHaarRidgeTrace
import VolumePaper.MultiEndKernelRidgeWhitening

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- The anisotropic rectangular compression used by the omission construction
and by the direct posterior, including all null modes in either dimension.
The columns of X already include the right rotation and the row normalization. -/
theorem physical_anisotropic_ridge {s r : ℕ} (X : RMat s r) (w : Fin r→ℝ)
    (wp : ∀i,0<w i) {D u : ℝ} (dp : 0<D) (up : 0<u) (cap : ∀i,D*w i≤u) :
    let T := diagonal (fun i=>(sqrt (w i))⁻¹)
    (∑i,w i*(Xᵀ*X+u • (1 : Square r))⁻¹ i i)+((s:ℝ)-r)/D ≤
      (D • (1 : Square s)+(X*T)*(X*T)ᵀ)⁻¹.trace := by
  let b (i : Fin r) := (sqrt (w i))⁻¹
  let T := diagonal b
  let Y := X*T
  let G := Xᵀ*X
  have bp (i) : 0<b i := inv_pos.mpr (sqrt_pos.mpr (wp i))
  have wi (i) : 1/(b i)^2=w i := by
    simp [b,inv_pow,one_div,sq_sqrt (wp i).le]
  have scale (i) : D/(b i)^2=D*w i := by rw [←wi]; ring
  have gram : Yᵀ*Y=T*G*T := by simp [Y,T,G,transpose_mul,Matrix.mul_assoc]
  have exactTrace := diagonal_ridge_scaled_trace b bp G D
  change ((T*G*T)+D • (1 : Square r))⁻¹.trace=_ at exactTrace
  simp only [wi,scale] at exactTrace
  let P := G+diagonal (fun i=>D*w i)
  let Q := G+u • (1 : Square r)
  have gp : G.PosSemidef := posSemidef_conjTranspose_mul_self X
  have pp : P.PosDef := by
    dsimp only [P]
    rw [add_comm]
    exact (posDef_diagonal_iff.mpr (fun i=>mul_pos dp (wp i))).add_posSemidef gp
  have qp : Q.PosDef := by
    dsimp only [Q]
    rw [add_comm]
    exact (Matrix.PosDef.one.smul up).add_posSemidef gp
  have gap : (Q-P).PosSemidef := by
    have eq : Q-P=diagonal (fun i=>u-D*w i) := by
      dsimp only [Q,P]
      rw [add_sub_add_left_eq_sub,←Matrix.diagonal_one,←diagonal_smul,diagonal_sub]
      simp
    rw [eq]
    exact posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (cap i))
  have order := inverse_difference_psd pp qp gap
  have tr : (∑i,w i*Q⁻¹ i i)≤(∑i,w i*P⁻¹ i i) := by
    apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (order.diag_nonneg (i:=i))) (wp i).le
  have rect := rectangular_ridge_trace Y dp (w:=1) zero_lt_one
  simp only [one_smul] at rect
  rw [gram,add_comm (D • (1 : Square r)),exactTrace] at rect
  change D*(∑i,w i*P⁻¹ i i)+s=D*(D • (1 : Square s)+Y*Yᵀ)⁻¹.trace+r at rect
  change (∑i,w i*Q⁻¹ i i)+((s:ℝ)-r)/D≤(D • (1 : Square s)+Y*Yᵀ)⁻¹.trace
  rw [←sub_nonneg]
  have corr : D*(((s:ℝ)-r)/D)=(s:ℝ)-r := by field_simp
  apply nonneg_of_mul_nonneg_right (a:=D) _ dp
  linarith only [mul_le_mul_of_nonneg_left tr dp.le,rect,corr]

#print axioms physical_anisotropic_ridge
end VolumePaper.MultiEnd
