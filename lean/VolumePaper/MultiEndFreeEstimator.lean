import VolumePaper.MultiEndEstimation

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Also permits more singleton observations than retained unknowns after
free exceptional groups have been projected out. -/
theorem rectangular_estimator_floor {u v : ℕ} (X : RMat u v) (C : RMat v u)
    {L η : ℝ} (hp : 0<L) (np : 0<η) :
    let T := (1 : Square v)-C*X
    (L⁻¹ • (1 : Square v)+η⁻¹ • (Xᵀ*X))⁻¹.trace ≤ (L • (T*Tᵀ)+η • (C*Cᵀ)).trace := by
  let T := (1 : Square v)-C*X
  let K := fromBlocks (L • (1 : Square v)) 0 0 (η • (1 : Square u))
  let P := fromRows (1 : Square v) X
  let J := fromCols T C
  have diagConst (a : ℝ) (s : ℕ) : a • (1 : Square s)=diagonal (fun _ => a) := by
    ext i j
    by_cases eq : i=j <;> simp [eq,Matrix.one_apply,diagonal_apply]
  have hK : K.PosDef := by
    rw [show K=fromBlocks _ _ _ _ from rfl,diagConst,diagConst,fromBlocks_diagonal]
    apply posDef_diagonal_iff.mpr
    rintro (i|i)
    · exact hp
    · exact np
  have hJ : J*P=1 := by
    rw [show J=fromCols T C from rfl,show P=fromRows _ _ from rfl,fromCols_mul_fromRows]
    simp [T]
  have Ki : K⁻¹ = fromBlocks (L⁻¹ • (1 : Square v)) 0 0 (η⁻¹ • (1 : Square u)) := by
    apply Matrix.inv_eq_right_inv
    rw [show K=fromBlocks _ _ _ _ from rfl,fromBlocks_multiply]
    simp [Matrix.mul_smul,Matrix.smul_mul,smul_smul,hp.ne',np.ne',fromBlocks_one]
  have kk : J*K*Jᵀ=L • (T*Tᵀ)+η • (C*Cᵀ) := by
    simp only [J,K,transpose_fromCols,fromCols_mul_fromBlocks,fromCols_mul_fromRows,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have pp : Pᵀ*K⁻¹*P=L⁻¹ • (1 : Square v)+η⁻¹ • (Xᵀ*X) := by
    rw [Ki]
    simp only [P,transpose_fromRows,fromCols_mul_fromBlocks,fromCols_mul_fromRows,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_smul,transpose_one,
      Matrix.mul_one,Matrix.smul_mul]
  have hh := (linear_estimator_floor K hK P J hJ).trace_nonneg
  rw [trace_sub,kk,pp] at hh
  exact sub_nonneg.mp hh

/-- Orthogonal projection on either side contracts the full squared
Hilbert–Schmidt norm, including rectangular and empty matrices. -/
theorem parseval_contracts_trace {t v u : ℕ} (V : RMat t v) (pv : Parseval V) (C : RMat t u) :
    ((Vᵀ*C)*(Vᵀ*C)ᵀ).trace≤(C*Cᵀ).trace := by
  let P := (1 : Square t)-V*Vᵀ
  have sym : Pᵀ=P := by simp [P]
  have square : P*P=P := by
    dsimp only [P]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
    rw [Matrix.mul_assoc V Vᵀ,←Matrix.mul_assoc Vᵀ V,show Vᵀ*V=1 from pv,Matrix.one_mul]
    abel
  have non : (P*P).PosSemidef := by
    have z : (P*Pᵀ).PosSemidef := posSemidef_self_mul_conjTranspose P
    simpa only [sym] using z
  have ps : P.PosSemidef := square ▸ non
  have cost := (ps.conjTranspose_mul_mul_same C).trace_nonneg
  change 0≤(Cᵀ*((1 : Square t)-V*Vᵀ)*C).trace at cost
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,trace_sub] at cost
  have side := sub_nonneg.mp cost
  rw [trace_mul_comm Cᵀ C] at side
  apply le_trans _ side
  rw [transpose_mul,transpose_transpose,trace_mul_comm]
  simp only [Matrix.mul_assoc]
  exact le_rfl

/-- Any estimator using exceptional groups for free and singleton groups
with independent noise still pays the actual restricted ridge posterior. -/
theorem kernel_estimator_cost {t v u : ℕ} (V : RMat t v) (pv : Parseval V)
    (D : RMat u t) (C : RMat t u) (T : Square t)
    (left : Vᵀ*T*V=(1 : Square v)-(Vᵀ*C)*(D*V)) {L η : ℝ} (hp : 0<L) (np : 0<η) :
    (L⁻¹ • (1 : Square v)+η⁻¹ • ((D*V)ᵀ*(D*V)))⁻¹.trace ≤ (L • (T*Tᵀ)+η • (C*Cᵀ)).trace := by
  have on := rectangular_estimator_floor (D*V) (Vᵀ*C) hp np
  change _ ≤ (L • (((1 : Square v)-(Vᵀ*C)*(D*V))*_) + η • _).trace at on
  rw [←left,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul] at on
  have a := parseval_contracts_trace V pv T
  have b := parseval_contracts_trace V pv ((Vᵀ*T)ᵀ)
  have first : ((Vᵀ*T*V)*(Vᵀ*T*V)ᵀ).trace≤(T*Tᵀ).trace := by
    apply le_trans _ a
    convert b using 1
    · rw [←transpose_mul,transpose_transpose,trace_mul_comm]
    · rw [transpose_transpose,trace_mul_comm]
  rw [trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  exact on.trans (add_le_add (mul_le_mul_of_nonneg_left first hp.le)
    (mul_le_mul_of_nonneg_left (parseval_contracts_trace V pv C) np.le))

theorem free_exceptional_estimator {t v u e : ℕ} (V : RMat t v) (pv : Parseval V)
    (D : RMat u t) (E : RMat e t) (kill : E*V=0) (C : RMat t u) (F : RMat t e)
    {L η : ℝ} (hp : 0<L) (np : 0<η) :
    let X := D*V
    let T := (1 : Square t)-C*D-F*E
    (L⁻¹ • (1 : Square v)+η⁻¹ • (Xᵀ*X))⁻¹.trace ≤ (L • (T*Tᵀ)+η • (C*Cᵀ)).trace := by
  apply kernel_estimator_cost V pv D C _ _ hp np
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,show Vᵀ*V=1 from pv]
  simp only [Matrix.mul_assoc,kill,Matrix.mul_zero,sub_zero]

#print axioms free_exceptional_estimator
end VolumePaper.MultiEnd
