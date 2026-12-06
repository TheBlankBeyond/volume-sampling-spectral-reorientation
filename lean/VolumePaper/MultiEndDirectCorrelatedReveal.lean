import VolumePaper.MultiEndCorrelatedNoiseSingular
import VolumePaper.MultiEndFreeEstimator

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

private theorem direct_two_side_contract {r v : ℕ} (V : RMat r v) (pv : Parseval V) (T : Square r) :
    ((Vᵀ*T*V)*(Vᵀ*T*V)ᵀ).trace≤(T*Tᵀ).trace := by
  apply le_trans _ (parseval_contracts_trace V pv T)
  have h := parseval_contracts_trace V pv ((Vᵀ*T)ᵀ)
  convert h using 1
  · rw [←transpose_mul,transpose_transpose,trace_mul_comm]
  · rw [transpose_transpose,trace_mul_comm]

private theorem direct_right_contract {r b s : ℕ} (W : RMat b s) (pw : Parseval W)
    (Z : RMat r b) : ((Z*W)*(Z*W)ᵀ).trace≤(Z*Zᵀ).trace := by
  have h := parseval_contracts_trace W pw Zᵀ
  rw [←transpose_mul,transpose_transpose,trace_mul_comm,trace_mul_comm Zᵀ] at h
  exact h

/-- Arbitrary linear estimation after separate free head and contrast reveals.
The singleton noise may be correlated and the reveal may have dependent rows. -/
theorem direct_correlated_reveal_floor {r q b e z v t : ℕ}
    (R : RMat q r) (E : RMat e r) (X : RMat q b) (Y : RMat z b)
    (V : RMat r v) (W : RMat b t) (pv : Parseval V) (pw : Parseval W)
    (ev : E*V=0) (yw : Y*W=0) (C : RMat r q) (F : RMat r e) (T : RMat r z)
    (a : Fin q→ℝ) (ap : ∀i,0≤a i) (O : Square q) (ort : Orthogonal O)
    (w : Fin q→ℝ) (wn : ∀i,0≤w i)
    (spectrum : (X*W)*(X*W)ᵀ+diagonal a=O*diagonal w*Oᵀ) {L u : ℝ}
    (lp : 0<L) (up : 0<u) (cap : ∀i,L⁻¹*w i≤u/2) :
    let G := Rᵀ*O
    let S := (1 : Square r)-C*R-F*E
    let Z := C*X+T*Y
    (∑i,w i*(Gᵀ*G+u • (1 : Square q))⁻¹ i i)+((v:ℝ)-q)*L ≤
      (L • (S*Sᵀ)+Z*Zᵀ+C*diagonal a*Cᵀ).trace := by
  let S := (1 : Square r)-C*R-F*E
  let Z := C*X+T*Y
  let C' := Vᵀ*C
  let P := Vᵀ*S*V
  have reduced : (1 : Square v)-C'*(R*V)=P := by
    dsimp only [P,S,C']
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,show Vᵀ*V=1 from pv,
      Matrix.mul_assoc,ev,Matrix.mul_zero,sub_zero]
  have zr : Z*W=C*(X*W) := by simp [Z,Matrix.add_mul,Matrix.mul_assoc,yw]
  have pay := correlated_direct_estimator R V pv O ort C' w wn lp up cap
  dsimp only at pay ⊢
  rw [reduced,←spectrum,Matrix.mul_add,Matrix.add_mul,trace_add,trace_add,trace_smul,smul_eq_mul] at pay
  have sh := direct_two_side_contract V pv S
  have zh : (C'*((X*W)*(X*W)ᵀ)*C'ᵀ).trace≤(Z*Zᵀ).trace := by
    have traceeq : C'*((X*W)*(X*W)ᵀ)*C'ᵀ=(Vᵀ*(Z*W))*(Vᵀ*(Z*W))ᵀ := by
      rw [zr]
      simp only [C',transpose_mul,transpose_transpose,Matrix.mul_assoc]
    rw [traceeq]
    exact (parseval_contracts_trace V pv (Z*W)).trans (direct_right_contract W pw Z)
  let H := diagonal (fun i=>Real.sqrt (a i))
  have hh : H*Hᵀ=diagonal a := by
    rw [show Hᵀ=H from diagonal_transpose _,diagonal_mul_diagonal]
    exact congrArg diagonal (funext (fun i => Real.mul_self_sqrt (ap i)))
  have ah := parseval_contracts_trace V pv (C*H)
  have left : (Vᵀ*(C*H))*(Vᵀ*(C*H))ᵀ=C'*diagonal a*C'ᵀ := by
    rw [←hh];simp only [C',transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have right : (C*H)*(C*H)ᵀ=C*diagonal a*Cᵀ := by
    rw [←hh];simp only [transpose_mul,Matrix.mul_assoc]
  rw [left,right] at ah
  change _≤(L • (S*Sᵀ)+Z*Zᵀ+C*diagonal a*Cᵀ).trace
  rw [trace_add,trace_add,trace_smul,smul_eq_mul]
  exact pay.trans (by linarith only [mul_le_mul_of_nonneg_left sh lp.le,zh,ah])

end VolumePaper.MultiEnd

