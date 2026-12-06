import VolumePaper.PairTailLift

namespace VolumePaper.ExpansionCompletion

open Matrix Finset VolumePaper.Model VolumePaper.PairTail

/-- Exact-head interpolation in arbitrary rank on distinct physical
coordinates, with the covariance of the tail retained without replacing
it by a scalar upper bound. -/
theorem physical_interpolant {n d : ℕ} {K T : Square n} (hK : K.PosDef)
    (U : RMat n d) (D : Square d) (hdec : K = U*D*Uᵀ+T)
    (hU : Parseval U) (hT : Tᵀ=T) (hTU : T*U=0)
    (I : Finset (Fin n)) (C : Matrix (Fin d) I ℝ)
    (hc : C*((inclusion I)ᵀ*U)=1) :
    residual K I ≤ T.trace+(C*principal T I*Cᵀ).trace := by
  classical
  let R := (inclusion I)ᵀ
  let H := (1 : Square n)-U*C*R
  have hR : R = (1 : Square n).submatrix Subtype.val id := by
    simp [R,inclusion,transpose_submatrix]
  have extract {α : Type} (M : Matrix (Fin n) α ℝ) :
      R * M = M.submatrix Subtype.val id := by
    rw [hR]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * M = _
    rw [one_submatrix_mul]
    rfl
  have hu : H*U=0 := by
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      show C*(R*U)=1 from hc,Matrix.mul_one,sub_self]
  have rb : R*inclusion Iᶜ=0 := by
    rw [extract (inclusion Iᶜ)]
    ext a b
    have hab : (a : Fin n) ≠ (b : Fin n) := by
      intro eq
      exact (Finset.mem_compl.mp b.property) (eq ▸ a.property)
    simp [inclusion,hab]
  have bound := residual_le_full_interpolant hK I H (by
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,rb,Matrix.mul_zero,sub_zero])
  have onlyT : H*K*Hᵀ = H*T*Hᵀ := by
    rw [hdec,Matrix.mul_add,← Matrix.mul_assoc H,← Matrix.mul_assoc H,hu,
      Matrix.zero_mul,Matrix.zero_mul,zero_add]
  let V := U*C*R
  have tv : Vᵀ = Rᵀ*Cᵀ*Uᵀ := by simp only [V,transpose_mul,Matrix.mul_assoc]
  have ut : Uᵀ*T=0 := by
    have t := congrArg Matrix.transpose hTU
    simpa only [transpose_mul,hT,transpose_zero] using t
  have cross₁ : (V*T).trace=0 := by
    change (U*C*R*T).trace=0
    rw [show U*C*R*T = U*(C*R*T) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc,hTU,Matrix.mul_zero,trace_zero]
  have cross₂ : (T*Vᵀ).trace=0 := by
    rw [tv,show T*(Rᵀ*Cᵀ*Uᵀ)=(T*(Rᵀ*Cᵀ))*Uᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm,← Matrix.mul_assoc,ut,Matrix.zero_mul,trace_zero]
  have quad : (V*T*Vᵀ).trace = (C*(R*T*Rᵀ)*Cᵀ).trace := by
    rw [tv]
    change ((U*C*R)*T*(Rᵀ*Cᵀ*Uᵀ)).trace = _
    rw [show U*C*R*T*(Rᵀ*Cᵀ*Uᵀ)=(U*(C*(R*T*Rᵀ)*Cᵀ))*Uᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm,← Matrix.mul_assoc,show Uᵀ*U=1 from hU,one_mul]
  have expand : (H*T*Hᵀ).trace = T.trace+(C*(R*T*Rᵀ)*Cᵀ).trace := by
    change (((1:Square n)-V)*T*((1:Square n)-V)ᵀ).trace=_
    rw [transpose_sub,transpose_one,Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,
      Matrix.sub_mul,trace_sub,trace_sub,trace_sub,cross₁,cross₂,quad]
    ring
  have block : R*T*Rᵀ = principal T I := by
    rw [extract T, hR, transpose_submatrix, transpose_one]
    change T.submatrix Subtype.val id * (1 : Square n).submatrix (Equiv.refl _) Subtype.val = _
    rw [mul_submatrix_one]
    rfl
  rwa [onlyT,expand,block] at bound

#print axioms physical_interpolant

end VolumePaper.ExpansionCompletion
