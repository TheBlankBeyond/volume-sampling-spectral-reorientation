import VolumePaper.ExpansionCompletion

namespace VolumePaper.CSSEnd
open Matrix

/-- Fitting a block of head coordinates preserves the tail covariance up to
the exact PSD increment DᵀD, including when the block of head coordinates is empty. -/
theorem residual_tail_covariance {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq κ] (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ) (D : Matrix κ τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) :
    (Z-U*D)ᵀ*(Z-U*D) = Zᵀ*Z + Dᵀ*D := by
  have hZT : Zᵀ*U=0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose hZ
  rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  have e1 : Zᵀ*(U*D)=0 := by rw [← Matrix.mul_assoc,hZT,Matrix.zero_mul]
  have e2 : Dᵀ*Uᵀ*Z=0 := by rw [Matrix.mul_assoc,hZ,Matrix.mul_zero]
  have e3 : Dᵀ*Uᵀ*(U*D)=Dᵀ*D := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U D,hU,Matrix.one_mul]
  rw [e1,e2,e3,sub_zero,zero_sub,sub_neg_eq_add]

theorem residual_tail_trace {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq κ] (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ) (D : Matrix κ τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) :
    ((Z-U*D)ᵀ*(Z-U*D)).trace = (Zᵀ*Z).trace + (Dᵀ*D).trace := by
  rw [residual_tail_covariance U Z D hU hZ, trace_add]

/-- The same physical tail residual is orthogonal to the two remaining
head directions if they are orthogonal to both the original tail and
the fitted head coordinates. -/
theorem residual_tail_orthogonal {ι κ μ τ : Type*} [Fintype ι] [Fintype κ]
    (U : Matrix ι κ ℝ) (V : Matrix ι μ ℝ) (Z : Matrix ι τ ℝ) (D : Matrix κ τ ℝ)
    (hVU : Vᵀ*U=0) (hVZ : Vᵀ*Z=0) : Vᵀ*(Z-U*D)=0 := by
  rw [Matrix.mul_sub, hVZ, ← Matrix.mul_assoc,hVU,Matrix.zero_mul,sub_zero]

theorem css_coefficient_of_completed_trace {k : ℕ} (hk : 2≤k) {S A d E R : ℝ}
    (d_bound : d ≤ ((k-2:ℕ):ℝ)*S/3)
    (e_bound : E ≤ (4*(S+d)+2*(A+d))/3)
    (residual : R ≤ S+d+E) :
    R ≤ ((k:ℝ)+1)*S-(2/3)*(S-A) := by
  rw [Nat.cast_sub hk] at d_bound
  norm_num at d_bound
  linarith only [d_bound,e_bound,residual]

#print axioms residual_tail_covariance
#print axioms residual_tail_trace
#print axioms residual_tail_orthogonal
#print axioms css_coefficient_of_completed_trace

end VolumePaper.CSSEnd
