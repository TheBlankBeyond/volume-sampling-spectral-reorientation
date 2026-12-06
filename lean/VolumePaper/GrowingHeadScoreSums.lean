import VolumePaper.GrowingHeadBarrierScalar
import VolumePaper.DesignRankOne

namespace VolumePaper.ExpansionSpectralMean
open Matrix Finset VolumePaper.Model
noncomputable section

theorem quadratic_score_trace {n d : ℕ} (v : RMat n d) (T : Square d) :
    ∑ i,v i ⬝ᵥ (T*ᵥ v i) = (T*(∑ i,vecMulVec (v i) (v i))).trace := by
  rw [Matrix.mul_sum,trace_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_vecMulVec]
  unfold Matrix.trace dotProduct
  apply sum_congr rfl
  intro j _
  rw [Matrix.diag_apply,vecMulVec_apply,mul_comm]

theorem transformed_score_covariance {n d : ℕ} (v : RMat n d) (T : Square d) :
    (∑ i,vecMulVec (T*ᵥ v i) (T*ᵥ v i)) = T*(∑ i,vecMulVec (v i) (v i))*Tᵀ := by
  rw [Matrix.mul_sum,Matrix.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

/-- The upper barrier's score sum uses the same row covariance as the
trace potential. The norm bound is stated as a positive semidefinite cap. -/
theorem weighted_upper_score_sum {n d : ℕ} (v : RMat n d) (P R : Square d)
    (cov : ∑ i,vecMulVec (v i) (v i)=P) (sym : Rᵀ=R) (A : ℝ)
    (cap : (A • (1 : Square d)-P).PosSemidef) (D : ℝ) (hD : 0<D) :
    (∑ i : Fin n, ((v i ⬝ᵥ (R*ᵥ v i))+((R*ᵥ v i) ⬝ᵥ (P*ᵥ (R*ᵥ v i)))/D)) ≤
      (R*P).trace+A*(R*R*P).trace/D := by
  rw [sum_add_distrib,←sum_div,quadratic_score_trace,cov]
  have quad (i : Fin n) : (R*ᵥ v i) ⬝ᵥ (P*ᵥ (R*ᵥ v i)) ≤
      A*((R*ᵥ v i) ⬝ᵥ (R*ᵥ v i)) := by
    have h := cap.dotProduct_mulVec_nonneg (R*ᵥ v i)
    simpa only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
      dotProduct_smul,smul_eq_mul,sub_nonneg] using h
  have s := sum_le_sum (s:=univ) (fun i _ => quad i)
  rw [←mul_sum] at s
  have e : (∑ i : Fin n,(R*ᵥ v i) ⬝ᵥ (R*ᵥ v i)) = (R*R*P).trace := by
    let z : RMat n d := fun i => R*ᵥ v i
    have hz := quadratic_score_trace z (1 : Square d)
    simp only [z,one_mulVec,Matrix.one_mul,transformed_score_covariance,cov,sym] at hz
    rw [hz,trace_mul_cycle]
  rw [e] at s
  exact add_le_add (le_refl _) (div_le_div_of_nonneg_right s hD.le)

#print axioms weighted_upper_score_sum

theorem head_lower_score_sum {n d : ℕ} (u : RMat n d) (R : Square d)
    (parseval : ∑ i,vecMulVec (u i) (u i)=1) (sym : Rᵀ=R) (D : ℝ) :
    (∑ i : Fin n, (((R*ᵥ u i) ⬝ᵥ (R*ᵥ u i))/D-(u i ⬝ᵥ (R*ᵥ u i)))) =
      (R*R).trace/D-R.trace := by
  rw [sum_sub_distrib,←sum_div,quadratic_score_trace,parseval,Matrix.mul_one]
  let z : RMat n d := fun i => R*ᵥ u i
  have e : (∑ i : Fin n,(R*ᵥ u i) ⬝ᵥ (R*ᵥ u i)) = (R*R).trace := by
    simpa only [z,one_mulVec,Matrix.one_mul,transformed_score_covariance,parseval,sym,Matrix.mul_one]
      using quadratic_score_trace z (1 : Square d)
  rw [e]

#print axioms head_lower_score_sum

end
end VolumePaper.ExpansionSpectralMean
