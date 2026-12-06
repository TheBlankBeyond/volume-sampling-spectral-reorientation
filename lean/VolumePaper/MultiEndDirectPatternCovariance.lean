import VolumePaper.MultiEndDirectRevelation
import VolumePaper.MultiEndDirectSubtypeVariance

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- The post-reveal singleton covariance depends only on the chosen
contrast rows and local variances, including when their Gram is singular. -/
theorem direct_pattern_covariance {q b e : ℕ} (X : RMat q b) (Y : RMat e b)
    (a : Fin q→ℝ) (ap : ∀i,0≤a i) {K A : ℝ} (kp : 0≤K)
    (rowCap : (K • (1 : Square q)-X*Xᵀ).PosSemidef)
    (colCap : (K • (1 : Square b)-Xᵀ*X).PosSemidef)
    (localCap : ∀i,a i≤A) :
    ∃t : ℕ,∃W : RMat b t,Parseval W ∧ Y*W=0 ∧
      let D := (X*W)*(X*W)ᵀ+diagonal a
      D.PosSemidef ∧ ((K+A) • (1 : Square q)-D).PosSemidef ∧
      (X*Xᵀ).trace+(∑i,a i)-e*K≤D.trace := by
  obtain ⟨t,_,dim,W,pw,kill⟩ := direct_revelation_kernel Y
  obtain ⟨gp,diff,loss⟩ := direct_revelation_trace X W pw colCap
  have loc : (A • (1 : Square q)-diagonal a).PosSemidef := by
    have eq : A • (1 : Square q)-diagonal a=diagonal (fun i=>A-a i) := by
      ext i j;by_cases h : i=j <;> simp [h,Matrix.one_apply,diagonal_apply]
    rw [eq];exact posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (localCap i))
  refine ⟨t,W,pw,kill,gp.add (posSemidef_diagonal_iff.mpr ap),?_,?_⟩
  · have h := (rowCap.add diff).add loc
    rw [add_smul]
    convert h using 1 <;> abel
  · rw [trace_add,trace_diagonal]
    have d : (b:ℝ)-t≤e := by exact_mod_cast (show (b:ℤ)-t≤e by omega)
    linarith only [loss,mul_le_mul_of_nonneg_left d kp]

theorem direct_hidden_head_price {r s : ℕ} (R : RMat s r) (C : RMat r s) :
    (r:ℝ)-s≤((1-C*R)*((1-C*R)ᵀ):Square r).trace := by
  obtain ⟨v,_,dim,V,pv,kill⟩ := direct_revelation_kernel R
  let T := (1 : Square r)-C*R
  have kept : T*V=V := by simp [T,Matrix.sub_mul,Matrix.mul_assoc,kill]
  have lower := parseval_contracts_trace V pv Tᵀ
  rw [←transpose_mul,transpose_transpose,kept,show Vᵀ*V=1 from pv,
    trace_one,Fintype.card_fin,trace_mul_comm Tᵀ,transpose_transpose] at lower
  have debit : (r:ℝ)-s≤v := by exact_mod_cast (show (r:ℤ)-s≤v by omega)
  exact debit.trans lower

end VolumePaper.MultiEnd

