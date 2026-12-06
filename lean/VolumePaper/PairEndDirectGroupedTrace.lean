import VolumePaper.PairEndDirectCorrection
import Mathlib.Tactic.FieldSimp

namespace VolumePaper.PairEnd
open Matrix Finset
open scoped BigOperators Classical
noncomputable section

/-- The trace in a cross-group basis is explicit for any number of groups.
s is the squared loading of the omitted group, w lists the other loadings,
and t lists the actual contrast masses of the observed groups. -/
theorem rank_one_interpolation_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (w t : ι → ℝ) (s A : ℝ) (hs : 0<s)
    (norm : w ⬝ᵥ w=1-s) (hX : X*Xᵀ=1-vecMulVec w w) :
    X.det≠0 ∧
      (X⁻¹*(A • vecMulVec w w+diagonal t)*X⁻¹ᵀ).trace=
        (∑ i,t i)+(A*(1-s)+∑ i,t i*w i^2)/s := by
  let P := vecMulVec w w
  let J := (1 : Matrix ι ι ℝ)+s⁻¹ • P
  have pp : P*P=(1-s) • P := by
    rw [show P=vecMulVec w w from rfl,vecMulVec_mul_vecMulVec,vecMulVec_smul,norm]
  have tt : P.trace=1-s := by simp [P,norm]
  have rhs : (X*Xᵀ)*J=1 := by
    rw [hX]
    change (1-P)*(1+s⁻¹ • P)=1
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,pp,smul_smul]
    have scalar : s⁻¹*(1-s)=s⁻¹-1 := by field_simp [hs.ne']
    rw [scalar,sub_smul,one_smul]
    abel
  have hdet : X.det≠0 := by
    have H := congrArg Matrix.det rhs
    rw [det_mul,det_mul,det_transpose,det_one] at H
    intro bad
    simp [bad] at H
  refine ⟨hdet,?_⟩
  have inverse : X⁻¹ᵀ*X⁻¹=J := by
    rw [Matrix.transpose_nonsing_inv,←Matrix.mul_inv_rev]
    exact Matrix.inv_eq_right_inv rhs
  have diagP : (diagonal t*P).trace=∑ i,t i*w i^2 := by
    change (∑i,(diagonal t*P) i i)=_
    simp only [diagonal_mul,P,vecMulVec_apply,pow_two]
  have prod : (A • P+diagonal t)*J=A • P+diagonal t+s⁻¹ • (A • ((1-s) • P)+diagonal t*P) := by
    simp only [J,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,pp]
  change (X⁻¹*(A • P+diagonal t)*X⁻¹ᵀ).trace=_
  rw [trace_mul_cycle,inverse,trace_mul_comm,prod]
  simp only [trace_add,trace_smul,trace_diagonal,smul_eq_mul,tt,diagP]
  field_simp [hs.ne']
  ring

end
end VolumePaper.PairEnd
