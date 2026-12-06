import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Every missing coordinate contributes at least its common inverse
floor. This strengthens principal inverse-trace monotonicity by the
exact cardinality deficit. -/
theorem inverse_trace_subset_floor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (hA : A.PosDef) (f : κ ↪ ι)
    (c : ℝ) (floor : ∀ i,c≤A⁻¹ i i) :
    (A.submatrix f f)⁻¹.trace+c*((Fintype.card ι:ℝ)-Fintype.card κ)≤A⁻¹.trace := by
  classical
  let P := (1 : Matrix ι ι ℝ).submatrix id f
  have select (M : Matrix ι ι ℝ) : Pᵀ*M*P=M.submatrix f f := by
    dsimp only [P]
    rw [transpose_submatrix,transpose_one]
    change (1 : Matrix ι ι ℝ).submatrix f (Equiv.refl _) * M *
      (1 : Matrix ι ι ℝ).submatrix (Equiv.refl _) f = _
    rw [one_submatrix_mul,mul_submatrix_one]
    rfl
  have hp : Pᵀ*P=1 := by
    have h := select 1
    rw [Matrix.mul_one] at h
    exact h.trans (by ext i j; simp [Matrix.submatrix_apply,Matrix.one_apply,f.injective.eq_iff])
  have H := (compressed_inverse_difference A hA P hp).trace_nonneg
  rw [select,select,trace_sub] at H
  let F : Finset ι := univ.map f
  have part : ((A⁻¹).submatrix f f).trace=∑i∈F,A⁻¹ i i := by
    rw [sum_map]
    rfl
  have whole : (∑i∈F,A⁻¹ i i)+(∑i∈Fᶜ,A⁻¹ i i)=A⁻¹.trace := by
    unfold Matrix.trace
    exact sum_add_sum_compl F _
  have extra : ∑i∈Fᶜ,c≤∑i∈Fᶜ,A⁻¹ i i := sum_le_sum (fun i _=>floor i)
  rw [sum_const,nsmul_eq_mul,card_compl,Nat.cast_sub (card_le_univ F),card_map,card_univ] at extra
  rw [part] at H
  linarith only [whole,extra,H]

#print axioms inverse_trace_subset_floor
end VolumePaper.MultiEnd
