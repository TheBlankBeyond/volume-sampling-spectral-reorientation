import VolumePaper.DesignRounding

namespace VolumePaper.Design
open VolumePaper.Model Matrix Set Finset

theorem covariance_inverse_trace_eq {d : ℕ} (X : Square d) :
    (Xᵀ*X)⁻¹.trace = (X*Xᵀ)⁻¹.trace := by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.trace_mul_comm]

theorem covariance_eq_sum_outer {d : ℕ} (X : Square d) :
    Xᵀ*X = ∑ i, vecMulVec (X i) (X i) := by
  ext j k
  simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,vecMulVec_apply]

/-- The support cost uses exactly the covariance of each nonsingular
ordered tuple. Adding repeated support labels cannot change that cost. -/
theorem basisCost_eq_isotropic_tuple_minimum {m d : ℕ} (V : RMat m d) :
    basisCost V = sInf {x | ∃ f : Fin d → Fin m,
      let A : Square d := ∑ i : Fin d, vecMulVec (V (f i)) (V (f i))
      A.det≠0 ∧ x=A⁻¹.trace} := by
  change sInf (physicalCosts V) = _
  rw [←tupleCosts_eq_physicalCosts]
  congr 1
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    let X := V.submatrix f id
    change X.det ≠ 0 at hf
    refine ⟨f,?_⟩
    change (∑ i : Fin d, vecMulVec (X i) (X i)).det≠0 ∧
      (X*Xᵀ)⁻¹.trace=(∑ i : Fin d, vecMulVec (X i) (X i))⁻¹.trace
    rw [←covariance_eq_sum_outer,Matrix.det_mul,Matrix.det_transpose]
    exact ⟨mul_ne_zero hf hf,(covariance_inverse_trace_eq X).symm⟩
  · rintro ⟨f,hf,rfl⟩
    let X := V.submatrix f id
    change (∑ i : Fin d, vecMulVec (X i) (X i)).det≠0 at hf
    rw [←covariance_eq_sum_outer,Matrix.det_mul,Matrix.det_transpose] at hf
    refine ⟨f,left_ne_zero_of_mul hf,?_⟩
    change (∑ i : Fin d, vecMulVec (X i) (X i))⁻¹.trace=(X*Xᵀ)⁻¹.trace
    rw [←covariance_eq_sum_outer,covariance_inverse_trace_eq]

theorem basisCost_eq_of_row_support {m n d : ℕ} (V : RMat m d) (W : RMat n d)
    (h : Set.range V = Set.range W) : basisCost V=basisCost W := by
  classical
  have hinc {m n : ℕ} (A : RMat m d) (B : RMat n d)
      (hAB : Set.range A ⊆ Set.range B) : tupleCosts A ⊆ tupleCosts B := by
    rintro r ⟨f,hf,hr⟩
    have hrow (i : Fin d) : ∃ j, B j=A (f i) := hAB ⟨f i,rfl⟩
    choose g hg using hrow
    have he : B.submatrix g id = A.submatrix f id := by
      ext i j
      exact congrFun (hg i) j
    exact ⟨g,by rw [he]; exact ⟨hf,hr⟩⟩
  have hh : tupleCosts V=tupleCosts W := subset_antisymm
    (hinc V W h.subset) (hinc W V h.symm.subset)
  change sInf (physicalCosts V)=sInf (physicalCosts W)
  rw [←tupleCosts_eq_physicalCosts,←tupleCosts_eq_physicalCosts,hh]

end VolumePaper.Design
