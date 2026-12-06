import VolumePaper.MultiEndHaarOmissionWitness

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Exact complementary Gram and contractivity on every arbitrary subset
of the actual Haar frame axes and its orthogonal completion. -/
theorem direct_complement_rows {N r b q : ℕ} (α : (Fin r⊕Fin b)≃Fin N)
    (O : Square N) (ort : Orthogonal O) (U : RMat N r) (W : RMat N b)
    (head : ∀i j,O i (α (.inl j))=U i j) (bridge : ∀i j,O i (α (.inr j))=W i j)
    (f : Fin q ↪ Fin N) :
    let R := U.submatrix f id
    let C := W.submatrix f id
    R*Rᵀ+C*Cᵀ=1 ∧ ((1 : Square b)-Cᵀ*C).PosSemidef := by
  let R := U.submatrix f id
  let C := W.submatrix f id
  have row : O*Oᵀ=1 := mul_eq_one_comm.mp ort
  have cw : Wᵀ*W=1 := by
    ext i j
    have eq := congrFun (congrFun (show Oᵀ*O=1 from ort) (α (.inr i))) (α (.inr j))
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,bridge,Matrix.one_apply,α.injective.eq_iff,
      Sum.inr.injEq] using eq
  constructor
  · ext i j
    have eq := congrFun (congrFun row (f i)) (f j)
    rw [Matrix.mul_apply,←α.sum_comp (fun t=>O (f i) t*Oᵀ t (f j)),Fintype.sum_sum_type] at eq
    simpa only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,head,bridge,Matrix.one_apply,
      f.injective.eq_iff,Matrix.submatrix_apply,id_eq] using eq
  · have eq : featureGram W univ=Wᵀ*W := by
      ext i j
      simp [featureGram,Matrix.mul_apply,Matrix.transpose_apply,Matrix.sum_apply,vecMulVec]
    have small := feature_gram_mono W (subset_univ (univ.map f))
    rw [eq,cw,←features_of_labels W f] at small
    exact small

#print axioms direct_complement_rows
end VolumePaper.MultiEnd
