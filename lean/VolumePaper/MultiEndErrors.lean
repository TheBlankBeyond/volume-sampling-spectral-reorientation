import VolumePaper.MultiEndPosterior
import VolumePaper.FixedEndGroups

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped BigOperators

/-- In the actual physical experiment a common matrix of estimation
coefficients attains each individual posterior error on the original
eigenvectors. The finite sum contains every physical head and noise mode. -/
theorem physical_row_errors {n : ℕ} (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (O : Square n) (hO : Orthogonal O) (I : Finset (Fin n)) :
    let K := orientation v O
    let Z := Oᵀ*inclusion I
    let H := Z*(principal K I)⁻¹*Zᵀ
    ∃ C : Matrix (Fin n) I ℝ, ∀ j,
      v j*(1-v j*H j j) = ∑ z,v z*
        ((if j=z then 1 else 0)- ∑ i : I,C j i*O i z)^2 := by
  let K := orientation v O
  let G := principal K I
  let D := diagonal v
  let S := inclusion I
  let X : Matrix I (Fin n) ℝ := O.submatrix Subtype.val id
  let C := D*Xᵀ*G⁻¹
  let M := (1 : Square n)-C*X
  have hG : G.PosDef := (orientation_posDef v hv O hO).submatrix Subtype.val_injective
  have comp (A : Square n) : Sᵀ*A*S=principal A I := by
    dsimp only [S,inclusion]
    rw [transpose_submatrix,transpose_one]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * A *
      (1 : Square n).submatrix (Equiv.refl _) Subtype.val = _
    rw [one_submatrix_mul,mul_submatrix_one]
    rfl
  have ZX : Sᵀ*O=X := by
    dsimp only [S,inclusion]
    rw [transpose_submatrix,transpose_one]
    exact one_submatrix_mul _ (Equiv.refl _) O
  have ZX' : Oᵀ*S=Xᵀ := by
    rw [←ZX,transpose_mul,transpose_transpose]
  have gram : G=X*D*Xᵀ := by
    rw [←ZX',←ZX,show G=principal K I from rfl,←comp K]
    simp only [K,orientation,D,Matrix.mul_assoc]
  have err := actual_head_posterior D (Matrix.isHermitian_diagonal v)
    X G hG
  have equalCov : M*D*Mᵀ = D-D*(Xᵀ*G⁻¹*X)*D := by
    change (M*D*Mᵀ + C*(G-X*D*Xᵀ)*Cᵀ) = _ at err
    rwa [show G-X*D*Xᵀ=0 from sub_eq_zero.mpr gram,Matrix.mul_zero,Matrix.zero_mul,add_zero] at err
  refine ⟨C,?_⟩
  intro j
  have h := congrArg (fun T : Square n => T j j) equalCov.symm
  change v j*(1-v j*(Oᵀ*S*G⁻¹*(Oᵀ*S)ᵀ) j j) = _
  rw [ZX',transpose_transpose]
  dsimp only at h
  simp only [D,Matrix.sub_apply,Matrix.diagonal_apply_eq,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  have formula : (M*D*Mᵀ) j j=∑ z,v z*(M j z)^2 := by
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro z _
    change (M*diagonal v) j z*M j z=_
    rw [Matrix.mul_diagonal]
    ring
  calc
    _ = v j-v j*(Xᵀ*G⁻¹*X) j j*v j := by ring
    _ = _ := by
      calc
        _ = (M*D*Mᵀ) j j := h
        _ = _ := formula.trans (by
          apply sum_congr rfl
          intro z _
          rfl)

#print axioms physical_row_errors
end VolumePaper.MultiEnd
