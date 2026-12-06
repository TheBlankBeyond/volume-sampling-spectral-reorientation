import VolumePaper.PairEndDirectCorrectionBound

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The squared tail covariance of the actual spectrum is bounded above by
its spectral cap times the first moment. -/
theorem physical_squared_tail_cap {n : ℕ} (v : Fin n → ℝ) (a : ℝ)
    (lo : ∀i,0≤v i) (cap : ∀i,v i≤a) (O : Square n) (ho : Orthogonal O) :
    (a • orientation v O-orientation v O*orientation v O).PosSemidef := by
  let D := diagonal v
  have square : orientation v O*orientation v O=O*(D*D)*Oᵀ := by
    simp only [orientation,D,Matrix.mul_assoc,←Matrix.mul_assoc Oᵀ O,show Oᵀ*O=1 from ho,Matrix.one_mul]
  have H : (a • D-D*D).PosSemidef := by
    have eq : a • D-D*D=diagonal (fun j => a*v j-v j*v j) := by
      dsimp only [D]; rw [diagonal_mul_diagonal,←diagonal_smul,←diagonal_sub]; rfl
    rw [eq]
    apply posSemidef_diagonal_iff.mpr
    intro j
    nlinarith only [mul_nonneg (lo j) (sub_nonneg.mpr (cap j))]
  rw [square]
  have hh := H.mul_mul_conjTranspose_same O
  change (O*(a • D-D*D)*Oᵀ).PosSemidef at hh
  simpa only [orientation,D,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using hh

/-- Finite physical lower bound for every nonsingular selected head basis,
with the exact interpolation covariance from the actual tail. -/
theorem spectral_support_floor {n : ℕ} (I : Finset (Fin n)) (K T : Square n)
    (hp : K.PosDef) (W : Matrix (Fin n) I ℝ) (D : Matrix I I ℝ)
    (dp : D.PosDef) (tp : T.PosSemidef) (orth : Wᵀ*W=1) (tw : T*W=0)
    (decomp : K=W*D*Wᵀ+T) (hX : (W.submatrix Subtype.val id).det≠0)
    (a b : ℝ) (bp : 0<b) (head : (D-b • 1).PosSemidef) (cap : (a • T-T*T).PosSemidef) :
    let X : Matrix I I ℝ := W.submatrix Subtype.val id
    let Q := X⁻¹*principal T I*X⁻¹ᵀ
    T.trace+Q.trace-((Q*Q).trace+a*Q.trace)/b ≤ residual K I := by
  let X : Matrix I I ℝ := W.submatrix Subtype.val id
  let Q := X⁻¹*principal T I*X⁻¹ᵀ
  let E := X⁻¹*principal (T*T) I*X⁻¹ᵀ
  obtain ⟨qp,ep,eq⟩ := spectral_cross_correction I K T hp W D dp tp orth tw decomp hX
  have ce := correction_tail_cap I T a cap X⁻¹
  have bound := interpolation_correction_bound D Q E b a bp head qp ep ce
  rw [eq]
  exact sub_le_sub_left bound _

end
end VolumePaper.PairEnd
