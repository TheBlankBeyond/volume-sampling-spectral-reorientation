import VolumePaper.FrameModel

namespace VolumePaper.Model
open Matrix Finset

/-- For a square row selection represented on the physical row labels, the
Gram inverse trace is exactly the square of the inverse Frobenius norm. -/
theorem inverse_gram_eq_frobenius_sq {n d : ℕ} (U : RMat n d)
    (J : Finset (Fin n)) (e : J ≃ Fin d) :
    (gram U J)⁻¹.trace =
      ∑ i : J, ∑ j : J, (((rows U J).submatrix id e)⁻¹ i j)^2 := by
  classical
  let A : Matrix J J ℝ := (rows U J).submatrix id e
  have hgram : gram U J = A * A.transpose := by
    unfold gram A
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  change _ = ∑ i : J, ∑ j : J, (A⁻¹ i j)^2
  rw [hgram, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

end VolumePaper.Model
