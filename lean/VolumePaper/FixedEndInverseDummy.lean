import VolumePaper.FixedEndInverseRidge

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

/-- Completing the comparator by zero-signal labels can only make its
cost larger than completing with ordinary observations, at any rank. -/
theorem inverse_dummy_rows {g b n r : ℕ} (s : ℝ) (hs : 0<s) (B : Square r)
    (V : RMat n r) (f : Fin g→Fin n) (j : Fin n) :
    let f' : Fin (g+b)→Fin n := fun i => Fin.addCases f (fun _ : Fin b => j) i
    inverseRidge s B (V.submatrix f' id) ≤
      (b:ℝ)/s+inverseRidge s B (V.submatrix f id) := by
  let f' : Fin (g+b)→Fin n := fun i => Fin.addCases f (fun _ : Fin b => j) i
  let X := V.submatrix f id*B
  let Y := V.submatrix f' id*B
  have e : Yᵀ*Y=Xᵀ*X+(b:ℝ) • vecMulVec ((V*B) j) ((V*B) j) := by
    ext i l
    rw [Matrix.mul_apply,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_add]
    simp [X,Y,f',Matrix.mul_apply,Matrix.transpose_apply,vecMulVec_apply]
  let A := s • (1 : Square r)+Xᵀ*X
  let T := s • (1 : Square r)+Yᵀ*Y
  have ap : A.PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X)
  have tp : T.PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self Y)
  have p : (T-A).PosSemidef := by
    have eq : T-A=(b:ℝ) • vecMulVec ((V*B) j) ((V*B) j) := by
      dsimp only [T,A]
      rw [e]
      abel
    rw [eq]
    exact (VolumePaper.Design.rankOne_posSemidef _).smul (Nat.cast_nonneg _)
  have low := VolumePaper.PairEnd.trace_inv_antitone T A tp ap p
  change (s • (1 : Square (g+b))+Y*Yᵀ)⁻¹.trace ≤
    (b:ℝ)/s+(s • (1 : Square g)+X*Xᵀ)⁻¹.trace
  rw [inverse_rectangular_ridge Y s hs,inverse_rectangular_ridge X s hs]
  change (((g+b:ℕ):ℝ)-r)/s+T⁻¹.trace ≤ (b:ℝ)/s+(((g:ℝ)-r)/s+A⁻¹.trace)
  push_cast
  rw [show ((g:ℝ)+b-r)/s=(b:ℝ)/s+((g:ℝ)-r)/s by ring]
  linarith only [low]

#print axioms inverse_dummy_rows

end
end VolumePaper.FixedEnd
