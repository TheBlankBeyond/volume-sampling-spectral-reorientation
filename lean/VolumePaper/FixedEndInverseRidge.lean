import VolumePaper.FixedEndSignalBound
import VolumePaper.FixedEndPatternLimit
import VolumePaper.MatchedComplement

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- The positive ridge version of the rectangular resolvent identity. -/
theorem inverse_rectangular_ridge {k r : ℕ} (Y : RMat k r) (s : ℝ) (hs : 0<s) :
    (s • (1 : Square k)+Y*Yᵀ)⁻¹.trace =
      ((k:ℝ)-r)/s+(s • (1 : Square r)+Yᵀ*Y)⁻¹.trace := by
  let M := s • (1 : Square k)+Y*Yᵀ
  let N := s • (1 : Square r)+Yᵀ*Y
  have hp : M.PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose Y)
  have hq : N.PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self Y)
  have eqM : (-s) • (1 : Square k)-Y*Yᵀ=(-1:ℝ) • M := by simp [M]; abel
  have eqN : (-s) • (1 : Square r)-Yᵀ*Y=(-1:ℝ) • N := by simp [N]; abel
  have unit : IsUnit ((-s) • (1 : Square r)-Yᵀ*Y).det := by
    rw [eqN,Matrix.det_smul]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hq.det_pos.ne')
  have H := rectangular_complement_trace Y (-s) (neg_ne_zero.mpr hs.ne') unit
  rw [eqM,eqN,inv_smul_real M (by norm_num) hp.det_pos.ne',inv_smul_real N (by norm_num) hq.det_pos.ne',
    trace_smul,trace_smul] at H
  simp only [Fintype.card_fin,inv_neg,inv_one,smul_eq_mul,neg_one_mul,div_neg] at H
  change M⁻¹.trace=_+N⁻¹.trace
  linarith only [H]

/-- The coefficient matrix is BBᵀ; taking B diagonal with entries √a designs
the manuscript's exact virtual inverse score for head strengths a. -/
def inverseRidge {r k : ℕ} (s : ℝ) (B : Square r) (X : RMat k r) : ℝ :=
  (s • (1 : Square k)+(X*B)*(X*B)ᵀ)⁻¹.trace

theorem inverse_ridge_continuous {r k : ℕ} (s : ℝ) (hs : 0<s) (B : Square r) :
    Continuous (inverseRidge (k:=k) s B) := by
  let M := fun X : RMat k r => s • (1 : Square k)+(X*B)*(X*B)ᵀ
  have hc : Continuous M := by unfold M; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro X
  have pd : (M X).PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose (X*B))
  apply continuous_id.matrix_trace.continuousAt.comp
  apply ContinuousAt.comp (g := fun Z : Square k => Z⁻¹) _ hc.continuousAt
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ pd.det_pos.ne'

/-- Exact weighted count formula, valid with repeated row labels. -/
theorem inverse_ridge_word {n k r : ℕ} (s : ℝ) (hs : 0<s) (B : Square r)
    (U : RMat n r) (d : Fin n → ℝ) (f : Fin k → Fin n) :
    inverseRidge s B (Matrix.submatrix (fun j a => d j*U j a : RMat n r) f id)=
      ((k:ℝ)-r)/s+
      (s • (1 : Square r)+(U*B)ᵀ*diagonal (fun j => (wordCount f j:ℝ)*(d j)^2)*(U*B))⁻¹.trace := by
  let G := U*B
  let W : RMat n r := fun j a => d j*G j a
  have eq : (Matrix.submatrix (fun j a => d j*U j a : RMat n r) f id)*B=W.submatrix f id := by
    ext i j
    simp [G,W,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  rw [inverseRidge,eq,inverse_rectangular_ridge _ _ hs,word_count_gram]
  congr 4
  ext a b
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  apply sum_congr rfl
  intro j _
  dsimp [W,G]
  ring

end
end VolumePaper.FixedEnd

