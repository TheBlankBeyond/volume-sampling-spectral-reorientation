import VolumePaper.PairEndDirectTightCorrection
import VolumePaper.MultiEndOrder

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model
open scoped BigOperators MatrixOrder Classical
noncomputable section

/-- First-order two-head correction for a prescribed weak axis. -/
theorem correction_upper (Q : Square 2) (a b A : ℝ) (ap : 0<a) (bp : 0<b)
    (A0 : 0≤A) (qp : Q.PosSemidef) :
    let h := b/a
    let D : Square 2 := diagonal ![a,b]
    b*((D+Q)⁻¹*(Q*Q+A • Q)).trace ≤
      (Q.trace+A)*(h*Q.trace+(1-h)*Q 1 1)-(1+h)*Q.det := by
  let D : Square 2 := diagonal ![a,b]
  have dp : D.PosDef := posDef_diagonal_iff.mpr (by intro i;fin_cases i <;> assumption)
  have inv : (D⁻¹-(D+Q)⁻¹).PosSemidef := by
    apply MultiEnd.inverse_difference_psd dp (dp.add_posSemidef qp)
    simpa only [add_sub_cancel_left] using qp
  have sq : (Q*Q).PosSemidef := by
    simpa only [qp.isHermitian.eq] using posSemidef_conjTranspose_mul_self Q
  have pos := nonneg_product_trace _ _ inv (sq.add (qp.smul A0))
  rw [Matrix.sub_mul,trace_sub] at pos
  have L := mul_le_mul_of_nonneg_left (sub_nonneg.mp pos) bp.le
  apply L.trans
  apply le_of_eq
  have dinv : D⁻¹=diagonal (![a⁻¹,b⁻¹] : Fin 2→ℝ) := by
    apply inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,diagonal_mul_diagonal,diagonal_apply,Matrix.one_apply,ap.ne',bp.ne']
  rw [dinv]
  simp [Matrix.trace_fin_two,Matrix.diagonal_mul,Matrix.mul_apply,Fin.sum_univ_two,det_fin_two]
  field_simp [ap.ne',bp.ne']
  ring

end
end VolumePaper.PairEnd.FiveWeak
