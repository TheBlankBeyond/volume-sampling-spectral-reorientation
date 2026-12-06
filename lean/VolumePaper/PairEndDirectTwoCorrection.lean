import VolumePaper.PairEndDirectCovFloor
import VolumePaper.PairEndDirectPhysicalFloor

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped Classical BigOperators
noncomputable section

/-- Exact two-coordinate capped interpolation correction in its original head
coordinates. Every determinant in the denominator is strictly positive. -/
theorem two_head_correction_formula (Q : Square 2) (a b A : ℝ) (ap : 0<a) (bp : 0<b)
    (qp : Q.PosSemidef) :
    let D : Square 2 := diagonal ![a,b]
    let T := b*Q 0 0+a*Q 1 1
    let δ := Q.det
    Q.trace-((D+Q)⁻¹*(Q*Q+A • Q)).trace=
      (a*b*Q.trace-A*T+(a+b-2*A)*δ)/(a*b+T+δ) := by
  let D : Square 2 := diagonal ![a,b]
  have dp : D.PosDef := posDef_diagonal_iff.mpr (by intro i;fin_cases i <;> assumption)
  have pos := (dp.add_posSemidef qp).det_pos
  have sym : Q 1 0=Q 0 1 := congrFun (congrFun qp.isHermitian.eq 0) 1
  have de : (D+Q).det=a*b+(b*Q 0 0+a*Q 1 1)+Q.det := by
    simp [D,det_fin_two,diagonal_apply,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide];ring
  change Q.trace-((D+Q)⁻¹*(Q*Q+A • Q)).trace=_
  rw [←de,Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_mul,trace_smul,smul_eq_mul,adjugate_fin_two]
  field_simp [pos.ne']
  rw [de]
  simp [D,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two,
    Matrix.diagonal_apply,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide,sym]
  ring

/-- A covariance floor controls both the sum and the determinant of the
two physical interpolation eigenvalues. -/
theorem two_head_floor_invariants (Q : Square 2) (g : ℝ) (fl : (Q-g • 1).PosSemidef) :
    2*g≤Q.trace ∧ g*(Q.trace-g)≤Q.det := by
  have p0 := fl.diag_nonneg (i:=0)
  have p1 := fl.diag_nonneg (i:=1)
  have det := fl.det_nonneg
  simp [Matrix.det_fin_two,show (0:Fin 2)≠1 by decide,show (1:Fin 2)≠0 by decide] at det
  simp at p0 p1
  rw [Matrix.trace_fin_two,Matrix.det_fin_two]
  exact ⟨by linarith,by nlinarith only [det]⟩

end
end VolumePaper.PairEnd
