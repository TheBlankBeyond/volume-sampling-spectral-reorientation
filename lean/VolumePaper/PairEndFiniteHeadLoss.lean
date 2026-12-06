import VolumePaper.PairEndDirectTwoCorrection
import VolumePaper.MultiEndOrder
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped MatrixOrder
noncomputable section

/-- Bound the exact rotated covariance correction by the finite endpoint
    expression, retaining the asymmetry of the two leading eigenvalues. -/
theorem finite_rotated_head_loss (Q : Square 2) (a b A g η : ℝ)
    (bp : 0<b) (ord : b≤a) (Ap : 0≤A) (gp : 0≤g) (tr : Q.trace=η)
    (floor : (Q-g • 1).PosSemidef) (angle : Q 1 1≤3*η/4-g/2) :
    let D := diagonal ![a,b]
    let h := b/a
    b*((D+Q)⁻¹*(Q*Q+A • Q)).trace≤
      (η+A)*((3+h)*η/4-(1-h)*g/2)-(1+h)*g*(η-g) := by
  let D : Square 2 := diagonal ![a,b]
  let h := b/a
  let L := Q*Q+A • Q
  let t := h*Q 0 0+Q 1 1
  have ap : 0<a := bp.trans_le ord
  have hp : 0≤h := div_nonneg bp.le ap.le
  have h1 : h≤1 := (div_le_one ap).mpr ord
  have qp : Q.PosSemidef := by
    have rank : (g • (1:Square 2)).PosSemidef := PosSemidef.one.smul gp
    convert floor.add rank using 1 <;> abel
  have dp : D.PosDef := posDef_diagonal_iff.mpr (by intro i; fin_cases i <;> assumption)
  have below := VolumePaper.MultiEnd.inverse_difference_psd dp (dp.add_posSemidef qp)
    (show (D+Q-D).PosSemidef by simpa using qp)
  have square : (Q*Q).PosSemidef := by
    simpa only [show Qᴴ=Q from qp.isHermitian] using Matrix.posSemidef_conjTranspose_mul_self Q
  have lp : L.PosSemidef := square.add (qp.smul Ap)
  have monotone : 0≤((D⁻¹-(D+Q)⁻¹)*L).trace := by
    obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp lp.nonneg
    rw [hZ]
    have H := (below.mul_mul_conjTranspose_same Z).trace_nonneg
    rw [trace_mul_cycle,Matrix.mul_assoc] at H
    rw [trace_mul_comm,Matrix.mul_assoc]
    exact H
  rw [sub_mul,trace_sub] at monotone
  have dinv : D⁻¹=diagonal ![a⁻¹,b⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,←diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [ap.ne',bp.ne']
  have base : b*(D⁻¹*L).trace=(η+A)*t-(1+h)*Q.det := by
    rw [dinv,←tr]
    simp [L,h,t,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two,
      Matrix.diagonal_apply,show (0:Fin 2)≠1 by decide]
    field_simp [bp.ne',ap.ne']
    ring
  have e0 : 0≤η := tr ▸ qp.trace_nonneg
  have cap : t≤(3+h)*η/4-(1-h)*g/2 := by
    have sum : Q 0 0+Q 1 1=η := by simpa only [trace_fin_two] using tr
    dsimp only [t]
    nlinarith only [mul_le_mul_of_nonneg_left angle (sub_nonneg.mpr h1),congrArg (h*·) sum]
  have det := (two_head_floor_invariants Q g floor).2
  rw [tr] at det
  change b*((D+Q)⁻¹*L).trace≤_
  refine (mul_le_mul_of_nonneg_left (sub_nonneg.mp monotone) bp.le).trans ?_
  rw [base]
  nlinarith only [mul_le_mul_of_nonneg_left cap (add_nonneg e0 Ap),
    mul_le_mul_of_nonneg_left det (show 0≤1+h by linarith only [hp])]

end
end VolumePaper.PairEnd
