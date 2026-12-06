import VolumePaper.PairEndDirectTightCorrection
import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical MatrixOrder
noncomputable section

theorem covariance_inverse_antitone {n : ℕ} (X Y : Square n) (px : X.PosDef) (py : Y.PosDef)
    (order : (Y-X).PosSemidef) : (X⁻¹-Y⁻¹).PosSemidef := by
  let Z := X⁻¹-Y⁻¹
  have sym : Zᴴ=Z := px.inv.isHermitian.sub py.inv.isHermitian
  have h₁ := px.posSemidef.mul_mul_conjTranspose_same Z
  have h₂ := order.mul_mul_conjTranspose_same Y⁻¹
  rw [sym] at h₁
  rw [py.inv.isHermitian.eq] at h₂
  have xi := (Matrix.isUnit_iff_isUnit_det X).mp px.isUnit
  have yi := (Matrix.isUnit_iff_isUnit_det Y).mp py.isUnit
  convert h₁.add h₂ using 1
  dsimp only [Z]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_nonsing_inv X xi,
    Matrix.mul_nonsing_inv Y yi,Matrix.nonsing_inv_mul X xi,Matrix.mul_one,
    ←Matrix.mul_assoc X⁻¹ X,Matrix.nonsing_inv_mul X xi,Matrix.one_mul]
  abel

/-- The symmetric grouped merit at the actual physical trace, including the
border cases of repeated interpolation eigenvalues or zero covariance floor. -/
theorem symmetric_two_head_comparison (Q : Square 2) (a b A g : ℝ)
    (bp : 0<b) (ba : b≤a) (Ap : 0≤A) (Ab : A≤b) (gp : 0≤g) (fl : (Q-g • 1).PosSemidef) :
    let D : Square 2 := diagonal ![a,b]
    (b-A)*((Q.trace-g)/(b+(Q.trace-g))+g/(b+g)) ≤ Q.trace-((D+Q)⁻¹*(Q*Q+A • Q)).trace := by
  let D : Square 2 := diagonal ![a,b]
  let B : Square 2 := diagonal ![b,b]
  have qp : Q.PosSemidef := by
    convert fl.add (PosSemidef.one.smul gp) using 1 <;> abel
  have dp : D.PosDef := posDef_diagonal_iff.mpr (by intro i;fin_cases i <;> first | exact bp.trans_le ba | exact bp)
  have bpos : B.PosDef := posDef_diagonal_iff.mpr (by intro i;fin_cases i <;> exact bp)
  have order : (D+Q-(B+Q)).PosSemidef := by
    have eq : D+Q-(B+Q)=diagonal ![a-b,0] := by
      ext i j;fin_cases i <;> fin_cases j <;> simp [D,B] <;> ring
    rw [eq]
    exact posSemidef_diagonal_iff.mpr (by intro i;fin_cases i <;> first | exact sub_nonneg.mpr ba | exact le_rfl)
  have H := covariance_inverse_antitone (B+Q) (D+Q) (bpos.add_posSemidef qp) (dp.add_posSemidef qp) order
  have ps : (Q*Q).PosSemidef := by simpa only [qp.isHermitian.eq] using posSemidef_conjTranspose_mul_self Q
  have cmp := nonneg_product_trace _ _ H (ps.add (qp.smul Ap))
  rw [Matrix.sub_mul,trace_sub] at cmp
  change _≤Q.trace-((D+Q)⁻¹*(Q*Q+A • Q)).trace
  apply le_trans _ (sub_le_sub_left (sub_nonneg.mp cmp) Q.trace)
  rw [show Q.trace-((B+Q)⁻¹*(Q*Q+A • Q)).trace=_ from two_head_correction_formula Q b b A bp bp qp]
  have ⟨tg,dg⟩ := two_head_floor_invariants Q g fl
  have dpos := qp.det_nonneg
  have tn := qp.trace_nonneg
  rw [show b*Q 0 0+b*Q 1 1=b*Q.trace by rw [Matrix.trace_fin_two]; ring]
  have one : 0<b+(Q.trace-g) := by linarith
  have two : 0<b+g := by linarith
  have three : 0<b*b+b*Q.trace+Q.det := by positivity
  rw [div_add_div _ _ one.ne' two.ne',←mul_div_assoc,div_le_div_iff₀ (mul_pos one two) three]
  nlinarith only [mul_nonneg (sub_nonneg.mpr Ab)
    (mul_nonneg bp.le (mul_nonneg (by linarith : 0≤2*b+Q.trace) (sub_nonneg.mpr dg)))]

end
end VolumePaper.PairEnd
