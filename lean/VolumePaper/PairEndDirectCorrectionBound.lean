import VolumePaper.PairEndDirectCorrection
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped MatrixOrder Classical
noncomputable section

private theorem trace_psd_product {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) : 0≤(A*B).trace := by
  obtain ⟨Z,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hb.nonneg
  have H := (ha.mul_mul_conjTranspose_same Z).trace_nonneg
  rw [trace_mul_cycle,Matrix.mul_assoc] at H
  rw [trace_mul_comm,Matrix.mul_assoc]
  exact H

/-- A lower bound on all head variances bounds the true interpolation
correction. The required cap on E is transferred directly from the squared
tail covariance by congruence in the following theorem. -/
theorem interpolation_correction_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D Q E : Matrix ι ι ℝ) (b a : ℝ) (hb : 0<b) (hD : (D-b • 1).PosSemidef)
    (hq : Q.PosSemidef) (he : E.PosSemidef) (cap : (a • Q-E).PosSemidef) :
    ((D+Q)⁻¹*(Q*Q+E)).trace≤((Q*Q).trace+a*Q.trace)/b := by
  have bp : (b • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul hb
  have hs : b • (1 : Matrix ι ι ℝ)≤D+Q := by
    apply Matrix.le_iff.mpr
    convert hD.add hq using 1 <;> abel
  let L := D+Q
  let Z := L-b • 1
  have zpos : Z.PosSemidef := Matrix.le_iff.mp hs
  have lpos : L.PosDef := by
    convert bp.add_posSemidef zpos using 1 <;> dsimp [Z] <;> abel
  have lunit := (Matrix.isUnit_iff_isUnit_det L).mp lpos.isUnit
  have zz : (Z*Z).PosSemidef := by
    simpa only [show Zᴴ=Z from zpos.isHermitian] using Matrix.posSemidef_conjTranspose_mul_self Z
  have poly : (L*L-b • L).PosSemidef := by
    convert zz.add (zpos.smul hb.le) using 1
    dsimp [Z]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.one_mul,smul_sub,smul_smul]
    abel
  have scaled := poly.mul_mul_conjTranspose_same L⁻¹
  rw [show L⁻¹ᴴ=L⁻¹ from lpos.inv.isHermitian,Matrix.mul_sub,Matrix.sub_mul,
    ←Matrix.mul_assoc L⁻¹ L,Matrix.nonsing_inv_mul L lunit,Matrix.one_mul,Matrix.mul_nonsing_inv L lunit,
    Matrix.mul_smul,Matrix.nonsing_inv_mul L lunit,Matrix.smul_mul,Matrix.one_mul] at scaled
  have order : (b⁻¹ • (1 : Matrix ι ι ℝ)-L⁻¹).PosSemidef := by
    simpa [smul_sub,smul_smul,hb.ne'] using scaled.smul (inv_nonneg.mpr hb.le)
  have hqq : (Q*Q).PosSemidef := by
    simpa only [show Qᴴ=Q from hq.isHermitian] using Matrix.posSemidef_conjTranspose_mul_self Q
  have H := trace_psd_product _ _ order (hqq.add he)
  rw [Matrix.sub_mul,trace_sub,Matrix.smul_mul,Matrix.one_mul,trace_smul,trace_add] at H
  have C := cap.trace_nonneg
  rw [trace_sub,trace_smul] at C
  simp only [smul_eq_mul] at H C
  rw [div_eq_inv_mul]
  linarith only [H,mul_le_mul_of_nonneg_left (sub_nonneg.mp C) (inv_nonneg.mpr hb.le)]

/-- The bound on the squared physical tail transfers to the normalized
selected covariance on every cross-group support. -/
theorem correction_tail_cap {n : ℕ} (I : Finset (Fin n)) (T : Square n) (a : ℝ)
    (hcap : (a • T-T*T).PosSemidef) (X : Matrix I I ℝ) :
    (a • (X*principal T I*Xᵀ) - X*principal (T*T) I*Xᵀ).PosSemidef := by
  have H := (hcap.submatrix (Subtype.val : I → Fin n)).mul_mul_conjTranspose_same X
  change (X*(a • principal T I-principal (T*T) I)*Xᵀ).PosSemidef at H
  simpa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] using H

end
end VolumePaper.PairEnd
