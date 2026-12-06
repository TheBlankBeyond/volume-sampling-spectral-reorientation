import VolumePaper.MultiEndOrder
import VolumePaper.MultiEndRidge
import Mathlib.Data.Matrix.ColumnRowPartitioned

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- Generalized least-squares lower bound in covariance form. P describes
signal loadings, and C is any physical linear estimator reproducing signal
coordinates. -/
theorem linear_estimator_floor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (K : Matrix ι ι ℝ) (hK : K.PosDef)
    (P : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (left : C*P=1) :
    (C*K*Cᵀ-(Pᵀ*K⁻¹*P)⁻¹).PosSemidef := by
  let A := Pᵀ*K⁻¹*P
  have hA : A.PosDef := by
    apply hK.inv.conjTranspose_mul_mul_same
    intro x y eq
    have h := congrArg (fun z => C *ᵥ z) eq
    simpa only [mulVec_mulVec,left,one_mulVec] using h
  let B := A⁻¹*Pᵀ*K⁻¹
  have bt : Bᵀ=K⁻¹*P*A⁻¹ := by
    simp only [B,transpose_mul,transpose_transpose,show K⁻¹.transpose=K⁻¹ from hK.inv.isHermitian,
      show A⁻¹.transpose=A⁻¹ from hA.inv.isHermitian,Matrix.mul_assoc]
  have Kinv := (Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit
  have Ainv := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have bk : B*K=A⁻¹*Pᵀ := by
    rw [show B=A⁻¹*Pᵀ*K⁻¹ from rfl,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ Kinv,Matrix.mul_one]
  have bp : B*P=1 := by
    calc
      _ = A⁻¹*A := by simp only [A,B,Matrix.mul_assoc]
      _ = 1 := Matrix.nonsing_inv_mul _ Ainv
  have oneSide (T : Matrix κ ι ℝ) (hT : T*P=1) : B*K*Tᵀ=A⁻¹ := by
    rw [bk,Matrix.mul_assoc,←transpose_mul,hT,transpose_one,Matrix.mul_one]
  have other : C*K*Bᵀ=A⁻¹ := by
    have tmp := congrArg Matrix.transpose (oneSide C left)
    simpa only [transpose_mul,transpose_transpose,show Kᵀ=K from hK.isHermitian,
      show A⁻¹.transpose=A⁻¹ from hA.inv.isHermitian,Matrix.mul_assoc] using tmp
  have pos := hK.posSemidef.mul_mul_conjTranspose_same (C-B)
  change ((C-B)*K*(C-B)ᵀ).PosSemidef at pos
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
    other,oneSide C left,oneSide B bp] at pos
  convert pos using 1 <;> abel

/-- Head posterior cost for any estimator in one square observed block,
with head variance at least L and independent observation noise at least η.
The frame tuple may contain repeated labels. -/
theorem direct_block_estimator {h t : ℕ} (U : RMat h t) (f : Fin t → Fin h)
    (C : Square t) {L η : ℝ} (hL : 0<L) (hη : 0<η) :
    let X := U.submatrix f id
    let T := (1 : Square t)-C*X
    η*basisCost U/(1+η*basisCost U/L) ≤ (L • (T*Tᵀ)+η • (C*Cᵀ)).trace := by
  let X := U.submatrix f id
  let T := (1 : Square t)-C*X
  let I := (1 : Square t)
  let K := fromBlocks (L • I) 0 0 (η • I)
  let P := fromRows I X
  let J := fromCols T C
  have diagConst (a : ℝ) : a • I=diagonal (fun _ => a) := by
    ext i j
    by_cases eq : i=j <;> simp [I,eq,Matrix.one_apply,diagonal_apply]
  have hK : K.PosDef := by
    rw [show K=fromBlocks (L • I) 0 0 (η • I) from rfl,diagConst,diagConst,fromBlocks_diagonal]
    apply posDef_diagonal_iff.mpr
    intro j
    cases j with
    | inl _ => exact hL
    | inr _ => exact hη
  have hJ : J*P=1 := by
    rw [show J=fromCols T C from rfl,show P=fromRows I X from rfl,fromCols_mul_fromRows]
    simp [I,T]
  have Ki : K⁻¹ = fromBlocks (L⁻¹ • I) 0 0 (η⁻¹ • I) := by
    apply Matrix.inv_eq_right_inv
    rw [show K=fromBlocks _ _ _ _ from rfl,fromBlocks_multiply]
    simp [I,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hL.ne',hη.ne',fromBlocks_one]
  have kk : J*K*Jᵀ=L • (T*Tᵀ)+η • (C*Cᵀ) := by
    simp only [J,K,transpose_fromCols,fromCols_mul_fromBlocks,fromCols_mul_fromRows,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_smul,
      I,Matrix.mul_one,Matrix.smul_mul]
  have pp : Pᵀ*K⁻¹*P=L⁻¹ • I + η⁻¹ • (Xᵀ*X) := by
    rw [Ki]
    simp only [P,transpose_fromRows,fromCols_mul_fromBlocks,fromCols_mul_fromRows,
      Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,Matrix.mul_smul,I,transpose_one,
      Matrix.mul_one,Matrix.smul_mul]
  have H := (linear_estimator_floor K hK P J hJ).trace_nonneg
  rw [trace_sub,kk,pp] at H
  have hg : (Xᵀ*X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self X
  have gramSwitch : (L⁻¹ • I+η⁻¹ • (X*Xᵀ))⁻¹.trace=(L⁻¹ • I+η⁻¹ • (Xᵀ*X))⁻¹.trace := by
    have G := (Matrix.PosDef.one.smul (inv_pos.mpr hL)).add_posSemidef (hg.smul (inv_nonneg.mpr hη.le))
    let A := (L⁻¹ • I+η⁻¹ • (X*Xᵀ))
    let B := (L⁻¹ • I+η⁻¹ • (Xᵀ*X))
    have G' := (Matrix.PosDef.one.smul (inv_pos.mpr hL)).add_posSemidef
      ((Matrix.posSemidef_self_mul_conjTranspose X).smul (inv_nonneg.mpr hη.le))
    change A.PosDef at G'
    change B.PosDef at G
    have rel : A*X=X*B := by
      simp only [A,B,I,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
        Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    have intertwined : A⁻¹*X=X*B⁻¹ := by
      calc
        A⁻¹*X = A⁻¹*X*(B*B⁻¹) := by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit),Matrix.mul_one]
        _ = A⁻¹*(X*B)*B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = X*B⁻¹ := by rw [← rel,← Matrix.mul_assoc A⁻¹,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp G'.isUnit),Matrix.one_mul]
    have ta := congrArg Matrix.trace (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det _).mp G'.isUnit))
    have tb := congrArg Matrix.trace (Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp G.isUnit))
    change (A⁻¹*(L⁻¹ • I+η⁻¹ • (X*Xᵀ))).trace = _ at ta
    change ((L⁻¹ • I+η⁻¹ • (Xᵀ*X))*B⁻¹).trace = _ at tb
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,I,Matrix.mul_one,
      Matrix.one_mul,trace_add,trace_smul,smul_eq_mul] at ta tb
    have eq : (A⁻¹*(X*Xᵀ)).trace = (Xᵀ*X*B⁻¹).trace := by
      rw [←Matrix.mul_assoc,intertwined,trace_mul_cycle,Matrix.mul_assoc]
    change A⁻¹.trace=B⁻¹.trace
    apply (mul_right_inj' (inv_ne_zero hL.ne')).mp
    linarith only [ta,tb,congrArg (fun z => η⁻¹*z) eq]
  have tuple := tuple_regularized_trace U f (inv_pos.mpr hL) (inv_pos.mpr hη)
  change basisCost U/(η⁻¹+L⁻¹*basisCost U) ≤ _ at tuple
  have h : η*basisCost U/(1+η*basisCost U/L)=basisCost U/(η⁻¹+L⁻¹*basisCost U) := by
    field_simp [hL.ne',hη.ne']
  rw [←gramSwitch] at H
  exact h.le.trans (tuple.trans (sub_nonneg.mp H))

#print axioms direct_block_estimator
end VolumePaper.MultiEnd
