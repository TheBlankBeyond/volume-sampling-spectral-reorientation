import VolumePaper.SchurResidualFidelity
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- The physical residual in terms of the two true principal moments
on the chosen physical labels. -/
theorem physical_covariance_moments {n : ℕ} (K : Square n) (hp : K.PosDef) (I : Finset (Fin n)) :
    residual K I = K.trace-((principal K I)⁻¹*principal (K*K) I).trace := by
  rw [←schur_trace_eq_residual _ hp,trace_sub,trace_mul_cycle]
  congr 1
  rw [trace_mul_comm]
  rfl

/-- Exact cross-group interpolation correction in arbitrary head dimension.
X is the invertible observation basis. Its scales cancel in both moments. -/
theorem physical_cross_correction {n : ℕ} (K : Square n) (hp : K.PosDef) (I : Finset (Fin n))
    (D Q E X : Matrix I I ℝ) (hX : X.det≠0) (hDQ : (D+Q).PosDef) (T : ℝ)
    (full : K.trace=T+D.trace) (first : principal K I=X*(D+Q)*Xᵀ)
    (second : principal (K*K) I=X*(D*D+E)*Xᵀ) :
    residual K I=T+Q.trace-((D+Q)⁻¹*(Q*Q+E)).trace := by
  let L := D+Q
  have LX : X⁻¹*X=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX)
  have XT : Xᵀ*Xᵀ⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (by simpa using hX))
  have LL : L⁻¹*L=1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det L).mp hDQ.isUnit)
  have rev (F : Matrix I I ℝ) : ((X*L*Xᵀ)⁻¹*(X*F*Xᵀ)).trace=(L⁻¹*F).trace := by
    rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev]
    have mid : (Xᵀ⁻¹*(L⁻¹*X⁻¹))*(X*F*Xᵀ)=Xᵀ⁻¹*(L⁻¹*F)*Xᵀ := by
      simp only [Matrix.mul_assoc,←Matrix.mul_assoc X⁻¹ X,LX,Matrix.one_mul]
    rw [mid,trace_mul_cycle,XT,Matrix.one_mul]
  have ex : D*D+E=L*L-L*Q-Q*L+(Q*Q+E) := by
    dsimp only [L]
    noncomm_ring
  have cyc : (L⁻¹*(Q*L)).trace=Q.trace := by
    rw [trace_mul_comm,Matrix.mul_assoc,mul_eq_one_comm.mp LL,Matrix.mul_one]
  have eq : (L⁻¹*(D*D+E)).trace=D.trace-Q.trace+(L⁻¹*(Q*Q+E)).trace := by
    rw [ex,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,←Matrix.mul_assoc L⁻¹ L,LL,Matrix.one_mul,
      ←Matrix.mul_assoc L⁻¹ L,LL,Matrix.one_mul,trace_add,trace_sub,trace_sub,cyc]
    rw [show L=D+Q from rfl,trace_add]
    ring
  rw [physical_covariance_moments K hp I,full,first,second,rev,eq]
  ring

/-- In a genuine spectral head-plus-tail decomposition the two correction
matrices are obtained by congruence of the selected tail and squared tail.
All head and row labels are retained in the physical residual. -/
theorem spectral_cross_correction {n : ℕ} (I : Finset (Fin n)) (K T : Square n)
    (hp : K.PosDef) (W : Matrix (Fin n) I ℝ) (D : Matrix I I ℝ)
    (dpos : D.PosDef) (tpos : T.PosSemidef) (orth : Wᵀ*W=1) (tw : T*W=0)
    (decomp : K=W*D*Wᵀ+T) (hX : (W.submatrix Subtype.val id).det≠0) :
    let X := W.submatrix Subtype.val id
    let Q := X⁻¹*principal T I*X⁻¹ᵀ
    let E := X⁻¹*principal (T*T) I*X⁻¹ᵀ
    Q.PosSemidef ∧ E.PosSemidef ∧
    residual K I=T.trace+Q.trace-((D+Q)⁻¹*(Q*Q+E)).trace := by
  let X : Matrix I I ℝ := W.submatrix Subtype.val id
  let Q := X⁻¹*principal T I*X⁻¹ᵀ
  let E := X⁻¹*principal (T*T) I*X⁻¹ᵀ
  have xx : X*X⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hX)
  have tt : Tᵀ=T := tpos.isHermitian
  have wT : Wᵀ*T=0 := by
    simpa only [transpose_mul,tt,transpose_zero] using congrArg Matrix.transpose tw
  have qpos : Q.PosSemidef := (tpos.submatrix Subtype.val).mul_mul_conjTranspose_same X⁻¹
  have ttpos : (T*T).PosSemidef := by
    simpa only [show Tᴴ=T from tpos.isHermitian] using Matrix.posSemidef_conjTranspose_mul_self T
  have epos : E.PosSemidef := (ttpos.submatrix Subtype.val).mul_mul_conjTranspose_same X⁻¹
  refine ⟨qpos,epos,physical_cross_correction K hp I D Q E X hX (dpos.add_posSemidef qpos) _ ?_ ?_ ?_⟩
  · rw [decomp,trace_add,trace_mul_cycle,orth,Matrix.one_mul,add_comm]
  · have first (M : Matrix I I ℝ) : principal (W*M*Wᵀ) I=X*M*Xᵀ := by rfl
    have clear (J : Square n) : X*(X⁻¹*principal J I*X⁻¹ᵀ)*Xᵀ=principal J I := by
      have tr : X⁻¹ᵀ*Xᵀ=1 := by rw [←transpose_mul,xx,transpose_one]
      simp only [Matrix.mul_assoc,tr,Matrix.mul_one,←Matrix.mul_assoc X X⁻¹,xx,Matrix.one_mul]
    rw [decomp,show principal (W*D*Wᵀ+T) I=principal (W*D*Wᵀ) I+principal T I from rfl,
      first,Matrix.mul_add,Matrix.add_mul,show Q=X⁻¹*principal T I*X⁻¹ᵀ from rfl,clear]
  · have square : K*K=W*(D*D)*Wᵀ+T*T := by
      rw [decomp,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]
      simp only [Matrix.mul_assoc,←Matrix.mul_assoc Wᵀ W,orth,Matrix.one_mul,
        wT,tw,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,←Matrix.mul_assoc T W]
    have tr : X⁻¹ᵀ*Xᵀ=1 := by rw [←transpose_mul,xx,transpose_one]
    have clear : X*E*Xᵀ=principal (T*T) I := by
      simp only [E,Matrix.mul_assoc,tr,Matrix.mul_one,←Matrix.mul_assoc X X⁻¹,xx,Matrix.one_mul]
    rw [square,show principal (W*(D*D)*Wᵀ+T*T) I=X*(D*D)*Xᵀ+principal (T*T) I from rfl,
      Matrix.mul_add,Matrix.add_mul,clear]

end
end VolumePaper.PairEnd
