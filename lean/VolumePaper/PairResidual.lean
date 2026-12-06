import VolumePaper.FrameModel
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

namespace VolumePaper.PairTail
open Matrix Finset VolumePaper.Model
open scoped BigOperators

noncomputable def inclusion {n : ℕ} (J : Finset (Fin n)) : Matrix (Fin n) J ℝ :=
  (1 : Square n).submatrix id Subtype.val

private theorem compression {n : ℕ} (K : Square n) (J : Finset (Fin n)) :
    (inclusion J)ᵀ*K*inclusion J = principal K J := by
  have ht : (inclusion J)ᵀ = (1 : Square n).submatrix Subtype.val id := by
    simp [inclusion,transpose_submatrix]
  rw [ht]
  change ((1 : Square n).submatrix Subtype.val (Equiv.refl (Fin n))) * K *
    ((1 : Square n).submatrix (Equiv.refl (Fin n)) Subtype.val) = _
  rw [one_submatrix_mul, mul_submatrix_one]
  rfl

/-- For any interpolating residual map whose restriction to the omitted
coordinates is the identity, its error dominates the exact Schur error. -/
theorem residual_le_lift {n : ℕ} {K : Square n} (hK : K.PosDef) (I : Finset (Fin n))
    (L : Matrix ↥Iᶜ (Fin n) ℝ) (hL : L * inclusion Iᶜ = 1) :
    residual K I ≤ (L*K*Lᵀ).trace := by
  let B := inclusion Iᶜ
  let P := principal K⁻¹ Iᶜ
  have hp : P.PosDef := hK.inv.submatrix Subtype.val_injective
  have hcomp : Bᵀ*K⁻¹*B = P := compression _ _
  letI := hK.isUnit.invertible
  letI := hp.isUnit.invertible
  have ks : K⁻¹.transpose = K⁻¹ := hK.inv.isHermitian
  have ps : P⁻¹.transpose = P⁻¹ := hp.inv.isHermitian
  let F := P⁻¹*Bᵀ*K⁻¹
  have ft : Fᵀ = K⁻¹*B*P⁻¹ := by simp [F,transpose_mul,ks,ps,Matrix.mul_assoc]
  have fK : F*K = P⁻¹*Bᵀ := by simp [F,Matrix.mul_assoc]
  have kf : K*Fᵀ = B*P⁻¹ := by rw [ft,← Matrix.mul_assoc,← Matrix.mul_assoc]; simp
  have left : L*K*Fᵀ = P⁻¹ := by rw [Matrix.mul_assoc,kf,← Matrix.mul_assoc,hL,one_mul]
  have right : F*K*Lᵀ = P⁻¹ := by
    have t := congrArg Matrix.transpose hL
    change (L*B)ᵀ = _ at t
    rw [transpose_mul,transpose_one] at t
    rw [fK,Matrix.mul_assoc,t,mul_one]
  have mid : F*K*Fᵀ = P⁻¹ := by
    rw [fK,ft]
    calc
      _ = P⁻¹ * (Bᵀ * K⁻¹ * B) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcomp]; simp
  have H := (hK.posSemidef.mul_mul_conjTranspose_same (L-F)).trace_nonneg
  change 0 ≤ ((L-F)*K*(L-F)ᵀ).trace at H
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
    left,right,mid,sub_self,sub_zero,trace_sub] at H
  exact sub_nonneg.mp H

end VolumePaper.PairTail
