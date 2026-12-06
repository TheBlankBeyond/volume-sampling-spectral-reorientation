import VolumePaper.PhysicalRidgeMinors
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic

namespace VolumePaper.CSSEnd
open Matrix Polynomial Finset VolumePaper.Ridge
open scoped BigOperators
noncomputable section

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

private theorem minorSum_smul (b : ℝ) (A : Matrix τ τ ℝ) (j : ℕ) :
    minorSum j (b • A) = b^j * minorSum j A := by
  unfold minorSum
  rw [mul_sum]
  apply sum_congr rfl
  intro J hJ
  have h : J.card=j := (mem_filter.mp hJ).2
  unfold minor
  change (b • (A.submatrix (Subtype.val : J → τ) Subtype.val)).det = _
  rw [det_smul,Fintype.card_coe,h]

private theorem one_add_smul_one {R : Type*} [CommRing R] (b : R) :
    ((1 : Matrix κ κ R)+b • 1).det = (1+b)^Fintype.card κ := by
  have h : ((1 : Matrix κ κ R)+b • 1) = (1+b) • (1 : Matrix κ κ R) := by
    rw [add_smul,one_smul]
  rw [h,det_smul,det_one,mul_one]

/-- All the principal minors of the partially fitted projection have an
exact convolution with the tail pencil, for arbitrary real rectangular
data and including coefficients beyond either rank. -/
theorem css_partial_pencil (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) (s : ℕ) (b : ℝ) :
    minorSum s (U*Uᵀ+b • (Z*Zᵀ)) =
      ∑ j ∈ range (s+1), (b^j * minorSum j (Zᵀ*Z))*((Fintype.card κ).choose (s-j):ℝ) := by
  let F : Matrix ι (κ ⊕ τ) ℝ := of (fun i => Sum.elim (U i) (fun j => b*Z i j))
  let G : Matrix (κ ⊕ τ) ι ℝ := of (Sum.elim Uᵀ Zᵀ)
  have cross : Zᵀ*U=0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose hZ
  have fg : F*G=U*Uᵀ+b • (Z*Zᵀ) := by
    ext i j
    simp [F,G,Matrix.mul_apply,Fintype.sum_sum_type,smul_eq_mul,←mul_assoc,mul_sum]
  have gf : G*F=fromBlocks (1 : Matrix κ κ ℝ) 0 0 (b • (Zᵀ*Z)) := by
    ext (i|i) (j|j)
    · exact congrArg (fun M : Matrix κ κ ℝ => M i j) hU
    · simpa [F,G,Matrix.mul_apply,fromBlocks,smul_eq_mul,mul_left_comm,←mul_sum]
        using congrArg (fun r : ℝ => b*r) (congrArg (fun M : Matrix κ τ ℝ => M i j) hZ)
    · exact congrArg (fun M : Matrix τ κ ℝ => M i j) cross
    · simp [F,G,Matrix.mul_apply,fromBlocks,smul_eq_mul,mul_left_comm,mul_sum]
  rw [←fg,minorSum_mul_comm, gf, ←minorSum_coeff]
  let D : Matrix τ τ ℝ := b • (Zᵀ*Z)
  have block : (1+(X:ℝ[X]) • (fromBlocks (1 : Matrix κ κ ℝ) 0 0 D).map C) =
      fromBlocks (1+(X:ℝ[X]) • (1:Matrix κ κ ℝ[X])) 0 0 (1+(X:ℝ[X]) • D.map C) := by
    ext (i|i) (j|j) <;>
      simp [fromBlocks,Matrix.one_apply,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply]
  change (1 + (X:ℝ[X]) • (fromBlocks (1 : Matrix κ κ ℝ) 0 0 D).map C).det.coeff s = _
  rw [block,det_fromBlocks_zero₂₁,one_add_smul_one,mul_comm,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j _
  rw [minorSum_coeff,coeff_one_add_X_pow,minorSum_smul]

#print axioms css_partial_pencil
end
end VolumePaper.CSSEnd
