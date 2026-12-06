import VolumePaper.MultiEndWishartRectangularTrace

namespace VolumePaper.MultiEnd
open Finset Matrix Real
open scoped BigOperators

/-- The inverse Gram trace is bounded by the squared Hilbert-Schmidt
norm of every exact right inverse. -/
theorem right_inverse_trace_trial {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (L : Matrix ι κ ℝ) (T : Matrix κ ι ℝ) (rt : L*T=1) : (L*Lᵀ)⁻¹.trace≤(Tᵀ*T).trace := by
  let G := L*Lᵀ
  by_cases unit : IsUnit G.det
  · let U := Lᵀ*G⁻¹
    have gs : Gᵀ=G := by simp [G]
    have ss : (G⁻¹)ᵀ=G⁻¹ := by rw [Matrix.transpose_nonsing_inv,gs]
    have left : Uᵀ*T=G⁻¹ := by rw [show U=Lᵀ*G⁻¹ from rfl,transpose_mul,transpose_transpose,ss,Matrix.mul_assoc,rt,Matrix.mul_one]
    have right : Tᵀ*U=G⁻¹ := by
      have eq := congrArg Matrix.transpose left
      simpa [ss] using eq
    have exactU : L*U=1 := by dsimp only [U]; rw [←Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv G unit
    have min : Uᵀ*U=G⁻¹ := by rw [show Uᵀ=G⁻¹*L by simp [U,ss],Matrix.mul_assoc,exactU,Matrix.mul_one]
    have decomp : (T-U)ᵀ*(T-U)=Tᵀ*T-G⁻¹ := by
      rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,right,left,min]
      abel
    have ps := Matrix.posSemidef_conjTranspose_mul_self (T-U)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,decomp] at ps
    have trace := ps.trace_nonneg
    rw [trace_sub] at trace
    exact sub_nonneg.mp trace
  · rw [show L*Lᵀ=G from rfl,Matrix.nonsing_inv_apply_not_isUnit _ unit,trace_zero]
    exact (Matrix.posSemidef_conjTranspose_mul_self T).trace_nonneg

/-- A right inverse for an augmented rectangular factor. It fits bad
modes with the new columns and compensates their spillover with the
original strong directions. -/
theorem augmented_block_trace_trial {ι κ η : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq ι] [DecidableEq κ]
    (D S : Matrix κ κ ℝ) (B : Matrix ι η ℝ) (C : Matrix κ η ℝ) (P : Matrix η ι ℝ)
    (good : D*S=1) (bad : B*P=1) :
    let L := fromBlocks (0 : Matrix ι κ ℝ) B D C
    (L*Lᵀ)⁻¹.trace≤(Sᵀ*S).trace+(Pᵀ*P).trace+((S*C*P)ᵀ*(S*C*P)).trace := by
  let L := fromBlocks (0 : Matrix ι κ ℝ) B D C
  let T := fromBlocks (-(S*C*P)) S P (0 : Matrix η κ ℝ)
  have fit : L*T=1 := by
    dsimp only [L,T]
    rw [fromBlocks_multiply]
    simp [good,bad,←Matrix.mul_assoc,fromBlocks_one]
  apply (right_inverse_trace_trial L T fit).trans_eq
  dsimp only [T]
  rw [fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero]
  simp only [Matrix.trace,diag_apply,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂,Matrix.add_apply,sum_add_distrib]
  ring

#print axioms augmented_block_trace_trial
end VolumePaper.MultiEnd

