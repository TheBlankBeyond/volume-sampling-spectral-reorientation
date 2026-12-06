import VolumePaper.MultiEndWishartRidgeTrial
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Finset Matrix Real
open scoped BigOperators

def fromRows {ι κ η : Type*} (B : Matrix ι η ℝ) (C : Matrix κ η ℝ) : Matrix (ι⊕κ) η ℝ :=
  fun i=>Sum.elim B C i

theorem right_inverse_gram_posdef {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : Matrix ι κ ℝ) (T : Matrix κ ι ℝ) (rt : L*T=1) : (L*Lᵀ).PosDef := by
  have inj : Function.Injective Lᵀ.mulVec := by
    intro x y eq
    have w := congrArg (fun z=>Tᵀ *ᵥ z) eq
    simpa only [mulVec_mulVec,←transpose_mul,rt,transpose_one,one_mulVec] using w
  have pd := (Matrix.PosDef.one (n:=κ) (R:=ℝ)).conjTranspose_mul_mul_same inj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,transpose_transpose,Matrix.mul_one] using pd

theorem upper_trace_from_gram_trial {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (W : Matrix ι ι ℝ) (L : Matrix ι κ ℝ) (T : Matrix κ ι ℝ) (rt : L*T=1)
    (above : (W-L*Lᵀ).PosSemidef) : W⁻¹.trace≤(Tᵀ*T).trace := by
  have gp := right_inverse_gram_posdef L T rt
  have wp : W.PosDef := by convert gp.add_posSemidef above using 1; abel
  have inv := (inverse_difference_psd gp wp above).trace_nonneg
  rw [trace_sub] at inv
  exact (sub_nonneg.mp inv).trans (right_inverse_trace_trial _ _ rt)

theorem augmented_spectrum_trial {t m k : ℕ} (small : Fin t→ℝ) (sn : ∀i,0≤small i)
    (D S : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin t) (Fin k) ℝ)
    (C : Matrix (Fin m) (Fin k) ℝ) (P : Matrix (Fin k) (Fin t) ℝ)
    (good : D*S=1) (bad : B*P=1) :
    let W := fromBlocks (diagonal small) 0 0 (D*Dᵀ)+fromRows B C*(fromRows B C)ᵀ
    W⁻¹.trace≤(Sᵀ*S).trace+(Pᵀ*P).trace+((S*C*P)ᵀ*(S*C*P)).trace := by
  let L := fromBlocks (0 : Matrix (Fin t) (Fin m) ℝ) B D C
  let T := fromBlocks (-(S*C*P)) S P (0 : Matrix (Fin k) (Fin m) ℝ)
  have fit : L*T=1 := by dsimp only [L,T]; rw [fromBlocks_multiply]; simp [good,bad,←Matrix.mul_assoc,fromBlocks_one]
  have gp := right_inverse_gram_posdef L T fit
  let W := fromBlocks (diagonal small) 0 0 (D*Dᵀ)+fromRows B C*(fromRows B C)ᵀ
  have above : (W-L*Lᵀ).PosSemidef := by
    let v : Fin t⊕Fin m→ℝ := Sum.elim small (fun _=>0)
    have d : (diagonal v).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr (fun i=>by cases i with | inl j=>exact sn j | inr _=>rfl)
    convert d using 1
    dsimp only [W,L]
    rw [fromBlocks_transpose,fromBlocks_multiply]
    simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
    ext i j
    cases i <;> cases j <;> simp [Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,fromRows,diagonal,v]
    all_goals first | ring | split_ifs <;> ring
  have wp : W.PosDef := by convert gp.add_posSemidef above using 1; abel
  have order := (inverse_difference_psd gp wp above).trace_nonneg
  rw [trace_sub] at order
  exact (sub_nonneg.mp order).trans (augmented_block_trace_trial D S B C P good bad)

#print axioms augmented_spectrum_trial
end VolumePaper.MultiEnd

