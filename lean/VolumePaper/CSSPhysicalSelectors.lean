import VolumePaper.CSSCompletionAssembly
import VolumePaper.CSSPairCompletion

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Matrix

theorem partial_fit_trace_eq {s q : ℕ} (M : Square s) (Z : RMat s q) :
    ((M⁻¹*Z)ᵀ*(M⁻¹*Z)).trace = ((M*Mᵀ)⁻¹*(Z*Zᵀ)).trace := by
  rw [transpose_mul,transpose_nonsing_inv,
    show Zᵀ*Mᵀ⁻¹*(M⁻¹*Z)=Zᵀ*(Mᵀ⁻¹*M⁻¹*Z) by simp only [Matrix.mul_assoc],
    trace_mul_comm,←Matrix.mul_inv_rev]
  rw [Matrix.mul_assoc]

/-- Restriction to any listed physical labels in I, implemented using
the shared physical coordinate selector for I. -/
theorem physical_subselector {n d q : ℕ} (I : Finset (Fin n)) (e : Fin d → I)
    (Z : RMat n q) :
    ((1:Matrix I I ℝ).submatrix e id)*((inclusion I)ᵀ*Z) =
      Z.submatrix (Subtype.val ∘ e) id := by
  have hR : (inclusion I)ᵀ = (1:Square n).submatrix Subtype.val id := by
    simp [inclusion,transpose_submatrix]
  rw [hR]
  change ((1:Matrix I I ℝ).submatrix e (Equiv.refl _)) *
    (((1:Square n).submatrix Subtype.val (Equiv.refl _))*Z) = _
  rw [one_submatrix_mul,one_submatrix_mul,submatrix_submatrix]
  rfl

/-- Neither label of a nonsingular pair may have been used in the
partial fit when both residual head directions vanish on that fit. -/
theorem completion_pair_disjoint {n : ℕ} (H : Finset (Fin n)) (V : RMat n 2)
    (zero : ∀ i ∈ H,∀ a,V i a=0)
    (i j : Fin n) (C : Square 2) (hC : C*(V.submatrix ![i,j] id)=1) :
    i∉H ∧ j∉H := by
  have hd : (V.submatrix ![i,j] id).det≠0 := by
    intro hz
    have hh := congrArg Matrix.det hC
    rw [det_mul,hz,mul_zero,det_one] at hh
    norm_num at hh
  rw [det_fin_two] at hd
  constructor
  · intro hi
    exact hd (by simp [zero i hi])
  · intro hj
    exact hd (by simp [zero j hj])

#print axioms partial_fit_trace_eq
#print axioms physical_subselector
#print axioms completion_pair_disjoint
end VolumePaper.CSSEnd
