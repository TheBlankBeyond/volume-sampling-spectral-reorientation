import VolumePaper.SchurResidualFidelity
import VolumePaper.PairTailSpectralData

namespace VolumePaper.Diffuse
open Matrix Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

def inverseInfluence {n : ℕ} (ev : Fin n → ℝ) (O : Square n) (I : Finset (Fin n)) (j : Fin n) : ℝ :=
  let C := rows O I
  let Q := principal (orientation ev O) I
  (Cᵀ * Q⁻¹ * C) j j

private theorem parts {n : ℕ} (ev : Fin n → ℝ) (O : Square n) (I : Finset (Fin n)) :
    let C := rows O I
    let D := diagonal ev
    let K := orientation ev O
    principal K I = C*D*Cᵀ ∧ K.submatrix id (Subtype.val : I → Fin n) = O*D*Cᵀ ∧
    K.submatrix (Subtype.val : I → Fin n) id = C*D*Oᵀ := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> simp [orientation,rows,principal,Matrix.mul_apply]

theorem principal_as_factor {n : ℕ} (ev : Fin n → ℝ) (O : Square n) (I : Finset (Fin n)) :
    principal (orientation ev O) I = rows O I * diagonal ev * (rows O I)ᵀ :=
  (parts ev O I).1

theorem inverseInfluence_dot {n : ℕ} (ev : Fin n → ℝ) (O : Square n)
    (I : Finset (Fin n)) (j : Fin n) :
    inverseInfluence ev O I j =
      (fun i : I => O i j) ⬝ᵥ ((principal (orientation ev O) I)⁻¹ *ᵥ fun i : I => O i j) := by
  dsimp only [inverseInfluence]
  rw [Matrix.mul_assoc]
  simp [rows,Matrix.mul_apply,Matrix.mulVec,dotProduct]

/-- Trace identities for an actual selected principal block. The nonnegative
terms ev j * inverseInfluence j sum to the exact number of selected rows. -/
theorem physical_influences {n : ℕ} (ev : Fin n → ℝ) (he : ∀ i, 0<ev i)
    (O : Square n) (ho : Orthogonal O) (I : Finset (Fin n)) :
    (∀ j, 0 ≤ inverseInfluence ev O I j) ∧
    (∑ j, ev j * inverseInfluence ev O I j) = I.card ∧
    residual (orientation ev O) I = (∑ j, ev j) - ∑ j, ev j*(ev j*inverseInfluence ev O I j) := by
  let C := rows O I
  let D := diagonal ev
  let K := orientation ev O
  let Q := principal K I
  let M := Cᵀ*Q⁻¹*C
  have hK := VolumePaper.PairTail.orientation_posDef ev he O ho
  have hQ : Q.PosDef := hK.submatrix Subtype.val_injective
  have hu := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  obtain ⟨hC,hR,hL⟩ := parts ev O I
  have h1 : Oᵀ*O=1 := ho
  have trK : K.trace = ∑ j, ev j := by
    change (O*D*Oᵀ).trace = _
    rw [trace_mul_cycle,h1,one_mul,trace_diagonal]
  have trM : (D*M).trace = ∑ j, ev j*inverseInfluence ev O I j := by
    simp [Matrix.trace,D,Matrix.diagonal_mul,M,inverseInfluence,C,Q,K]
  have trM2 : (D*M*D).trace = ∑ j, ev j*(ev j*inverseInfluence ev O I j) := by
    simp [Matrix.trace,D,Matrix.diagonal_mul,Matrix.mul_diagonal,M,inverseInfluence,C,Q,K,mul_comm]
  refine ⟨?_,?_,?_⟩
  · intro j
    rw [inverseInfluence_dot]
    simpa [Q,K] using hQ.inv.posSemidef.dotProduct_mulVec_nonneg (fun i : I => O i j)
  · rw [← trM]
    calc
      _ = (D*Cᵀ*Q⁻¹*C).trace := by simp only [M,Matrix.mul_assoc]
      _ = (C*D*Cᵀ*Q⁻¹).trace := by
        rw [trace_mul_comm (D*Cᵀ*Q⁻¹) C]; simp only [Matrix.mul_assoc]
      _ = I.card := by rw [← hC,Matrix.mul_nonsing_inv _ hu]; simp
  · rw [← VolumePaper.PairTail.schur_trace_eq_residual _ hK I,trace_sub,hL,hR,← trM2]
    change K.trace - _ = _
    rw [trK]
    congr 1
    calc
      _ = (O*(D*M*D)*Oᵀ).trace := by simp only [M,Matrix.mul_assoc]; rfl
      _ = _ := by rw [trace_mul_cycle,h1,one_mul]

end
end VolumePaper.Diffuse
