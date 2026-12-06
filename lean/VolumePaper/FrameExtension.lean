import VolumePaper.FrameModel
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace VolumePaper.Model

open Matrix

/-- A real Parseval frame extends to an orthogonal matrix, with its given
columns in any chosen injection of the column labels. -/
theorem extend_parseval {n d : ℕ} (e : Fin d ↪ Fin n)
    (U : RMat n d) (hU : Parseval U) :
    ∃ O : Square n, Orthogonal O ∧ ∀ i j, O i (e j) = U i j := by
  classical
  let V (j : Fin d) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => U i j)
  have hV : Orthonormal ℝ V := by
    rw [orthonormal_iff_ite]
    intro j k
    have H := congrArg (fun A : Square d => A j k) hU
    change (U.transpose * U) j k = _ at H
    simpa [V, PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, real_inner_comm,
      mul_comm] using H
  let S : Set (Fin n) := Set.range e
  let W (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
    if h : j ∈ S then V (Classical.choose h) else 0
  have eqW (j : Fin d) : W (e j) = V j := by
    have H : e j ∈ S := ⟨j, rfl⟩
    simp only [W, dif_pos H]
    exact congrArg V (e.injective (Classical.choose_spec H))
  have hW : Orthonormal ℝ (S.restrict W) := by
    rw [orthonormal_iff_ite]
    rintro ⟨j,hj⟩ ⟨k,hk⟩
    obtain ⟨j,rfl⟩ := hj
    obtain ⟨k,rfl⟩ := hk
    simp only [Set.restrict_apply, eqW, Subtype.mk.injEq, e.injective.eq_iff]
    exact orthonormal_iff_ite.mp hV j k
  obtain ⟨b,hb⟩ := hW.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let O : Square n := fun i j => b j i
  refine ⟨O, ?_, ?_⟩
  · unfold Orthogonal Parseval
    ext j k
    have H := orthonormal_iff_ite.mp b.orthonormal j k
    simpa [O, PiLp.inner_apply, Matrix.mul_apply, Matrix.one_apply, real_inner_comm,
      mul_comm] using H
  · intro i j
    change b (e j) i = U i j
    rw [hb _ (show e j ∈ S from ⟨j,rfl⟩), eqW]

/-- Inverting an orthogonal orientation acts on its eigenvalues. -/
theorem inverse_orientation {n : ℕ} (O : Square n) (hO : Orthogonal O)
    (ev : Fin n → ℝ) (he : ∀ i, ev i ≠ 0) :
    (orientation ev O)⁻¹ = orientation (fun i => (ev i)⁻¹) O := by
  have h₁ : O.transpose * O = 1 := hO
  have h₂ : O * O.transpose = 1 := mul_eq_one_comm.mp h₁
  apply Matrix.inv_eq_right_inv
  unfold orientation
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc O.transpose O, h₁, Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.diagonal ev), Matrix.diagonal_mul_diagonal]
  have hh : Matrix.diagonal (fun i => ev i * (ev i)⁻¹) = (1 : Square n) := by
    have hh' : (fun i => ev i * (ev i)⁻¹) = (fun _ : Fin n => (1 : ℝ)) := by
      funext i
      exact mul_inv_cancel₀ (he i)
    rw [hh', Matrix.diagonal_one]
  rw [hh, Matrix.one_mul, h₂]

end VolumePaper.Model
