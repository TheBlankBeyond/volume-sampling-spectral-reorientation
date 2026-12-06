import VolumePaper.CSSEndProjection
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

noncomputable section
def euclideanColumn {m n : ℕ} (X : RMat m n) (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (X · j)

def selectedSpan {m n : ℕ} (X : RMat m n) (I : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (Set.range (fun i : I => euclideanColumn X i.val))

/-- Exact squared Frobenius loss of orthogonal projection on the selected
column span, even when the selected columns are dependent. -/
def projectionLoss {m n : ℕ} (X : RMat m n) (I : Finset (Fin n)) : ℝ :=
  ∑ j, ‖euclideanColumn X j - (selectedSpan X I).starProjection (euclideanColumn X j)‖^2

def trialLoss {m n : ℕ} (X : RMat m n) (I : Finset (Fin n)) (C : Matrix I (Fin n) ℝ) : ℝ :=
  let D := X-(X.submatrix id (Subtype.val : I → Fin n))*C
  (Dᵀ*D).trace

private theorem column_combination {m n : ℕ} (X : RMat m n) (I : Finset (Fin n))
    (C : Matrix I (Fin n) ℝ) (j : Fin n) :
    euclideanColumn ((X.submatrix id (Subtype.val : I → Fin n))*C) j =
      ∑ i : I, C i j • euclideanColumn X i.val := by
  ext k
  simp [euclideanColumn,Matrix.mul_apply,mul_comm]

private theorem trial_loss_cols {m n : ℕ} (X : RMat m n) (I : Finset (Fin n))
    (C : Matrix I (Fin n) ℝ) :
    trialLoss X I C = ∑ j, ‖euclideanColumn X j -
      euclideanColumn ((X.submatrix id (Subtype.val : I → Fin n))*C) j‖^2 := by
  unfold trialLoss
  simp only [trace,Matrix.diag,mul_apply,transpose_apply]
  apply sum_congr rfl
  intro j _
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclideanColumn,pow_two]

/-- The abstract orthogonal-projection loss is exactly an attained least
interpolation error on the same physical column set. -/
theorem projection_loss_isLeast {m n : ℕ} (X : RMat m n) (I : Finset (Fin n)) :
    ∃ C : Matrix I (Fin n) ℝ, trialLoss X I C=projectionLoss X I ∧
      ∀ B : Matrix I (Fin n) ℝ, projectionLoss X I≤trialLoss X I B := by
  classical
  let K := selectedSpan X I
  have hc (j : Fin n) : ∃ c : I → ℝ,
      ∑ i,c i • euclideanColumn X i.val=K.starProjection (euclideanColumn X j) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (K.starProjection_apply_mem _)
  choose c ec using hc
  let C : Matrix I (Fin n) ℝ := fun i j => c j i
  refine ⟨C,?_,?_⟩
  · rw [trial_loss_cols,projectionLoss]
    simp_rw [column_combination]
    exact sum_congr rfl (fun j _ => by change ‖euclideanColumn X j-∑ i,c j i • euclideanColumn X i.val‖^2 = _; rw [ec])
  · intro B
    rw [trial_loss_cols,projectionLoss]
    apply sum_le_sum
    intro j _
    let y := euclideanColumn X j
    let z := euclideanColumn ((X.submatrix id (Subtype.val : I → Fin n))*B) j
    have hz : z∈K := by
      change euclideanColumn ((X.submatrix id (Subtype.val : I → Fin n))*B) j ∈ selectedSpan X I
      rw [column_combination]
      exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i => B i j,rfl⟩
    have h : ‖y-K.starProjection y‖ ≤ ‖y-z‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0,by rintro _ ⟨j,rfl⟩; positivity⟩ (⟨z,hz⟩:K)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

#print axioms projection_loss_isLeast

theorem positive_gram_projectionLoss_eq {m n : ℕ} (X : RMat m n)
    (hk : (Xᵀ*X).PosDef) (I : Finset (Fin n)) :
    projectionLoss X I=residual (Xᵀ*X) I := by
  let Y := X.submatrix id (Subtype.val : I → Fin n)
  let P := Y*(Yᵀ*Y)⁻¹*Yᵀ
  obtain ⟨hs,hi,hY,hres⟩ := positive_gram_projection X hk I
  obtain ⟨C,hC,minC⟩ := projection_loss_isLeast X I
  apply le_antisymm
  · have h := minC ((Yᵀ*Y)⁻¹*Yᵀ*X)
    change projectionLoss X I≤
      ((X-Y*((Yᵀ*Y)⁻¹*Yᵀ*X))ᵀ*(X-Y*((Yᵀ*Y)⁻¹*Yᵀ*X))).trace at h
    have id : Y*((Yᵀ*Y)⁻¹*Yᵀ*X)=P*X := by simp only [P,Matrix.mul_assoc]
    rw [id,hres] at h
    exact h
  · have h := physical_projection_improves_interpolant X Y P C hs hi hY
    exact hres.symm.le.trans (h.trans_eq hC)

#print axioms positive_gram_projectionLoss_eq
end
end VolumePaper.CSSEnd
