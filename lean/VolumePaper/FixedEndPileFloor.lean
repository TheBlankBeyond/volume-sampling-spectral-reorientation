import VolumePaper.FixedEndPileOrbit
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical MatrixOrder
noncomputable section

/-- Simultaneous positive-semidefinite bounds on finitely many selected group
matrices assemble on their disjoint union. Empty groups are permitted. -/
theorem psd_pile_sum {γ : Type*} [Fintype γ] [DecidableEq γ] {α : γ → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (M : ∀ i, Matrix (α i) (α i) ℝ) (h : ∀ i, (M i).PosSemidef) :
    (blockDiagonal' M).PosSemidef := by
  choose R hr using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
  have eq : M = fun i => (R i)ᴴ*R i := funext hr
  rw [eq,blockDiagonal'_mul,←blockDiagonal'_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Lifting local protective floors to the entire selected physical noise
block preserves correlations among every repeated group. -/
theorem selected_pile_sum_floor {γ : Type*} [Fintype γ] [DecidableEq γ] {α : γ → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (Q : ∀ i, Matrix (α i) (α i) ℝ) (v : ∀ i, α i → ℝ) (ell : γ → ℝ)
    (hq : ∀ i, (Q i-ell i • vecMulVec (v i) (v i)).PosSemidef) :
    let S : Matrix (Σ i, α i) γ ℝ := fun a i => if a.1=i then v a.1 a.2 else 0
    (blockDiagonal' Q-S*diagonal ell*Sᵀ).PosSemidef := by
  let S : Matrix (Σ i, α i) γ ℝ := fun a i => if a.1=i then v a.1 a.2 else 0
  let L := fun i => ell i • vecMulVec (v i) (v i)
  have eq : S*diagonal ell*Sᵀ=blockDiagonal' L := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,transpose_apply,S]
    by_cases h : i=j
    · subst j
      simp [L,blockDiagonal'_apply,Matrix.vecMulVec_apply,ite_mul,mul_ite,mul_comm,mul_left_comm]
    · simp [L,blockDiagonal'_apply,h,Ne.symm h,ite_mul,mul_ite]
  change (blockDiagonal' Q-S*diagonal ell*Sᵀ).PosSemidef
  rw [eq,←blockDiagonal'_sub]
  exact psd_pile_sum _ hq

end
end VolumePaper.FixedEnd
