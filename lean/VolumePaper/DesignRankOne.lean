import VolumePaper.DesignBarrierScalar
import VolumePaper.ProjectorLimit
import Mathlib.Tactic.Abel

namespace VolumePaper.Design
open Matrix Finset
open scoped BigOperators

theorem rankOne_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (vecMulVec v v).PosSemidef := by
  let C : Matrix ι (Fin 1) ℝ := fun i _ => v i
  have h : C * C.conjTranspose = vecMulVec v v := by
    ext i j
    simp [C, Matrix.mul_apply, vecMulVec_apply]
  exact h ▸ Matrix.posSemidef_self_mul_conjTranspose C

/-- Resolvent trace after a rank-one addition to a positive diagonal matrix. -/
theorem diagonal_rankOne_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y v : ι → ℝ) (hy : ∀ i, 0 < y i) :
    ((diagonal (fun i => (y i)⁻¹) + vecMulVec v v)⁻¹).trace =
      (∑ i, y i) - (∑ i, y i ^ 2 * v i ^ 2)/(1+∑ i, y i * v i ^ 2) := by
  let D := diagonal (fun i => (y i)⁻¹)
  let E := diagonal y
  let w (i : ι) := y i * v i
  let b := v ⬝ᵥ w
  let c := (1+b)⁻¹
  let M := vecMulVec v w
  have hb : b = ∑ i, y i * v i ^ 2 := by
    unfold b dotProduct
    exact sum_congr rfl (fun i _ => by dsimp [w]; ring)
  have hbc : 0 < 1+b := by
    rw [hb]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => mul_nonneg (hy i).le (sq_nonneg _))
  have hDE : D*E=1 := by
    dsimp only [D,E]
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.one_apply, (hy i).ne']
    · simp [h,Matrix.one_apply]
  have hdvv : D * vecMulVec w w = M := by
    rw [mul_vecMulVec]
    congr 1
    ext i
    simp [D,w,mulVec_diagonal,←mul_assoc,(hy i).ne']
  have hvv : vecMulVec v v * E = M := by
    rw [vecMulVec_mul]
    congr 1
    ext i
    simp [E,w,vecMul_diagonal,mul_comm]
  have hvw : vecMulVec v v * vecMulVec w w = b • M := by
    rw [vecMulVec_mul_vecMulVec]
    exact vecMulVec_smul b v w
  have hM : (D + vecMulVec v v)⁻¹ = E - c • vecMulVec w w := by
    apply Matrix.inv_eq_right_inv
    have hm : M+b • M = (1+b) • M := by rw [add_smul,one_smul]
    rw [Matrix.mul_sub, Matrix.add_mul, hDE, hvv, Matrix.mul_smul,
      Matrix.add_mul, hdvv, hvw, hm, smul_smul]
    have h : c*(1+b)=1 := inv_mul_cancel₀ hbc.ne'
    rw [h, one_smul, add_sub_cancel_right]
  change ((D + vecMulVec v v)⁻¹).trace = _
  rw [hM, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_diagonal]
  have ht : (vecMulVec w w).trace = ∑ i, y i ^ 2 * v i ^ 2 := by
    unfold Matrix.trace
    exact sum_congr rfl (fun i _ => by simp only [Matrix.diag_vecMulVec, Pi.mul_apply, w]; ring)
  rw [ht]
  change _ = (∑ i, y i) - _
  rw [smul_eq_mul]
  congr 1
  dsimp only [c]
  rw [hb,div_eq_mul_inv,mul_comm]

end VolumePaper.Design
