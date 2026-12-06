import VolumePaper.MultiEndGaussianMatrixSplit
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

/-- Every frozen orthogonal matrix preserves the coordinate Gaussian. -/
theorem gaussian_orthogonal_coordinates {n : ℕ} {Q : Square n} (hq : Orthogonal Q) :
    MeasurePreserving Q.mulVec (standardCoordinates n) (standardCoordinates n) := by
  let T := Matrix.toLpLin 2 2 Q
  have norms (v : EuclideanSpace ℝ (Fin n)) : ‖T v‖=‖v‖ := by
    let x := WithLp.ofLp v
    have sq := dotProduct_transpose_mulVec Q x (Q *ᵥ x)
    rw [mulVec_mulVec,show Qᵀ*Q=1 from hq,one_mulVec] at sq
    have a := EuclideanSpace.real_norm_sq_eq (T v)
    have b := EuclideanSpace.real_norm_sq_eq v
    change ‖T v‖^2=∑i,(Q *ᵥ x) i^2 at a
    change ‖v‖^2=∑i,x i^2 at b
    have sums : (∑i,(Q *ᵥ x) i^2)=∑i,x i^2 := by simpa only [dotProduct,pow_two] using sq.symm
    nlinarith only [a,b,sums,norm_nonneg (T v),norm_nonneg v]
  let e : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := ⟨T,norms⟩
  exact coordinate_rotation (e.toLinearIsometryEquiv rfl)

theorem gaussian_axis_matrix {n : ℕ} (x : Fin (n+1)→ℝ) :
    ∃ Q : Square (n+1), Orthogonal Q ∧ Q *ᵥ x=Fin.cons (α := fun _ => ℝ) (basisRadius x) (fun _=>0) := by
  obtain ⟨e,he⟩ := rotate_to_axis x
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let Q := e.toMatrix b.toBasis b.toBasis
  have orth : Orthogonal Q := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (e.toMatrix_mem_unitaryGroup b b)
    simpa [Q,Orthogonal,Parseval,Matrix.star_eq_conjTranspose] using h
  refine ⟨Q,orth,?_⟩
  have eqn := Matrix.toLin_toMatrix b.toBasis b.toBasis e.toLinearMap
  change Matrix.toLin b.toBasis b.toBasis Q=e.toLinearMap at eqn
  rw [←Matrix.toEuclideanLin_eq_toLin_orthonormal] at eqn
  exact (congrArg (fun L : EuclideanSpace ℝ (Fin (n+1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n+1)) =>
    WithLp.ofLp (L (WithLp.toLp 2 x))) eqn).trans he

/-- Multiplication on either side by any fixed real orthogonal matrix
preserves the joint law of the whole rectangular array. -/
theorem gaussian_array_right {n r : ℕ} {Q : Square r} (hq : Orthogonal Q) :
    MeasurePreserving (fun A : RMat n r => A*Qᵀ) (standardArray n r) (standardArray n r) := by
  have law := measurePreserving_pi (fun _ : Fin n => standardCoordinates r) _ (fun _ => gaussian_orthogonal_coordinates hq)
  convert law using 1
  funext A i j
  simp [mul_apply,mulVec,dotProduct,mul_comm]

theorem gaussian_array_left {n r : ℕ} {P : Square n} (hp : Orthogonal P) :
    MeasurePreserving (fun A : RMat n r => P*A) (standardArray n r) (standardArray n r) := by
  have law := (transpose_standard_array r n).comp ((gaussian_array_right (n:=r) hp).comp (transpose_standard_array n r))
  convert law using 1
  funext A
  simp [Function.comp_def]

#print axioms gaussian_axis_matrix
#print axioms gaussian_array_left
end VolumePaper.MultiEnd
