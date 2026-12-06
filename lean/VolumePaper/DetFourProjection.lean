import VolumePaper.DetFourQuadratics
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

/-- Coordinate Riesz representers, expressed in ordinary real row coordinates. -/
theorem coordinate_projection {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    ∃ w : Fin n → Fin n → ℝ,
      (∀ i (x : Fin n → ℝ), x ∈ S → ∑ j, w i j*x j = x i) ∧
      (∀ i, ∑ j, (w i j)^2 = w i i) ∧
      (∑ i, w i i) = (Module.finrank ℝ S : ℝ) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := S.map e.toLinearMap
  let W (i : Fin n) : T := T.orthogonalProjection (EuclideanSpace.single i (1:ℝ))
  let w (i j : Fin n) : ℝ := (W i : EuclideanSpace ℝ (Fin n)) j
  have repr (i : Fin n) (v : T) : ⟪W i,v⟫ = (v : EuclideanSpace ℝ (Fin n)) i := by
    rw [show W i = T.orthogonalProjection (EuclideanSpace.single i (1:ℝ)) from rfl,
      Submodule.inner_orthogonalProjection_eq_of_mem_right]
    simpa using EuclideanSpace.inner_single_left i (1:ℝ) (v : EuclideanSpace ℝ (Fin n))
  have sq (i : Fin n) : ‖W i‖^2 = w i i := by
    simpa only [real_inner_self_eq_norm_sq] using repr i (W i)
  refine ⟨w,?_,?_,?_⟩
  · intro i x hx
    let v : T := ⟨e x,⟨x,hx,rfl⟩⟩
    have hv := repr i v
    change ⟪(W i : EuclideanSpace ℝ (Fin n)),(v : EuclideanSpace ℝ (Fin n))⟫ = x i at hv
    simpa only [PiLp.inner_apply,Real.inner_apply,mul_comm] using hv
  · intro i
    change (∑ j, ((W i : EuclideanSpace ℝ (Fin n)) j)^2) = _
    rw [←EuclideanSpace.real_norm_sq_eq]
    exact sq i
  · let b := stdOrthonormalBasis ℝ T
    have hdiag (i : Fin n) : w i i = ∑ j, ((b j : EuclideanSpace ℝ (Fin n)) i)^2 := by
      rw [←sq,← b.sum_sq_inner_left]
      simp_rw [repr]
    simp_rw [hdiag]
    rw [sum_comm]
    have hunit (j) : ∑ i, ((b j : EuclideanSpace ℝ (Fin n)) i)^2 = 1 := by
      rw [←EuclideanSpace.real_norm_sq_eq]
      change ‖b j‖^2=1
      rw [b.orthonormal.norm_eq_one]
      norm_num
    simp_rw [hunit]
    simp [T,LinearEquiv.finrank_map_eq]

theorem coordinate_positive {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n)
    (hsq : ∑ j, (w i j)^2=w i i) (x : Fin n → ℝ)
    (hx : (∑ j, w i j*x j)=x i) (hne : x i≠0) :
    0 < w i i := by
  by_contra! hn
  have hzero (j) : w i j=0 := by
    have h := single_le_sum (s:=univ) (f:=fun k => (w i k)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
    rw [hsq] at h
    nlinarith
  simp [hzero] at hx
  exact hne hx.symm

/-- Subtracting the component visible to coordinate i leaves the tested
conditioned columns unchanged and gives the exact residual squared norm. -/
theorem residual_projection {n : ℕ} (w f : Fin n → ℝ) (i : Fin n)
    (hi : 0 < w i) (hf : (∑ j, w j*f j)=f i) (hw : (∑ j, w j^2)=w i) :
    (∑ j, (f j - (f i / w i)*w j)^2) =
      (∑ j, f j^2) - (f i)^2 / w i := by
  let t := f i / w i
  have he (j) : (f j-t*w j)^2 = f j^2 - (2*t)*(w j*f j) + t^2*w j^2 := by ring
  change ∑ j, (f j-t*w j)^2 = _
  simp_rw [he,sum_add_distrib,sum_sub_distrib,←mul_sum,hf,hw]
  dsimp [t]
  field_simp
  ring

end
end VolumePaper.DetFour

