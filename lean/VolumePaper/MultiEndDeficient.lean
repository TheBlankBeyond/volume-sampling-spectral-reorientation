import VolumePaper.MultiEndEstimation
import Mathlib.LinearAlgebra.Matrix.Rank

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Any estimator on a measurement block with an unseen signal direction
has squared residual at least one on that block. The estimator and the
number of rows are both arbitrary. -/
theorem unseen_signal_loss {c t : ℕ} (X : RMat c t) (C : RMat t c)
    (hidden : ∃ w : Fin t → ℝ,w≠0 ∧ X*ᵥw=0) :
    let F := (1 : Square t)-C*X
    1≤(F*Fᵀ).trace := by
  obtain ⟨w,wn,ker⟩ := hidden
  let F := (1 : Square t)-C*X
  let nrm := ∑ j,(w j)^2
  have wpos : 0<nrm := by
    obtain ⟨j,hj⟩ : ∃ j,w j≠0 := by
      by_contra! h
      exact wn (funext h)
    exact (sq_pos_of_ne_zero hj).trans_le (single_le_sum (s:=univ)
      (f:=fun j => (w j)^2) (fun j _ => sq_nonneg _) (mem_univ j))
  have keep : F*ᵥw=w := by
    rw [show F=(1 : Square t)-C*X from rfl,sub_mulVec,one_mulVec,←mulVec_mulVec,ker,
      mulVec_zero,sub_zero]
  have rowBound (i : Fin t) : (w i)^2 ≤ (∑ j,(F i j)^2)*nrm := by
    have e := congrFun keep i
    change (∑ j,F i j*w j) = w i at e
    rw [←e]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h := sum_le_sum (s:=univ) (fun i _ => rowBound i)
  rw [←sum_mul] at h
  change nrm ≤ (∑ i,∑ j,(F i j)^2)*nrm at h
  have b := (le_of_mul_le_mul_right (a:=nrm) (by simpa using h :
    1*nrm ≤ (∑ i,∑ j,(F i j)^2)*nrm) wpos)
  change 1 ≤ (F*Fᵀ).trace
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply,pow_two] using b

/-- Too few physical measurement rows force an actual unseen direction. -/
theorem short_block_kernel {c t : ℕ} (X : RMat c t) (hct : c<t) :
    ∃ w : Fin t → ℝ,w≠0 ∧ X*ᵥw=0 := by
  let G := Xᵀ*X
  have sing : G.det=0 := by
    by_contra hs
    have unit := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hs)
    have bound := (rank_mul_le_right Xᵀ X).trans (rank_le_card_height X)
    change G.rank≤_ at bound
    rw [rank_of_isUnit G unit] at bound
    simp only [Fintype.card_fin] at bound
    omega
  obtain ⟨w,hw,H⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  refine ⟨w,hw,?_⟩
  have eq := congrArg (fun v => w ⬝ᵥ v) H
  change w ⬝ᵥ ((Xᵀ*X)*ᵥw)=w ⬝ᵥ 0 at eq
  rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,dotProduct_zero] at eq
  exact (dotProduct_self_eq_zero.mp eq)

#print axioms unseen_signal_loss
#print axioms short_block_kernel
end VolumePaper.MultiEnd
