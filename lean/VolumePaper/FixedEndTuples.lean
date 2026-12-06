import VolumePaper.FixedEndPosterior
import VolumePaper.UniversalAttainment

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.PairTail Filter
open scoped BigOperators Topology
noncomputable section

/-- Appendix A upper comparison for an arbitrary word in physical coordinates.
Repeated observations have the repeated *physical* noise covariance. All
repeated coefficients are combined before filling out a k-element label set. -/
theorem repeated_physical_spike_upper {n r k : ℕ} (hk : k ≤ n)
    {K T : Square n} (hK : K.PosDef) (U : RMat n r) (A : Square r) (hA : A.PosDef)
    (hdec : K=U*A*Uᵀ+T) (hU : Parseval U) (hT : Tᵀ=T) (hTU : T*U=0)
    (f : Fin k → Fin n) (G : Square k) (hG : G.PosDef)
    (hnoise : (G-T.submatrix f f).PosSemidef) :
    let X := U.submatrix f id
    ∃ I : Finset (Fin n), I.card=k ∧ (∀ j, f j ∈ I) ∧
      residual K I ≤ T.trace + (A⁻¹+Xᵀ*G⁻¹*X)⁻¹.trace := by
  classical
  let F := univ.image f
  have hc : F.card ≤ k := (card_image_le.trans (by simp))
  obtain ⟨I,hFI,_,hI⟩ := exists_subsuperset_card_eq (subset_univ F) hc (by simpa using hk)
  have incl (j) : f j ∈ I := hFI (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  refine ⟨I,hI,incl,?_⟩
  let e : Fin k → I := fun j => ⟨f j,incl j⟩
  let R : Matrix (Fin k) I ℝ := (1 : Matrix I I ℝ).submatrix e id
  let X := U.submatrix f id
  let Z := (inclusion I)ᵀ*U
  have left {α : Type} (M : Matrix I α ℝ) : R*M=M.submatrix e id := by
    change (1 : Matrix I I ℝ).submatrix e (Equiv.refl _) * M = _
    rw [one_submatrix_mul]
    rfl
  have re : R*Z=X := by
    rw [left]
    have hz : Z = U.submatrix Subtype.val id := by
      simpa [Z,inclusion,transpose_submatrix] using
        (one_submatrix_mul (Subtype.val : I → Fin n) (Equiv.refl _) U)
    rw [hz]
    rfl
  have rg : R*principal T I*Rᵀ=T.submatrix f f := by
    rw [left]
    change (principal T I).submatrix e id *
      ((1 : Matrix I I ℝ).submatrix e id)ᵀ=_
    rw [transpose_submatrix,transpose_one]
    change (principal T I).submatrix e id * (1 : Matrix I I ℝ).submatrix (Equiv.refl _) e=_
    rw [mul_submatrix_one]
    rfl
  obtain ⟨C,hC,_⟩ := posterior_minimum A G X hA hG
  have HP := physical_posterior_bound hK U A hdec hU hT hTU I (C*R)
  have exactNoise : posteriorError A (principal T I) Z (C*R) =
      posteriorError A (T.submatrix f f) X C := by
    simp only [posteriorError,Matrix.mul_assoc,transpose_mul,re]
    congr 1
    rw [← rg]
    simp only [Matrix.mul_assoc]
  change residual K I ≤ T.trace + (posteriorError A (principal T I) Z (C*R)).trace at HP
  rw [exactNoise] at HP
  have cmp := (hnoise.mul_mul_conjTranspose_same C).trace_nonneg
  change 0 ≤ (C*(G-T.submatrix f f)*Cᵀ).trace at cmp
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub] at cmp
  change residual K I ≤ T.trace + (A⁻¹+Xᵀ*G⁻¹*X)⁻¹.trace
  rw [← hC]
  unfold posteriorError at HP ⊢
  rw [trace_add] at HP ⊢
  linarith only [HP,cmp]

/-- At a singular limit of regularized positive definite information
matrices the trace of the actual inverses diverges. Lean's algebraic inverse
at a singular matrix therefore never supplies a spurious zero loss. -/
theorem singular_information_diverges {ι κ : Type*} [Fintype κ] [DecidableEq κ] {l : Filter ι}
    (M : ι → Matrix κ κ ℝ) {Z : Matrix κ κ ℝ} (hp : ∀ᶠ i in l, (M i).PosDef)
    (hm : Tendsto M l (𝓝 Z)) (hz : Z.det=0) :
    Tendsto (fun i => (M i)⁻¹.trace) l atTop := by
  have hdet : Tendsto (fun i => (M i).det) l (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,hz] using (continuous_id.matrix_det.continuousAt (x := Z)).tendsto.comp hm
  apply tendsto_atTop.mpr
  intro b
  let c := max 1 b
  have hc : 0<c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpow := pow_pos hc (Fintype.card κ)
  filter_upwards [hp,hdet.eventually_lt_const (one_div_pos.mpr hpow)] with i hi hsmall
  by_contra! hbad
  have htr : (M i)⁻¹.trace ≤ c := hbad.le.trans (le_max_right _ _)
  let P := (M i)⁻¹
  have hP : P.PosDef := hi.inv
  have hprod : P.det ≤ c^(Fintype.card κ) := by
    rw [hP.isHermitian.det_eq_prod_eigenvalues,← Finset.card_univ (α := κ),
      ← Finset.prod_const (s := (univ : Finset κ))]
    apply prod_le_prod (fun j _ => (hP.eigenvalues_pos j).le)
    intro j _
    apply le_trans _ htr
    rw [hP.isHermitian.trace_eq_sum_eigenvalues]
    exact single_le_sum (fun a _ => (hP.eigenvalues_pos a).le) (mem_univ j)
  have hpdet := (M i).det_nonsing_inv_mul_det ((Matrix.isUnit_iff_isUnit_det _).mp hi.isUnit)
  change P.det*(M i).det=1 at hpdet
  have bound := mul_le_mul_of_nonneg_right hprod hi.det_pos.le
  have small := (lt_div_iff₀ hpow).mp hsmall
  linarith only [hpdet,bound,show c^(Fintype.card κ)*(M i).det<1 by simpa [mul_comm] using small]

end
end VolumePaper.FixedEnd
