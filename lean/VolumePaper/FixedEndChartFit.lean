import VolumePaper.FixedEndChartTopology
import VolumePaper.UniversalAttainment

namespace VolumePaper.FixedEnd
open Matrix Filter VolumePaper.Model
open scoped Topology
noncomputable section

set_option maxHeartbeats 900000 in
/-- The hard-row fit persists under perturbation of any row block having
full row rank. Nearby corrections tend to the original fitted coefficients. -/
theorem chart_hard_fit_perturb {r k n : ℕ} (A : RMat r k) (B : RMat r n)
    (D : RMat k n) (h : A*D=B) (ha : (A*Aᵀ).PosDef) :
    ∃ E : RMat r k × RMat r n → RMat k n,
      ContinuousAt E (A,B) ∧ E (A,B)=D ∧
      ∀ᶠ p : RMat r k × RMat r n in 𝓝 (A,B), p.1*E p=p.2 := by
  let G (p : RMat r k × RMat r n) := p.1*p.1ᵀ
  let E (p : RMat r k × RMat r n) : RMat k n :=
    D+p.1ᵀ*(G p)⁻¹*(p.2-p.1*D)
  have cg : Continuous G := continuous_fst.matrix_mul continuous_fst.matrix_transpose
  have cdet : ContinuousAt (fun p => (G p).det) (A,B) := cg.matrix_det.continuousAt
  have hd : (G (A,B)).det≠0 := ha.det_pos.ne'
  have ci : ContinuousAt (fun p => (G p)⁻¹) (A,B) := by
    apply ContinuousAt.comp _ cg.continuousAt
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd
  refine ⟨E, ?_, ?_, ?_⟩
  · let build (q : (RMat r k × RMat r n) × Square r) : RMat k n :=
      D+q.1.1ᵀ*q.2*(q.1.2-q.1.1*D)
    have cb : Continuous build := continuous_const.add
      ((continuous_fst.fst.matrix_transpose.matrix_mul continuous_snd).matrix_mul
        (continuous_fst.snd.sub (continuous_fst.fst.matrix_mul continuous_const)))
    change ContinuousAt (build ∘ fun p => (p,(G p)⁻¹)) (A,B)
    have cc : ContinuousAt (fun p => (p,(G p)⁻¹)) (A,B) := continuousAt_id.prodMk ci
    exact ContinuousAt.comp cb.continuousAt cc
  · simp [E,h]
  · have near := cdet.eventually_ne hd
    filter_upwards [near] with p hp
    have unit : IsUnit (G p).det := isUnit_iff_ne_zero.mpr hp
    have cancel : G p * (G p)⁻¹=1 := mul_nonsing_inv _ unit
    change p.1*(D+p.1ᵀ*(G p)⁻¹*(p.2-p.1*D))=p.2
    rw [Matrix.mul_add]
    rw [show p.1*(p.1ᵀ*(G p)⁻¹*(p.2-p.1*D))=p.2-p.1*D from calc
      _ = (G p*(G p)⁻¹)*(p.2-p.1*D) := by simp only [G,Matrix.mul_assoc]
      _ = _ := by rw [cancel,Matrix.one_mul]]
    abel

#print axioms chart_hard_fit_perturb

/-- If an exact hard-row fit reproduces orthonormal rows, the selected
columns span all those rows. This includes an empty hard block. -/
theorem chart_exact_fit_full_row_rank {r k n : ℕ} (A : RMat r k) (B : RMat r n)
    (D : RMat k n) (fit : A*D=B) (ortho : B*Bᵀ=1) : (A*Aᵀ).PosDef := by
  have herm : (A*Aᵀ).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_self_mul_conjTranspose A).isHermitian
  apply PosDef.of_dotProduct_mulVec_pos herm
  intro x x0
  have nz : Aᵀ*ᵥ x≠0 := by
    intro q
    have z : Bᵀ*ᵥ x=0 := by
      rw [←fit,transpose_mul,←mulVec_mulVec,q,mulVec_zero]
    have zero : B*ᵥ (Bᵀ*ᵥ x)=0 := by rw [z,mulVec_zero]
    rw [mulVec_mulVec,ortho,one_mulVec] at zero
    exact x0 zero
  rw [star_trivial,←mulVec_mulVec,dotProduct_mulVec]
  have eq : x ᵥ* A=Aᵀ*ᵥ x := by rw [←vecMul_transpose,transpose_transpose]
  rw [eq]
  simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr nz

#print axioms chart_exact_fit_full_row_rank

end
end VolumePaper.FixedEnd
