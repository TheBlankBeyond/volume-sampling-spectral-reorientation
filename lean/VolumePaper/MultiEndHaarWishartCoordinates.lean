import VolumePaper.MultiEndHaarWishartMean
import VolumePaper.MultiEndHaarGaussianCompression
import VolumePaper.MultiEndHaarWhiteningDiagonal
import VolumePaper.MultiEndWishartNonsingular

namespace VolumePaper.MultiEnd
open Matrix Module Finset Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

private theorem permute_inverse_diagonal {q n : ℕ} (e : Fin q ≃ Fin q) (i : Fin q)
    (a : Fin q→EuclideanSpace ℝ (Fin n)) :
    physicalInverseDiagonal i (a ∘ e)=physicalInverseDiagonal (e i) a := by
  let M := rawColumns a
  have gram : (rawColumns (a ∘ e))ᵀ*rawColumns (a ∘ e)=(Mᵀ*M).submatrix e e := by
    ext j k
    rfl
  simp only [physicalInverseDiagonal,gram,inv_submatrix_equiv,Matrix.submatrix_apply,M]

theorem gaussian_inverse_wishart_any {n q : ℕ} (room : q+2<n) (i : Fin (q+1)) :
    let E := EuclideanSpace ℝ (Fin n)
    let μ := Measure.pi (fun _ : Fin (q+1)=>stdGaussian E)
    Integrable (physicalInverseDiagonal (n:=n) i) μ ∧
      (∫ a,physicalInverseDiagonal (n:=n) i a ∂μ)≤1/((n:ℝ)-q-2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := Measure.pi (fun _ : Fin (q+1)=>stdGaussian E)
  let e := Equiv.swap (0 : Fin (q+1)) i
  let T (a : Fin (q+1)→E) := a ∘ e
  have law : MeasurePreserving T μ μ := iid_restrict_labels (stdGaussian E) e.toEmbedding
  have eq (a : Fin (q+1)→E) : physicalInverseDiagonal 0 (T a)=physicalInverseDiagonal i a := by
    rw [show T a=a ∘ e from rfl,permute_inverse_diagonal,show e 0=i from Equiv.swap_apply_left _ _]
  have source := gaussian_inverse_wishart_first room
  have int := (law.integrable_comp (measurable_physical_inverse_diagonal (n:=n) (0 : Fin (q+1))).aestronglyMeasurable).mpr source.1
  have val : (∫a,physicalInverseDiagonal (n:=n) 0 (T a) ∂μ) =
      ∫ a,physicalInverseDiagonal (n:=n) (0 : Fin (q+1)) a ∂μ := by
    have identity := integral_map law.aemeasurable (measurable_physical_inverse_diagonal (n:=n) (0 : Fin (q+1))).aestronglyMeasurable
    rw [law.map_eq] at identity
    exact identity.symm
  exact ⟨by simpa only [Function.comp_def,eq] using int,by simpa only [eq] using val.le.trans source.2⟩

theorem gaussian_array_inverse_wishart_diagonal {n q : ℕ} (room : q+2<n) (i : Fin (q+1)) :
    let F (A : RMat n (q+1)) := (Aᵀ*A)⁻¹ i i
    Integrable F (standardArray n (q+1)) ∧
      (∫ A,F A ∂standardArray n (q+1))≤1/((n:ℝ)-q-2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := Measure.pi (fun _ : Fin (q+1)=>stdGaussian E)
  let T (A : RMat n (q+1)) (j : Fin (q+1)) : E := WithLp.toLp 2 (fun k=>A k j)
  have cm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n→ℝ)) (standardCoordinates n) (stdGaussian E) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have law : MeasurePreserving T (standardArray n (q+1)) μ :=
    (measurePreserving_pi _ _ (fun _ : Fin (q+1)=>cm)).comp (transpose_standard_array n (q+1))
  have theoremI := gaussian_inverse_wishart_any room i
  refine ⟨(law.integrable_comp (measurable_physical_inverse_diagonal (n:=n) i).aestronglyMeasurable).mpr theoremI.1,?_⟩
  have eq := integral_map law.aemeasurable (measurable_physical_inverse_diagonal (n:=n) i).aestronglyMeasurable
  rw [law.map_eq] at eq
  exact eq.symm.le.trans theoremI.2

#print axioms gaussian_array_inverse_wishart_diagonal

/-- Diagonal ridge expectation for the actual rectangular standard
Gaussian array. Its precision shift is n-(q+1)-1, on every coordinate. -/
theorem gaussian_diagonal_ridge_whitening {n q : ℕ} (room : q+2<n) (i : Fin (q+1))
    (d : Fin (q+1)→ℝ) (dn : ∀j,0≤d j) :
    (∫ A,(Aᵀ*A+diagonal d)⁻¹ i i ∂standardArray n (q+1)) ≤ 1/((n:ℝ)-q-2+d i) := by
  let μ := standardArray n (q+1)
  let t := ∫ A,(Aᵀ*A)⁻¹ i i ∂μ
  let c := (n:ℝ)-q-2
  have cp : 0<c := by
    have h : (q:ℝ)+2<n := by exact_mod_cast room
    dsimp only [c]
    linarith
  have tn : 0≤t := integral_nonneg (fun A=>(Matrix.posSemidef_conjTranspose_mul_self A).inv.diag_nonneg)
  have fit : n-(q+1)+(q+1)=n := by omega
  have rank := gaussian_rectangular_full_rank (n-(q+1)) (q+1)
  rw [fit] at rank
  have pd : ∀ᵐ A ∂μ,(Aᵀ*A).PosDef :=
    rank.mono (fun A h=>(Matrix.posSemidef_conjTranspose_mul_self A).posDef_iff_det_ne_zero.mpr h)
  obtain ⟨int,ub⟩ := gaussian_array_inverse_wishart_diagonal room i
  have estimate := whitening_expected_diagonal μ (fun A=>Aᵀ*A) pd d dn i tn int rfl
  apply estimate.trans
  change t/(1+d i*t)≤1/(c+d i)
  have den : 0<1+d i*t := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (dn i) tn)
  apply (div_le_div_iff₀ den (add_pos_of_pos_of_nonneg cp (dn i))).mpr
  have bound : t*c≤1 := (le_div_iff₀ cp).mp ub
  linarith only [bound]

#print axioms gaussian_diagonal_ridge_whitening
end VolumePaper.MultiEnd
