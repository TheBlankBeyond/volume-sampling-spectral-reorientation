import VolumePaper.MultiEndGaussianChiSquare
import Mathlib.Probability.Distributions.Gaussian.Multivariate

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal projection onto any fixed subspace sends the standard
Gaussian to the standard Gaussian law on that physical subspace. -/
theorem gaussian_orthogonal_projection (K : Submodule ℝ E) :
    MeasurePreserving K.orthogonalProjection (stdGaussian E) (stdGaussian K) := by
  refine ⟨by fun_prop,Measure.ext_of_charFun (funext fun t => ?_)⟩
  calc
    _ = charFun (stdGaussian E) (t:E) := by
      rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
      simp only [K.inner_orthogonalProjection_eq_of_mem_right]
    _ = _ := by rw [charFun_stdGaussian,charFun_stdGaussian]; rfl

/-- The exact Chernoff rate for the squared norm is invariant under the
choice of Euclidean coordinates in a finite-dimensional inner-product space. -/
theorem gaussian_norm_upper (b : ℝ) (hb : 1<b) :
    (stdGaussian E).real {x : E | b*(finrank ℝ E:ℝ)≤‖x‖^2} ≤
      Real.exp (-((finrank ℝ E:ℝ)*(b-1-Real.log b)/2)) := by
  let d := finrank ℝ E
  let F := EuclideanSpace ℝ (Fin d)
  let e : E ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ E).repr
  let G := fun z : Fin d → ℝ => e.symm (WithLp.toLp 2 z)
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have law : μ.map G=stdGaussian E := by
    change μ.map (e.symm ∘ WithLp.toLp 2)=stdGaussian E
    rw [←Measure.map_map (by fun_prop) (by fun_prop)]
    rw [show μ.map (WithLp.toLp 2) = stdGaussian F from map_pi_eq_stdGaussian,stdGaussian_map]
  have meas : MeasurableSet {x : E | b*(d:ℝ)≤‖x‖^2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [←law,map_measureReal_apply_of_aemeasurable (by dsimp [G]; fun_prop) meas]
  have pre : G ⁻¹' {x : E | b*(d:ℝ)≤‖x‖^2} = {z : Fin d→ℝ | b*(d:ℝ)≤∑i,z i^2} := by
    ext z
    change (_≤‖e.symm (WithLp.toLp 2 z)‖^2) ↔ _
    rw [e.symm.norm_map,EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [pre]
  exact chi_square_upper hb d

/-- Conditional on any fixed span, the independent remaining columns
obey the companion's specified-column tail estimate in its complement. -/
theorem gaussian_projected_column_batch (K : Submodule ℝ E) (b : ℝ) (hb : 1<b) (h : ℕ) :
    (Measure.pi (fun _ : Fin h => stdGaussian E)).real
      {x | ∀i,b*(finrank ℝ K:ℝ)≤‖K.orthogonalProjection (x i)‖^2} ≤
      Real.exp (-((h:ℝ)*(finrank ℝ K:ℝ)*(b-1-Real.log b)/2)) := by
  let S : Set K := {z | b*(finrank ℝ K:ℝ)≤‖z‖^2}
  have ms : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have single := gaussian_orthogonal_projection K
  have eq : (stdGaussian E).real (K.orthogonalProjection ⁻¹' S)=(stdGaussian K).real S := by
    rw [←single.map_eq,map_measureReal_apply_of_aemeasurable single.aemeasurable ms]
  have rect : {x : Fin h → E | ∀i,b*(finrank ℝ K:ℝ)≤‖K.orthogonalProjection (x i)‖^2} =
      Set.univ.pi (fun _ : Fin h => K.orthogonalProjection ⁻¹' S) := by ext z; simp [S]
  rw [rect,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  simp only [←measureReal_def,eq,prod_const,card_univ,Fintype.card_fin]
  have one := gaussian_norm_upper (E:=K) b hb
  change (stdGaussian K).real S ≤ _ at one
  have raised := pow_le_pow_left₀ measureReal_nonneg one h
  apply raised.trans_eq
  rw [←Real.exp_nat_mul]
  congr 1
  ring

#print axioms gaussian_orthogonal_projection
#print axioms gaussian_projected_column_batch
end VolumePaper.MultiEnd
