import VolumePaper.MultiEndGaussianRadiusMoments
import VolumePaper.MultiEndGaussianProjection

namespace VolumePaper.MultiEnd
open Module Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem gaussian_inverse_squared_radius {d : ℕ} (room : 2<d) :
    (∫ x,((basisRadius x)^2)⁻¹ ∂standardCoordinates d)=1/((d:ℝ)-2) := by
  have dr : (2:ℝ)<d := by exact_mod_cast room
  have g := gaussian_radius_rpow_moment (show 0<d by omega) (show -(d:ℝ)< -2 by linarith)
  have gp : 0<((d:ℝ)-2)/2 := by linarith
  have gamma := Real.Gamma_add_one gp.ne'
  rw [show ((d:ℝ)-2)/2+1=(d:ℝ)/2 by ring] at gamma
  have f (x : Fin d→ℝ) : (basisRadius x)^(-2:ℝ)=((basisRadius x)^2)⁻¹ := by
    rw [Real.rpow_neg (show 0≤basisRadius x from sqrt_nonneg _) 2,Real.rpow_two]
  simp_rw [f] at g
  exact g.trans (show (2:ℝ)^((-2:ℝ)/2)*Gamma (((d:ℝ)+ -2)/2)/Gamma ((d:ℝ)/2)=1/((d:ℝ)-2) by
    rw [show (-2:ℝ)/2= -1 by norm_num,Real.rpow_neg_one,gamma,←sub_eq_add_neg]
    field_simp [ne_of_gt (Gamma_pos_of_pos gp)]
    <;> ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Inverse-square expectation after conditioning on a fixed column span,
with the exact codimension shift of two. -/
theorem gaussian_inverse_projected_energy (K : Submodule ℝ E) (room : 2<finrank ℝ K) :
    (∫ x, (‖K.orthogonalProjection x‖^2)⁻¹ ∂stdGaussian E)=1/((finrank ℝ K:ℝ)-2) := by
  let d := finrank ℝ K
  let e := (stdOrthonormalBasis ℝ K).repr
  let G := fun v : Fin d→ℝ => e.symm (WithLp.toLp 2 v)
  have law : (standardCoordinates d).map G=stdGaussian K := by
    change (standardCoordinates d).map (e.symm ∘ WithLp.toLp 2)=stdGaussian K
    rw [←Measure.map_map (by fun_prop) (by fun_prop),
      show (standardCoordinates d).map (WithLp.toLp 2)=stdGaussian (EuclideanSpace ℝ (Fin d)) from map_pi_eq_stdGaussian,
      stdGaussian_map]
  have pr := gaussian_orthogonal_projection K
  have measurableEnergy : Measurable (fun y : K=>(‖y‖^2)⁻¹) := (continuous_norm.measurable.pow_const 2).inv
  have push : (∫ x,(‖K.orthogonalProjection x‖^2)⁻¹ ∂stdGaussian E) =
      ∫ y : K,(‖y‖^2)⁻¹ ∂stdGaussian K := by
    rw [←pr.map_eq,integral_map pr.aemeasurable measurableEnergy.aestronglyMeasurable]
  have moment := gaussian_inverse_squared_radius room
  rw [push,←law,integral_map (by dsimp [G]; fun_prop) measurableEnergy.aestronglyMeasurable]
  apply (integral_congr_ae (Filter.Eventually.of_forall ?_)).trans moment
  intro x
  simp only [G,LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq,basisRadius,
    sq_sqrt (Finset.sum_nonneg (fun j _=>sq_nonneg (x j)))]

#print axioms gaussian_inverse_projected_energy
end VolumePaper.MultiEnd
