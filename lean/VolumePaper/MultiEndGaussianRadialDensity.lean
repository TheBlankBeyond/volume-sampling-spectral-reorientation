import VolumePaper.MultiEndGaussianMatrixSplit
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi

namespace VolumePaper.MultiEnd
open Real Finset Matrix MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- The genuine coordinate-product Gaussian has its usual product density
against Lebesgue measure, including the zero-coordinate product. -/
theorem standard_coordinates_density (d : ℕ) :
    standardCoordinates d=(volume : Measure (Fin d→ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏i,gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro S ms
  rw [withDensity_apply _ (MeasurableSet.univ_pi ms),volume_pi,Measure.restrict_pi_pi]
  have ig : Integrable (fun x : Fin d→ℝ=>∏i,gaussianPDFReal 0 1 (x i)) (.pi (fun i=>volume.restrict (S i))) :=
    Integrable.fintype_prod (fun i=> (integrable_gaussianPDFReal 0 1).restrict)
  rw [←ofReal_integral_eq_lintegral_ofReal ig (ae_of_all _ (fun x=>prod_nonneg (fun i _=>gaussianPDFReal_nonneg _ _ _))),
    integral_fintype_prod_eq_prod]
  have pos (i : Fin d) : 0≤∫ x in S i,gaussianPDFReal 0 1 x := integral_nonneg (fun _=>gaussianPDFReal_nonneg _ _ _)
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _=>pos i)]
  exact prod_congr rfl (fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (S i)).symm)

theorem gaussian_radius_integral (d : ℕ) (F : ℝ→ℝ) :
    (∫x,F (basisRadius x) ∂(standardCoordinates d))=
      (sqrt (2*π))⁻¹^d*∫v : EuclideanSpace ℝ (Fin d),exp (-(‖v‖^2)/2)*F ‖v‖ := by
  let dens (x : Fin d→ℝ) := ∏i,gaussianPDFReal 0 1 (x i)
  have dn (x) : 0≤dens x := prod_nonneg (fun i _=>gaussianPDFReal_nonneg _ _ _)
  have dm : Measurable dens := by dsimp only [dens]; fun_prop
  rw [standard_coordinates_density]
  rw [integral_withDensity_eq_integral_toReal_smul dm.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (dn _),smul_eq_mul]
  have vol := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  rw [←vol.integral_comp' (fun x : Fin d→ℝ => dens x*F (basisRadius x)),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have q := EuclideanSpace.real_norm_sq_eq v
  have rad : basisRadius (WithLp.ofLp v)=‖v‖ := by
    rw [basisRadius,←q,Real.sqrt_sq (norm_nonneg _)]
  change dens (WithLp.ofLp v)*F (basisRadius (WithLp.ofLp v))=_
  rw [rad]
  dsimp only [dens,gaussianPDFReal]
  simp only [NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,←Real.exp_sum]
  rw [←sum_div,sum_neg_distrib,←q]
  ring

#print axioms gaussian_radius_integral
end VolumePaper.MultiEnd
