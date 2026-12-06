import VolumePaper.MultiEndGaussianProjection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace VolumePaper.MultiEnd
open Real Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

/-- Lower chi-square tail at b<1, with the same optimized exponential
rate as the upper tail. -/
theorem chi_square_lower {b : ℝ} (bp : 0<b) (small : b<1) (d : ℕ) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).real
      {x | (∑i,x i^2)≤b*(d:ℝ)} ≤ exp (-((d:ℝ)*(b-1-log b)/2)) := by
  let t := (1-b⁻¹)/2
  let X (x : Fin d→ℝ) := ∑i,x i^2
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  have tn : t≤0 := by dsimp [t]; have := (one_lt_inv₀ bp).mpr small; linarith
  have prod (x : Fin d→ℝ) : exp (t*X x) = ∏i,exp (t*x i^2) := by
    dsimp [X]; rw [mul_sum,Real.exp_sum]
  have mom : mgf X μ t=(Real.sqrt b)^d := by
    unfold mgf
    simp_rw [prod]
    dsimp only [μ]
    rw [integral_fintype_prod_eq_pow (ι:=Fin d) (fun z : ℝ => exp (t*z^2))]
    simp only [Fintype.card_fin,show ∫x : ℝ,exp (t*x^2) ∂(gaussianReal 0 1) = Real.sqrt b from
      gaussian_square_tilt bp]
  have int : Integrable (fun x => exp (t*X x)) μ :=
    Integrable.of_integral_ne_zero (show mgf X μ t ≠ 0 from mom ▸ pow_ne_zero _ (Real.sqrt_pos.mpr bp).ne')
  apply (measure_le_le_exp_mul_mgf (μ:=μ) (X:=X) (b*d) tn int).trans_eq
  rw [mom,show (Real.sqrt b)^d = exp ((d:ℝ)*log b/2) by
    rw [show (d:ℝ)*log b/2=(d:ℝ)*log (Real.sqrt b) by rw [Real.log_sqrt bp.le]; ring,
      Real.exp_nat_mul,Real.exp_log (Real.sqrt_pos.mpr bp)],←Real.exp_add]
  congr 1
  dsimp [t]
  field_simp
  ring

/-- All fixed unit directions of the Gaussian sampling matrix have
independent standard normal observations, on the same row-product law. -/
theorem gaussian_row_evaluations {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) (unit : ‖v‖=1) (N : ℕ) :
    MeasurePreserving (fun x : Fin N→E => fun i => ⟪v,x i⟫)
      (Measure.pi (fun _ => stdGaussian E)) (Measure.pi (fun _ => gaussianReal 0 1)) := by
  let L := innerSL ℝ v
  have law : MeasurePreserving L (stdGaussian E) (gaussianReal 0 1) := by
    refine ⟨L.continuous.measurable,?_⟩
    rw [IsGaussian.map_eq_gaussianReal,integral_strongDual_stdGaussian,variance_dual_stdGaussian]
    simp [L,innerSL_apply_norm,unit]
  exact measurePreserving_pi _ _ (fun _ => law)

theorem gaussian_net_exponents :
    1+log 129 ≤ 2*((1/64:ℝ)-1-log (1/64)) ∧
    1+log 129 ≤ 2*(9-1-log 9) := by
  have l2 := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 5
  have lo2 := Real.sum_range_le_log_div (x:=1/3) (by norm_num) (by norm_num) 3
  have l3 := Real.log_div_le_sum_range_add (x:=1/2) (by norm_num) (by norm_num) 5
  norm_num [sum_range_succ] at l2 lo2 l3
  have log129 : log 129 ≤ 7*log 2+1/128 := by
    rw [show (129:ℝ)=(129/128)*(2^7) by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    have rt := Real.log_le_sub_one_of_pos (show (0:ℝ)<129/128 by norm_num)
    linarith
  rw [show (1/64:ℝ)=((2:ℝ)^6)⁻¹ by norm_num,Real.log_inv,Real.log_pow,
    show (9:ℝ)=(3:ℝ)^2 by norm_num,Real.log_pow]
  norm_num only [Nat.cast_ofNat,show (3:ℝ)^2=9 by norm_num]
  constructor <;> linarith

#print axioms chi_square_lower
#print axioms gaussian_row_evaluations
#print axioms gaussian_net_exponents
end VolumePaper.MultiEnd
