import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi

namespace VolumePaper.MultiEnd
open Real Finset Fintype MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- At the optimizing tilt for a chi-square tail of factor b, the exact
standard Gaussian squared-coordinate moment is the square root of b. -/
theorem gaussian_square_tilt {b : ℝ} (hb : 0<b) :
    ∫ x : ℝ, exp (((1-b⁻¹)/2)*x^2) ∂(gaussianReal 0 1) = Real.sqrt b := by
  have coeff (x : ℝ) : -(x^2)/2+((1-b⁻¹)/2)*x^2 = -(2*b)⁻¹*x^2 := by
    field_simp
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,mul_assoc,
    ←Real.exp_add,coeff,integral_const_mul,integral_gaussian]
  have ratio : π/(2*b)⁻¹=(2*π)*b := by rw [div_inv_eq_mul]; ring
  rw [ratio,Real.sqrt_mul (by positivity : 0≤2*π),inv_mul_cancel_left₀ (by positivity)]

/-- The exponential tail bound for the true product law of independent
standard normal coordinates, with the exact rate used in the companion.
This includes an empty coordinate family. -/
theorem chi_square_upper {b : ℝ} (hb : 1<b) (d : ℕ) :
    (Measure.pi (fun _ : Fin d => gaussianReal 0 1)).real
      {x | b*(d:ℝ) ≤ ∑ i,x i^2} ≤ exp (-((d:ℝ)*(b-1-log b)/2)) := by
  let t := (1-b⁻¹)/2
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let X (x : Fin d → ℝ) := ∑i,x i^2
  have bp : 0<b := by linarith
  have tn : 0≤t := by dsimp [t]; have := (inv_lt_one₀ bp).mpr hb; linarith
  have mom : mgf X μ t=(Real.sqrt b)^d := by
    have prod (x : Fin d → ℝ) : exp (t*X x)=∏i,exp (t*x i^2) := by
      dsimp only [X]
      rw [mul_sum,Real.exp_sum]
    unfold mgf
    simp_rw [prod]
    dsimp only [μ]
    rw [integral_fintype_prod_eq_pow (ι:=Fin d) (fun z : ℝ => exp (t*z^2))]
    simp only [Fintype.card_fin,show ∫x : ℝ,exp (t*x^2) ∂(gaussianReal 0 1) = Real.sqrt b from
      gaussian_square_tilt bp]
  have int : Integrable (fun x => exp (t*X x)) μ := by
    apply Integrable.of_integral_ne_zero
    change mgf X μ t≠0
    exact mom ▸ pow_ne_zero _ (Real.sqrt_pos.mpr bp).ne'
  have bound := measure_ge_le_exp_mul_mgf (μ:=μ) (X:=X) (b*d) tn int
  apply bound.trans
  rw [mom,show (Real.sqrt b)^d = exp ((d:ℝ)*log b/2) by
    rw [show (d:ℝ)*log b/2=(d:ℝ)*log (Real.sqrt b) by rw [Real.log_sqrt bp.le]; ring,
      Real.exp_nat_mul,Real.exp_log (Real.sqrt_pos.mpr bp)]]
  rw [←Real.exp_add]
  apply le_of_eq
  congr 1
  dsimp [t]
  field_simp
  ring

#print axioms gaussian_square_tilt
#print axioms chi_square_upper

/-- The specified-column test under the independent conditional Gaussian
law, before taking the union over choices of columns and row sets. -/
theorem gaussian_column_batch_upper {b : ℝ} (hb : 1<b) (h d : ℕ) :
    (Measure.pi (fun _ : Fin (h*d) => gaussianReal 0 1)).real
      {x | ∀i : Fin h,b*(d:ℝ)≤∑j : Fin d,x (finProdFinEquiv (i,j))^2} ≤
        exp (-((h:ℝ)*d*(b-1-log b)/2)) := by
  have sub : {x : Fin (h*d) → ℝ | ∀i : Fin h,b*(d:ℝ)≤∑j : Fin d,x (finProdFinEquiv (i,j))^2}
      ⊆ {x | b*((h*d:ℕ):ℝ)≤∑j,x j^2} := by
    intro x hx
    have e := sum_le_sum (s:=univ) (fun i _ => hx i)
    change b*((h*d:ℕ):ℝ) ≤ ∑j,x j^2
    rw [←finProdFinEquiv.sum_comp (fun j : Fin (h*d) => x j^2),Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    push_cast
    linarith only [e]
  simpa only [Nat.cast_mul] using (measureReal_mono (μ:=Measure.pi (fun _ : Fin (h*d) =>
    gaussianReal 0 1)) sub).trans (chi_square_upper hb (h*d))

#print axioms gaussian_column_batch_upper
end VolumePaper.MultiEnd
