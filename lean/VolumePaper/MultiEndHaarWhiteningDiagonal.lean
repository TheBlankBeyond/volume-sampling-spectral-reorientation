import VolumePaper.MultiEndOrder
import VolumePaper.MultiEndOrthogonalHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators

/-- Retaining only the ridge in coordinate i bounds the i-th posterior
variance. This is a scalar form of the parallel-sum whitening inequality. -/
theorem inverse_diagonal_ridge_upper {r : ℕ} (X : Square r) (pd : X.PosDef)
    (d : Fin r→ℝ) (dn : ∀j,0≤d j) (i : Fin r) :
    (X+diagonal d)⁻¹ i i ≤ X⁻¹ i i/(1+d i*X⁻¹ i i) := by
  classical
  let v (j : Fin r) := if j=i then d i else 0
  have vp : (diagonal v).PosSemidef := posSemidef_diagonal_iff.mpr (fun j=>by
    by_cases h : j=i <;> simp [v,h,dn])
  have pp := pd.add_posSemidef vp
  let P := X+diagonal v
  have top := pd.add_posSemidef (posSemidef_diagonal_iff.mpr dn)
  have diff : (X+diagonal d-P).PosSemidef := by
    rw [show X+diagonal d-P=diagonal (fun j=>d j-v j) by dsimp [P]; rw [←diagonal_sub]; abel]
    apply posSemidef_diagonal_iff.mpr
    intro j
    by_cases h : j=i <;> simp [v,h,dn]
  have order := (inverse_difference_psd pp top diff).diag_nonneg (i:=i)
  change 0≤P⁻¹ i i-(X+diagonal d)⁻¹ i i at order
  apply (sub_nonneg.mp order).trans_eq
  have px := (Matrix.isUnit_iff_isUnit_det _).mp pd.isUnit
  have pu := (Matrix.isUnit_iff_isUnit_det _).mp pp.isUnit
  have expand : (1+X⁻¹*diagonal v)*P⁻¹=X⁻¹ := by
    rw [show 1+X⁻¹*diagonal v=X⁻¹*P by dsimp [P]; rw [Matrix.mul_add,Matrix.nonsing_inv_mul _ px],
      Matrix.mul_assoc,Matrix.mul_nonsing_inv _ pu,Matrix.mul_one]
  have entry := congrFun (congrFun expand i) i
  rw [Matrix.add_mul,Matrix.one_mul] at entry
  have term : ((X⁻¹*diagonal v)*P⁻¹) i i=X⁻¹ i i*d i*P⁻¹ i i := by
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [Matrix.mul_diagonal,v]
    · intro j _ neq
      simp [Matrix.mul_diagonal,v,neq]
    · simp
  rw [Matrix.add_apply,term] at entry
  have diag := pd.inv.diag_pos (i:=i)
  apply (eq_div_iff (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (dn i) diag.le)))).mpr
  linarith only [entry]

theorem ridge_scalar_tangent {x t d : ℝ} (xn : 0≤x) (tn : 0≤t) (dn : 0≤d) :
    x/(1+d*x) ≤ t/(1+d*t)+(x-t)/(1+d*t)^2 := by
  have a : 0<1+d*x := by positivity
  have b : 0<1+d*t := by positivity
  field_simp
  nlinarith only [mul_nonneg dn (sq_nonneg (x-t))]

#print axioms inverse_diagonal_ridge_upper
#print axioms ridge_scalar_tangent

/-- At a fixed conditioning value, the diagonal means of the inverse
Wishart covariance suffice. Scalar tangency gives the full ridge gain. -/
theorem whitening_expected_diagonal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {r : ℕ} (X : Ω→Square r) (pd : ∀ᵐω ∂μ,(X ω).PosDef)
    (d : Fin r→ℝ) (dn : ∀j,0≤d j) (i : Fin r) {t : ℝ} (tn : 0≤t)
    (int : Integrable (fun ω=>(X ω)⁻¹ i i) μ) (mean : ∫ ω,(X ω)⁻¹ i i ∂μ=t) :
    ∫ ω,(X ω+diagonal d)⁻¹ i i ∂μ ≤ t/(1+d i*t) := by
  let a := t/(1+d i*t)
  let b := (1+d i*t)^2
  have ig : Integrable (fun ω=>a+((X ω)⁻¹ i i-t)/b) μ :=
    (integrable_const a).add ((int.sub (integrable_const t)).div_const b)
  have zero : 0≤ᵐ[μ] (fun ω=>(X ω+diagonal d)⁻¹ i i) := by
    filter_upwards [pd] with ω pos
    exact ((pos.add_posSemidef (posSemidef_diagonal_iff.mpr dn)).inv.diag_pos (i:=i)).le
  have major : (fun ω=>(X ω+diagonal d)⁻¹ i i) ≤ᵐ[μ] (fun ω=>a+((X ω)⁻¹ i i-t)/b) := by
    filter_upwards [pd] with ω pos
    exact (inverse_diagonal_ridge_upper _ pos d dn i).trans
      (ridge_scalar_tangent (pos.inv.diag_pos (i:=i)).le tn (dn i))
  apply (integral_mono_of_nonneg zero ig major).trans_eq
  have ic : Integrable (fun ω=>((X ω)⁻¹ i i-t)/b) μ := (int.sub (integrable_const t)).div_const b
  rw [integral_add (integrable_const a) ic,integral_div b (fun ω=>(X ω)⁻¹ i i-t),
    integral_sub (f:=fun ω=>(X ω)⁻¹ i i) (g:=fun _=>t) int (integrable_const t),mean]
  simp [a]

#print axioms whitening_expected_diagonal
end VolumePaper.MultiEnd
