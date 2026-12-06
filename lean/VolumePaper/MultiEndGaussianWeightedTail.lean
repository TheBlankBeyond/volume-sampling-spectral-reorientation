import VolumePaper.MultiEndGaussianWeightedEnergy

namespace VolumePaper.MultiEnd
open Matrix Real Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

private theorem tilted_square_bound {t w M : ℝ} (tp : 0<t) (wn : 0≤w) (wm : w≤M) :
    (∫x : ℝ,exp ((-t*w)*x^2) ∂gaussianReal 0 1) ≤ exp (-t*(1-2*t*M)*w) := by
  let b := (1+2*t*w)⁻¹
  have p : 0<1+2*t*w := by positivity
  have bp : 0<b := inv_pos.mpr p
  have coeff : -t*w=(1-b⁻¹)/2 := by simp [b]; ring
  rw [coeff,gaussian_square_tilt bp,←Real.exp_log (sqrt_pos.mpr bp),log_sqrt bp.le,show log b= -log (1+2*t*w) by simp [b]]
  apply Real.exp_le_exp.mpr
  have lg := Real.one_sub_inv_le_log_of_pos p
  have tn : 0≤2*t*w := by positivity
  have z : (2*t*w)*(1-2*t*w)≤1-(1+2*t*w)⁻¹ := by
    rw [←sub_nonneg]
    apply nonneg_of_mul_nonneg_right (a:=(1+2*t*w)) _ p
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (2*t*w)) tn]
  have ord := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left wm (by positivity : 0≤2*t)) tn
  linarith only [lg,z,ord]

theorem weighted_gaussian_lower {ι : Type*} [Fintype ι] (w : ι→ℝ) {M δ : ℝ}
    (mp : 0<M) (dp : 0<δ) (wn : ∀i,0≤w i) (wm : ∀i,w i≤M) :
    (Measure.pi (fun _ : ι=>gaussianReal 0 1)).real
      {x | (∑i,w i*(x i)^2)≤(1-δ)*∑i,w i} ≤ exp (-(δ^2/(8*M))*(∑i,w i)) := by
  let t := δ/(4*M)
  let X (x : ι→ℝ) := ∑i,w i*(x i)^2
  let μ := Measure.pi (fun _ : ι=>gaussianReal 0 1)
  have tp : 0<t := div_pos dp (by positivity)
  have fac (x) : exp (-t*X x)=∏i,exp ((-t*w i)*(x i)^2) := by
    dsimp only [X]
    rw [mul_sum,Real.exp_sum]
    simp only [mul_assoc]
  have m : mgf X μ (-t)=∏i,∫x : ℝ,exp ((-t*w i)*x^2) ∂gaussianReal 0 1 := by
    unfold mgf
    simp_rw [fac]
    exact integral_fintype_prod_eq_prod (μ:=fun _ : ι=>gaussianReal 0 1) (fun i x=>exp ((-t*w i)*x^2))
  have mass (i) : 0<∫x : ℝ,exp ((-t*w i)*x^2) ∂gaussianReal 0 1 := by
    let b := (1+2*t*w i)⁻¹
    have bp : 0<b := inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) (wn i)))
    rw [show -t*w i=(1-b⁻¹)/2 by simp [b]; ring,gaussian_square_tilt bp]
    exact sqrt_pos.mpr bp
  have ig : Integrable (fun x=>exp (-t*X x)) μ := Integrable.of_integral_ne_zero
    (show mgf X μ (-t)≠0 from m ▸ (prod_pos (fun i _=>mass i)).ne')
  have tail := measure_le_le_exp_mul_mgf (μ:=μ) (X:=X) ((1-δ)*∑i,w i) (neg_nonpos.mpr tp.le) ig
  change μ.real {x | X x≤_}≤_
  apply tail.trans
  rw [m]
  apply (mul_le_mul_of_nonneg_left (prod_le_prod (fun i _=>(mass i).le)
    (fun i _=>tilted_square_bound tp (wn i) (wm i))) (Real.exp_pos _).le).trans_eq
  rw [←Real.exp_sum,←Real.exp_add,←mul_sum]
  congr 1
  dsimp [t]
  field_simp
  ring

/-- Lower tail of the full weighted Gaussian Gram energy for a block
of L columns. Each weight occurs L times under the product array law. -/
theorem weighted_gaussian_block_lower (N L : ℕ) (w : Fin N→ℝ) {M δ : ℝ}
    (mp : 0<M) (dp : 0<δ) (wn : ∀i,0≤w i) (wm : ∀i,w i≤M) :
    (standardArray N L).real {A | weightedGram w (A*Aᵀ)≤(1-δ)*((L:ℝ)*∑i,w i)} ≤
      exp (-(δ^2/(8*M))*((L:ℝ)*∑i,w i)) := by
  let v (a : Fin N×Fin L) := w a.1
  have h := weighted_gaussian_lower v mp dp (fun a=>wn a.1) (fun a=>wm a.1)
  have eq : ∑a,v a=(L:ℝ)*∑i,w i := by simp [v,Fintype.sum_prod_type,mul_sum]
  rw [eq] at h
  let μ := gaussianReal 0 1
  have law := iid_grid_uncurry μ (Fin N) (Fin L)
  let S := {x : Fin N×Fin L→ℝ | (∑a,v a*(x a)^2)≤(1-δ)*((L:ℝ)*∑i,w i)}
  have ms : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  rw [←law.measureReal_preimage ms.nullMeasurableSet] at h
  convert h using 2
  ext A
  change weightedGram w (A*Aᵀ)≤_ ↔ (∑a,v a*(A a.1 a.2)^2)≤_
  simp only [weighted_gram_rows,Fintype.sum_prod_type,v,mul_sum]

#print axioms weighted_gaussian_block_lower
end VolumePaper.MultiEnd
