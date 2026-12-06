import VolumePaper.CSSPairCompletion
import VolumePaper.CSSEndCovariance

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

private theorem form_real {n : ℕ} (T : Square n) (u v : Fin n → ℝ) :
    form T u v = u ⬝ᵥ (T *ᵥ v) := by
  simp [form,dotProduct,mulVec,mul_sum]

private theorem dot_sq_real {n : ℕ} (u : Fin n → ℝ) : dot u u = ∑ i,u i^2 := by
  simp [dot,pow_two]

theorem gram_form_eq {n q : ℕ} (Z : RMat n q) (v : Fin q → ℝ) :
    form (Zᵀ*Z) v v = ∑ i,(Z*ᵥ v) i ^2 := by
  rw [form_real,←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  simp [dotProduct,pow_two]

/-- The same quadratic cap holds on both sides of a rectangular Gram. -/
theorem gram_cap_on_rows {n q : ℕ} (Z : RMat n q) (A : ℝ) (hA : 0≤A)
    (hc : ∀ v, form (Zᵀ*Z) v v ≤ A*dot v v) :
    ∀ w, form (Z*Zᵀ) w w ≤ A*dot w w := by
  intro w
  let y := Zᵀ*ᵥ w
  have g : form (Z*Zᵀ) w w = ∑ i,y i^2 := by
    simpa only [transpose_transpose] using gram_form_eq Zᵀ w
  have t : ∑ i,w i*(Z*ᵥ y) i = ∑ i,y i^2 := by
    change w ⬝ᵥ (Z*ᵥ y)=_
    have e : w ᵥ* Z = y := by
      calc
        _ = w ᵥ* (Zᵀ)ᵀ := by rw [transpose_transpose]
        _ = y := by rw [vecMul_transpose]
    rw [dotProduct_mulVec,e]
    simp [y,dotProduct,pow_two]
  have hz := hc y
  rw [gram_form_eq,dot_sq_real] at hz
  have cs := sum_mul_sq_le_sq_mul_sq univ w (Z*ᵥ y)
  rw [t] at cs
  have q0 : 0≤∑ i,y i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have w0 : 0≤∑ i,w i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [g,dot_sq_real]
  by_cases h : (∑ i,y i^2)=0
  · rw [h]
    exact mul_nonneg hA w0
  · have hpos : 0<∑ i,y i^2 := lt_of_le_of_ne q0 (Ne.symm h)
    apply (mul_le_mul_iff_right₀ hpos).mp
    have e := cs.trans (mul_le_mul_of_nonneg_left hz w0)
    nlinarith only [e]

private theorem gram_trace_cap {n q : ℕ} (D : RMat n q) (v : Fin q → ℝ) :
    form (Dᵀ*D) v v ≤ (Dᵀ*D).trace * dot v v := by
  rw [gram_form_eq,dot_sq_real]
  have trace : (Dᵀ*D).trace = ∑ i : Fin n, ∑ j : Fin q,D i j^2 := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,transpose_apply,pow_two]
    exact sum_comm
  rw [trace,sum_mul]
  exact sum_le_sum (fun i _ => sum_mul_sq_le_sq_mul_sq univ (D i) v)

/-- The covariance of the physical fitted tail retains a ray bound with
the exact increment used in the refined CSS theorem. -/
theorem fitted_tail_cap {n d q : ℕ} (U : RMat n d) (Z : RMat n q) (D : RMat d q)
    (hU : Parseval U) (hUZ : Uᵀ*Z=0) (A : ℝ) (hA : 0≤A)
    (hC : ∀ v, form (Zᵀ*Z) v v ≤ A*dot v v) :
    ∀ w, form ((Z-U*D)*(Z-U*D)ᵀ) w w ≤ (A+(Dᵀ*D).trace)*dot w w := by
  have nd : 0≤(Dᵀ*D).trace := by
    simpa [conjTranspose] using (posSemidef_conjTranspose_mul_self D).trace_nonneg
  apply gram_cap_on_rows (Z-U*D) _ (add_nonneg hA nd)
  intro x
  rw [residual_tail_covariance U Z D hU hUZ, form_real,add_mulVec,dotProduct_add,
    ←form_real,←form_real,add_mul]
  exact add_le_add (hC x) (gram_trace_cap D x)

#print axioms fitted_tail_cap
end VolumePaper.CSSEnd
