import VolumePaper.MultiEndHaarRidgeTrace
import VolumePaper.MultiEndHaarWishartCoordinates

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators

theorem gaussian_shifted_diagonal_integrable (N q : ℕ) (d : Fin q→ℝ) (dp : ∀i,0<d i) (i : Fin q) :
    Integrable (fun A : RMat N q=>(Aᵀ*A+diagonal d)⁻¹ i i) (standardArray N q) := by
  let F (A : RMat N q) := Aᵀ*A+diagonal d
  letI : BorelSpace (RMat N q) := inferInstanceAs (BorelSpace (Fin N→Fin q→ℝ))
  have c : Continuous F := by
    apply continuous_pi; intro j; apply continuous_pi; intro k
    change Continuous (fun A : Fin N→Fin q→ℝ=>(∑p,A p j*A p k)+diagonal d j k)
    fun_prop
  have adj : Continuous (fun A=>(F A).adjugate i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp c.matrix_adjugate)
  have m : Measurable (fun A=>(F A)⁻¹ i i) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
    exact c.matrix_det.measurable.inv.mul adj.measurable
  have pd : (diagonal d).PosDef := posDef_diagonal_iff.mpr dp
  apply (integrable_const ((diagonal d)⁻¹ i i)).mono' m.aestronglyMeasurable
  apply Filter.Eventually.of_forall; intro A
  have base : (Aᵀ*A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have top : (F A).PosDef := by dsimp only [F]; rw [add_comm]; exact pd.add_posSemidef base
  have delta : (F A-diagonal d).PosSemidef := by simpa [F] using base
  have comp := (inverse_difference_psd pd top delta).diag_nonneg (i:=i)
  rw [Real.norm_eq_abs,abs_of_nonneg (top.inv.diag_pos (i:=i)).le]
  exact sub_nonneg.mp comp

/-- Conditional on an actual observed full-row-rank frame minor, an
independent Gaussian feature Gram has the sharp expected regularized
trace upper bound. The dimensional factor is the exact Wishart shift. -/
theorem conditional_observed_whitening {N q r : ℕ} (room : q+2<N)
    (e : Fin (q+1) ↪ Fin r) (X : RMat (q+1) r) (pd : (X*Xᵀ).PosDef) {z : ℝ} (zp : 0<z) :
    let c := (N:ℝ)-q-2
    (∫ A,(X*(Aᵀ*A)*Xᵀ+z • (1 : Square (q+1)))⁻¹.trace ∂standardArray N r)≤
      (c • (X*Xᵀ)+z • (1 : Square (q+1)))⁻¹.trace := by
  obtain ⟨O,u,V,ort,up,pv,factor⟩ := observed_row_factors X pd
  let c := (N:ℝ)-q-2
  let d := fun i=>z/(u i)^2
  have dp (i) : 0<d i := div_pos zp (sq_pos_of_pos (up i))
  let C (A : RMat N r) := A*V
  have law := compress_gaussian_features (N:=N) e V pv
  let F (i : Fin (q+1)) (W : RMat N (q+1)) := (Wᵀ*W+diagonal d)⁻¹ i i
  have int (i) : Integrable (F i) (standardArray N (q+1)) := gaussian_shifted_diagonal_integrable _ _ d dp i
  have int' (i) : Integrable (fun A=>(1/(u i)^2)*(F i (C A))) (standardArray N r) :=
    ((law.integrable_comp (int i).aestronglyMeasurable).mpr (int i)).const_mul _
  have bound (i) : (∫ A,F i (C A) ∂standardArray N r)≤1/(c+d i) := by
    have val := gaussian_diagonal_ridge_whitening room i d (fun j=>(dp j).le)
    have ms : AEStronglyMeasurable (F i) ((standardArray N r).map C) := by rw [law.map_eq]; exact (int i).aestronglyMeasurable
    rw [←integral_map law.aemeasurable ms,law.map_eq]
    exact val
  have tr (A : RMat N r) : (X*(Aᵀ*A)*Xᵀ+z • (1 : Square (q+1)))⁻¹.trace=
      ∑i,(1/(u i)^2)*F i (C A) := observed_ridge_trace X A O ort u up V factor z
  simp_rw [tr]
  rw [integral_finsetSum _ (fun i _=>int' i)]
  simp_rw [integral_const_mul]
  apply (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (bound i) (by positivity : 0≤1/(u i)^2))).trans_eq
  have cg : c • (X*Xᵀ)=X*((c • (1 : Square r)))*Xᵀ := by simp [Matrix.mul_smul,Matrix.smul_mul]
  have od : O*Oᵀ=1 := mul_eq_one_comm.mp ort
  have vv : Vᵀ*V=1 := pv
  have repr : c • (X*Xᵀ)+z • (1 : Square (q+1))=
      O*(diagonal u*(c • 1)*diagonal u+z • 1)*Oᵀ := by
    rw [cg,factor,Matrix.mul_add,Matrix.add_mul]
    simp only [transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul,od]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc Vᵀ V,vv,Matrix.one_mul]
  change _=(c • (X*Xᵀ)+z • (1 : Square (q+1)))⁻¹.trace
  rw [repr,inverse_trace_rotate _ _ ort,diagonal_ridge_scaled_trace u up]
  have dd : c • (1 : Square (q+1))+diagonal d=diagonal (fun i=>c+d i) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.one_apply,diagonal_apply,h]
  have cp : 0<c := by
    have h : (q:ℝ)+2<N := by exact_mod_cast room
    dsimp only [c]; linarith
  have di : (diagonal (fun i=>c+d i))⁻¹=diagonal (fun i=>(c+d i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j <;> simp [h,Matrix.one_apply,diagonal_apply,(add_pos cp (dp _)).ne']
  rw [show (diagonal fun i=>z/(u i)^2)=diagonal d from rfl,dd,di]
  simp [one_div]

#print axioms conditional_observed_whitening
end VolumePaper.MultiEnd
