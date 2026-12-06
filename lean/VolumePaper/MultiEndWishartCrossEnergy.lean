import VolumePaper.MultiEndGaussianMatrixSplit
import VolumePaper.MultiEndGaussianLowerTail

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators RealInnerProductSpace

theorem gaussian_linear_form_energy {ι : Type*} [Fintype ι] (c : ι→ℝ) :
    (∫x,(∑i,c i*x i)^2 ∂(Measure.pi (fun _ : ι=>gaussianReal 0 1)))=∑i,c i^2 := by
  let E := EuclideanSpace ℝ ι
  let v : E := WithLp.toLp 2 c
  let L := innerSL ℝ v
  let e := MeasurableEquiv.toLp 2 (ι→ℝ)
  have law : MeasurePreserving e (Measure.pi (fun _ : ι=>gaussianReal 0 1)) (stdGaussian E) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have mean := variance_dual_stdGaussian L
  rw [variance_eq_integral L.continuous.aemeasurable,integral_strongDual_stdGaussian] at mean
  simp only [sub_zero,innerSL_apply_norm,L] at mean
  change (∫x : E,⟪v,x⟫^2 ∂stdGaussian E)=‖v‖^2 at mean
  rw [←law.integral_comp' (fun x=>⟪v,x⟫^2),EuclideanSpace.real_norm_sq_eq] at mean
  convert mean using 1
  apply integral_congr_ae
  filter_upwards with x
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [v,e,dotProduct,mul_comm]

theorem gaussian_array_linear_energy {m n : ℕ} (w : RMat m n) :
    (∫X,(∑i,∑j,w i j*X i j)^2 ∂standardArray m n)=∑i,∑j,w i j^2 := by
  let μ := gaussianReal 0 1
  have eq := gaussian_linear_form_energy (fun z : Fin m×Fin n=>w z.1 z.2)
  have law := iid_grid_uncurry μ (Fin m) (Fin n)
  rw [←law.integral_comp' (fun v=>(∑z : Fin m×Fin n,w z.1 z.2*v z)^2)] at eq
  simpa [Fintype.sum_prod_type] using eq

theorem integrable_gaussian_array_energy {m n : ℕ} (w : RMat m n) :
    Integrable (fun X=>(∑i,∑j,w i j*X i j)^2) (standardArray m n) := by
  by_cases zero : ∀i j,w i j=0
  · simp [zero]
  · push_neg at zero
    obtain ⟨i,j,h⟩ := zero
    apply Integrable.of_integral_ne_zero
    rw [gaussian_array_linear_energy]
    have term := single_le_sum (s:=univ) (fun j _=>sq_nonneg (w i j)) (mem_univ j)
    have row := single_le_sum (s:=univ) (fun a _=>sum_nonneg (s:=univ) (fun b _=>sq_nonneg (w a b))) (mem_univ i)
    exact ((sq_pos_of_ne_zero h).trans_le (term.trans row)).ne'

/-- Exact mean squared correction cost for the independent Gaussian
cross block in an augmented right-inverse estimator. -/
theorem gaussian_cross_energy {m n t : ℕ} (S : Square m) (P : RMat n t) :
    (∫C,((S*C*P)ᵀ*(S*C*P)).trace ∂standardArray m n)=(Sᵀ*S).trace*(Pᵀ*P).trace := by
  let w (i : Fin m) (j : Fin t) : RMat m n := fun a b=>S i a*P b j
  have entry (C : RMat m n) (i : Fin m) (j : Fin t) :
      (S*C*P) i j=∑a,∑b,(w i j) a b*C a b := by
    simp only [mul_apply,w,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    ring
  have trace (C : RMat m n) : ((S*C*P)ᵀ*(S*C*P)).trace=
      ∑j,∑i,(∑a,∑b,(w i j) a b*C a b)^2 := by
    change (∑j,∑i,(S*C*P) i j*(S*C*P) i j)=_
    simp only [←pow_two,entry]
  simp_rw [trace]
  rw [integral_finset_sum _ (fun j _=>integrable_finset_sum _ (fun i _=>integrable_gaussian_array_energy (w i j)))]
  simp_rw [integral_finset_sum _ (fun i _=>integrable_gaussian_array_energy (w i _)),gaussian_array_linear_energy]
  simp only [w,mul_pow,←mul_sum,←sum_mul,Matrix.trace,diag_apply,mul_apply,transpose_apply,←pow_two]
  rw [sum_comm (f:=fun (i : Fin m) j=>S j i^2)]

#print axioms gaussian_cross_energy
end VolumePaper.MultiEnd

