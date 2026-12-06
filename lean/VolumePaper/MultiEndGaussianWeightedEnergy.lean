import VolumePaper.MultiEndWishartCrossEnergy

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

noncomputable def weightedGram {N : ℕ} (w : Fin N→ℝ) (B : Square N) := ∑i,w i*B i i

theorem weighted_gram_rows {N r : ℕ} (w : Fin N→ℝ) (X : RMat N r) :
    weightedGram w (X*Xᵀ)=∑i,w i*∑j,(X i j)^2 := by
  simp [weightedGram,mul_apply,pow_two]

theorem row_gaussian_energy {N r : ℕ} (i : Fin N) (v : Fin r→ℝ) :
    Integrable (fun A : RMat N r=>(∑j,v j*A i j)^2) (standardArray N r) ∧
    (∫A : RMat N r,(∑j,v j*A i j)^2 ∂standardArray N r)=∑j,(v j)^2 := by
  let W : RMat N r := fun a b=>if a=i then v b else 0
  have repr (A : RMat N r) : (∑a,∑b,W a b*A a b)=∑b,v b*A i b := by
    rw [sum_eq_single i]
    · simp [W]
    · intro a _ neq; simp [W,neq]
    · simp
  have mass : (∑a,∑b,(W a b)^2)=∑b,(v b)^2 := by
    rw [sum_eq_single i]
    · simp [W]
    · intro a _ neq; simp [W,neq]
    · simp
  simpa only [repr,mass] using And.intro (integrable_gaussian_array_energy W) (gaussian_array_linear_energy W)

/-- The radial Gaussian factor carries the exact mean of the anisotropic
energy on an arbitrary deterministic frame. -/
theorem conditional_weighted_gram_mean {N r : ℕ} (w : Fin N→ℝ) (U : RMat N r) :
    let F (A : RMat N r) := weightedGram w (U*(Aᵀ*A)*Uᵀ)
    Integrable F (standardArray N r) ∧ (∫A,F A ∂standardArray N r)=(N:ℝ)*weightedGram w (U*Uᵀ) := by
  let μ := standardArray N r
  have eq (A : RMat N r) :
      weightedGram w (U*(Aᵀ*A)*Uᵀ)=∑i,w i*∑a,(∑j,U i j*A a j)^2 := by
    rw [show U*(Aᵀ*A)*Uᵀ=(U*Aᵀ)*(U*Aᵀ)ᵀ by simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc],
      weighted_gram_rows]
    rfl
  simp only [eq]
  have int (i) : Integrable (fun A : RMat N r=>∑a,(∑j,U i j*A a j)^2) μ :=
    integrable_finset_sum _ (fun a _=>(row_gaussian_energy a (U i)).1)
  have wt (i) := (int i).const_mul (w i)
  refine ⟨integrable_finset_sum _ (fun i _=>wt i),?_⟩
  rw [integral_finset_sum _ (fun i _=>wt i),weighted_gram_rows,mul_sum]
  apply sum_congr rfl; intro i _
  rw [integral_const_mul,integral_finset_sum _ (fun a _=>(row_gaussian_energy a (U i)).1)]
  simp only [(row_gaussian_energy _ _).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms conditional_weighted_gram_mean
end VolumePaper.MultiEnd
