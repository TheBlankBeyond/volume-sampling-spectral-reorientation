import VolumePaper.MultiEndGaussianWeightedEnergy
import VolumePaper.MultiEndHaarMinorComparison

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem measurable_weighted_gram {N : ℕ} (w : Fin N→ℝ) : Measurable (weightedGram w) := by
  change Measurable (fun B : Fin N→Fin N→ℝ =>∑i,w i*B i i)
  fun_prop

theorem measurable_weighted_gram_rows {N r : ℕ} (w : Fin N→ℝ) :
    Measurable (fun U : RMat N r=>weightedGram w (U*Uᵀ)) := by
  simp_rw [weighted_gram_rows]
  change Measurable (fun U : Fin N→Fin r→ℝ =>∑i,w i*∑j,(U i j)^2)
  fun_prop

/-- A lower-tail comparison at the exact scale for a prescribed block of
Haar directions. It uses only the independent polar radius and the exact
conditional mean, so no orthogonal-group concentration axiom is needed. -/
theorem weighted_haar_block_comparison (s L : ℕ) (e : Fin L ↪ Fin (s+L))
    (w : Fin (s+L)→ℝ) (wn : ∀i,0≤w i) {h H : ℝ} (hp : 0<H) :
    let N := s+L
    ENNReal.ofReal (1-h/H)*haarFrame N L e {U | (N:ℝ)*weightedGram w (U*Uᵀ)≤h} ≤
      standardArray N L {A | weightedGram w (A*Aᵀ)≤H} := by
  let N := s+L
  let μ := standardArray N L
  let ν := haarFrame N L e
  let S := {B : Square N | weightedGram w B≤H}
  let K := {U : RMat N L | (N:ℝ)*weightedGram w (U*Uᵀ)≤h}
  let p := ENNReal.ofReal (1-h/H)
  have ms : MeasurableSet S := measurableSet_le (measurable_weighted_gram w) measurable_const
  have mk : MeasurableSet K := measurableSet_le (measurable_const.mul (measurable_weighted_gram_rows w)) measurable_const
  have ave := gaussian_gram_section_average s L e S ms
  change p*ν K≤μ {A | A*Aᵀ∈S}
  rw [←ave,show p*ν K=∫⁻U,K.indicator (fun _=>p) U ∂ν by rw [lintegral_indicator mk]; simp]
  apply lintegral_mono
  intro U
  by_cases low : U∈K
  · rw [Set.indicator_of_mem low]
    let F (A : RMat N L) := weightedGram w (U*(Aᵀ*A)*Uᵀ)
    have mf : Measurable F := by
      change Measurable (fun A : Fin N→Fin L→ℝ =>∑i,w i*(∑j,(∑k,U i k*(∑t,A t k*A t j))*U i j))
      fun_prop
    have nn (A) : 0≤F A := by
      have ps := (Matrix.posSemidef_conjTranspose_mul_self A).mul_mul_conjTranspose_same U
      exact sum_nonneg (fun i _=>mul_nonneg (wn i) (ps.diag_nonneg (i:=i)))
    obtain ⟨ig,mean⟩ := conditional_weighted_gram_mean w U
    exact ridge_markov_lower μ F mf ig nn hp (mean.le.trans low)
  · rw [Set.indicator_of_notMem low]
    exact zero_le

#print axioms weighted_haar_block_comparison
end VolumePaper.MultiEnd
