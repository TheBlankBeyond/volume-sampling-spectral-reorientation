import VolumePaper.FixedEndTuples
import VolumePaper.DesignBarrierStep
import VolumePaper.PairTailSpectralData

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators
noncomputable section

/-- The Gibbs weights on physical rows in Appendix A yield an actual finite
isotropic law. The norm bound is dimension independent. T need only have a
nonnegative diagonal of trace one for this normalization. -/
theorem normalized_row_law {n r : ℕ} (U : RMat n r) (hU : Parseval U)
    (T : Square n) (htr : T.trace=1) (hn : ∀ i, 0 ≤ T i i)
    {ε : ℝ} (he : 0 < ε) (ht : ∀ i, 0 < T i i + ε*∑ j, (U i j)^2) :
    let t := fun i => T i i + ε*∑ j, (U i j)^2
    let c := 1+r*ε
    let p := fun i => t i/c
    let Z : RMat n r := fun i j => Real.sqrt c / Real.sqrt (t i) * U i j
    Isotropic p Z ∧ ∀ i, ∑ j, (Z i j)^2 ≤ c/ε := by
  let t := fun i => T i i + ε*∑ j, (U i j)^2
  let c := 1+r*ε
  have hc : 0<c := by dsimp [c]; positivity
  have ht' (i) : 0<t i := ht i
  have scale (i) : (Real.sqrt c / Real.sqrt (t i))^2 = c/t i := by
    rw [div_pow,Real.sq_sqrt hc.le,Real.sq_sqrt (ht' i).le]
  have normCol (j : Fin r) : ∑ i, (U i j)^2=1 := by
    have H := congrArg (fun M : Square r => M j j) hU
    change (Uᵀ*U) j j = (1 : Square r) j j at H
    simpa [Matrix.mul_apply,pow_two] using H
  constructor
  · constructor
    · exact fun i => div_pos (ht' i) hc
    · change ∑ i, t i/c=1
      rw [← sum_div,div_eq_one_iff_eq hc.ne']
      unfold t c
      rw [sum_add_distrib,← mul_sum,sum_comm (f := fun i j => U i j^2)]
      simp_rw [normCol]
      change T.trace+ε*(∑ _ : Fin r, (1:ℝ))=_
      simp [htr,mul_comm]
    · ext j k
      change (∑ i, (t i/c) • vecMulVec _ _) j k = (1 : Square r) j k
      rw [← show Uᵀ*U=1 from hU,Matrix.sum_apply,Matrix.mul_apply]
      apply sum_congr rfl
      intro i _
      change t i/c*((Real.sqrt c/Real.sqrt (t i)*U i j)*(Real.sqrt c/Real.sqrt (t i)*U i k)) =
        U i j*U i k
      rw [show (Real.sqrt c/Real.sqrt (t i)*U i j)*(Real.sqrt c/Real.sqrt (t i)*U i k) =
        (Real.sqrt c/Real.sqrt (t i))^2*(U i j*U i k) by ring,scale]
      field_simp [hc.ne',(ht' i).ne']
  · intro i
    change (∑ j, (Real.sqrt c / Real.sqrt (t i) * U i j)^2) ≤ c/ε
    simp_rw [mul_pow,← mul_sum,scale]
    change c/t i*(∑ j, U i j^2) ≤ c/ε
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (ht' i) he]
    have h := mul_nonneg hc.le (hn i)
    dsimp only [t]
    nlinarith only [h]

/-- Exact energy of two independent normalized draws, including the case
where the two physical labels agree. The eigenvalue ceiling is imposed on the
physical tail spectrum, not separately on the individual matrix entries. -/
theorem normalized_noise_second_moment {n : ℕ} (O : Square n) (ho : Orthogonal O)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i=1) (A : ℝ) (ha : ∀ i, w i≤A)
    (t : Fin n → ℝ) (ht : ∀ i, 0<t i) {c : ℝ} (hc : 0<c) :
    let T := orientation w O
    let p := fun i => t i / c
    ∑ i, ∑ j, p i*p j*((T i j)^2/(t i*t j)) ≤ A/c^2 := by
  let T := orientation w O
  have hsym : Tᵀ=T := by simp [T,orientation,transpose_mul,Matrix.mul_assoc]
  have hsq : T*T=orientation (fun i => (w i)^2) O := by
    unfold T orientation
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O,show Oᵀ*O=1 from ho,Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal w),diagonal_mul_diagonal]
    simp only [pow_two]
  have hnorm : ∑ i, ∑ j, T i j^2 = ∑ i, w i^2 := by
    have htr := congrArg Matrix.trace hsq
    rw [universal_trace_orientation _ _ ho] at htr
    rw [← htr]
    apply sum_congr rfl
    intro i _
    change _ = ∑ j, T i j*T j i
    apply sum_congr rfl
    intro j _
    have hij := congrFun (congrFun hsym i) j
    change T j i=T i j at hij
    rw [hij,pow_two]
  change (∑ i, ∑ j, t i/c*(t j/c)*(T i j^2/(t i*t j))) ≤ A/c^2
  have he (i j) : t i/c*(t j/c)*(T i j^2/(t i*t j)) = T i j^2/c^2 := by
    field_simp [(ht i).ne',(ht j).ne',hc.ne']
  simp_rw [he,← sum_div]
  rw [hnorm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have H := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (ha i) (hw i))
  simpa [pow_two,← sum_mul,hm] using H

end
end VolumePaper.FixedEnd
