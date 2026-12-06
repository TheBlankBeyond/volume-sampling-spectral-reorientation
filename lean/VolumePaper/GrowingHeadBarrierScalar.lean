import VolumePaper.DesignBarrierScalar

namespace VolumePaper.ExpansionSpectralMean
open Finset

/-- Summed barrier scores yield a single positive reciprocal step usable
at both barriers, including the case of equality in the total scores. -/
theorem joint_score_step {ι : Type*} [Fintype ι] (lower upper : ι → ℝ)
    (nonneg : ∀ i,0≤upper i) (positive : 0<∑ i,upper i)
    (scores : ∑ i,upper i ≤ ∑ i,lower i) :
    ∃ i : ι, 0<lower i ∧ upper i≤lower i := by
  classical
  by_contra! denied
  have le (i : ι) : lower i≤upper i := by
    by_cases h : 0<lower i
    · exact (denied i h).le
    · exact (le_of_not_gt h).trans (nonneg i)
  have pos : ∃ i : ι,0<upper i := by
    by_contra! h
    exact (not_le_of_gt positive) (sum_nonpos fun i _ => h i)
  obtain ⟨i,hi⟩ := pos
  have strict : lower i<upper i := by
    by_cases h : 0<lower i
    · exact denied i h
    · exact (le_of_not_gt h).trans_lt hi
  exact (not_lt_of_ge scores) (sum_lt_sum (fun j _ => le j) ⟨i,mem_univ i,strict⟩)

/-- The inequalities after a common positive step are exactly the lower
trace decrease and upper trace increase budgets. The upper zero-row
case is included by leaving its gain equal to zero. -/
theorem joint_resolvent_budget {step headQuad headGain tailQuad tailGain headDiff tailDiff : ℝ}
    (hstep : 0<step) (hh : 0≤headQuad) (hhd : 0<headDiff) (htd : 0<tailDiff)
    (headScore : step ≤ headGain/headDiff-headQuad)
    (tailScore : tailQuad+tailGain/tailDiff ≤ step)
    (htail : tailQuad<step) :
    headDiff≤headGain/(step+headQuad) ∧ tailGain/(step-tailQuad)≤tailDiff := by
  refine ⟨(le_div_iff₀ (by linarith)).2 ?_, (div_le_iff₀ (sub_pos.mpr htail)).2 ?_⟩
  · have b : step+headQuad≤headGain/headDiff := by linarith
    simpa [mul_comm] using (le_div_iff₀ hhd).1 b
  · have b : tailGain/tailDiff≤step-tailQuad := by linarith
    simpa [mul_comm] using (div_le_iff₀ htd).1 b

#print axioms joint_score_step
#print axioms joint_resolvent_budget

end VolumePaper.ExpansionSpectralMean
