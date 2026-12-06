import VolumePaper.PairEndLargeCountBracket
import VolumePaper.PairEndDirectRoundedOnset

namespace VolumePaper.PairEnd
open Filter VolumePaper.Model
open scoped Topology Asymptotics
noncomputable section

/-- Assemble the finite lower bracket using the checked (n=4) clause
and the analytic large-count theorem. The unresolved hypothesis is
exactly the remaining finite positive-spectrum inequality, including
dimensions at which the two brackets differ. -/
theorem unrestricted_direct_bracket_of_bounded_counts
    (finite : ∀ n : ℕ,5≤n → n<151 →
      7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2) :
    (∀ n : ℕ,4≤n →
      7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2 ∧
      C n 2≤7/9+2/(9*((n:ℝ)-2))) ∧ C 3 2=1 := by
  refine ⟨?_,dimension_three.1⟩
  intro n hn
  refine ⟨?_,(finite_upper hn).1⟩
  by_cases four : n=4
  · subst n
    exact rounded_four_lower.le
  by_cases early : n<151
  · exact finite n (by omega) early
  · exact rounded_bracket_from_151 (by omega)

#print axioms unrestricted_direct_bracket_of_bounded_counts
end
end VolumePaper.PairEnd
