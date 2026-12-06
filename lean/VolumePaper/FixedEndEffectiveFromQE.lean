import VolumePaper.FixedEndFormulaDecisions

namespace VolumePaper.FixedEnd
open VolumePaper.Model

/-- Natural rank cutoffs, a natural uniform dimension threshold, and rational
approximants for the two limits and the two all-dimension infima. -/
structure FixedCountApproximation where
  directRank : ℕ
  inverseRank : ℕ
  dimension : ℕ
  values : (ℚ×ℚ)×(ℚ×ℚ)

def fixedCountApproximationFromQE (E : OneVariableEliminator) (h : EliminatesOneVariable E)
    {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q) : FixedCountApproximation :=
  let A := fixedCountDecisionsFromElimination E
  let cert := fixed_count_decisions_from_elimination_correct E h
  ⟨effectiveDirectCutoff k q,effectiveInverseCutoff k (effectiveWorkingSize k q),
   dimensionFromDecision hk hp hq (A.dimension k p q) (cert.dimension k p q),
   fixedCountNamesFromDecisions A cert hk hq⟩

/-- The complete effective approximation conclusion with the one-variable
integer-polynomial elimination procedure as its only logical interface. -/
theorem fixed_count_effective_from_qe (E : OneVariableEliminator) (h : EliminatesOneVariable E)
    {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q) :
    let a := fixedCountApproximationFromQE E h hk hp hq
    let G := directInfimum k (Set.Iic a.directRank)
    let H := inverseInfimum k (Set.Iic a.inverseRank)
    IsAlgebraic ℤ G ∧ IsAlgebraic ℤ H ∧
    (∀ N≥a.dimension, |C N k-G|<(p:ℝ)/q ∧ |C N (N-k)-H|<(p:ℝ)/q) ∧
    |directInfimum k Set.univ-(a.values.1.1:ℝ)|<(p:ℝ)/q ∧
    |inverseInfimum k Set.univ-(a.values.1.2:ℝ)|<(p:ℝ)/q ∧
    |allDimensionInfimum k (fun N => C N k)-(a.values.2.1:ℝ)|<(p:ℝ)/q ∧
    |allDimensionInfimum k (fun N => C N (N-k))-(a.values.2.2:ℝ)|<(p:ℝ)/q := by
  let A := fixedCountDecisionsFromElimination E
  let cert := fixed_count_decisions_from_elimination_correct E h
  have alg := fixed_count_algebraic_from_elimination E h hk (effectiveDirectCutoff k q)
    (effectiveInverseCutoff k (effectiveWorkingSize k q))
  have tail := dimension_from_decision_spec hk hp hq (A.dimension k p q) (cert.dimension k p q)
  have names := fixed_count_names_spec A cert hk hq
  have slack : 1/(q:ℝ)≤(p:ℝ)/q :=
    div_le_div_of_nonneg_right (by exact_mod_cast (show 1≤p by omega)) (by positivity)
  exact ⟨alg.1,alg.2,tail,names.1.trans_le slack,names.2.1.trans_le slack,
    names.2.2.1.trans_le slack,names.2.2.2.trans_le slack⟩

end VolumePaper.FixedEnd

