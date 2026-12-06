import VolumePaper.MultiEndAnalyticReduction
import VolumePaper.MultiEndQualitativeFloor

namespace VolumePaper.MultiEnd
open VolumePaper.Model VolumePaper.Design

/-- Full Theorem 8.4 follows from any positive weighted lower limit. -/
theorem converse_of_weighted_lower {δ : ℝ} (hδ : 0<δ) (weighted : WeightedLower δ) :
    ∀A : ℝ,0<A → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃b₀ : ℕ,∀{n k : ℕ},k<n → b₀≤min k (n-k) →
      ∀v : Fin n → ℝ,(∀i,0<v i) → Real.sqrt (min k (n-k):ℕ)*rho v k≤A →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ) := by
  obtain ⟨D,hD,floor⟩ := weighted_lower_controls_floor hδ weighted
  exact converse_of_qualitative_floor_and_mass hD floor (weighted_lower_controls_mass hδ weighted)

/-- All five clauses of Corollary 8.6 follow from the same single weighted lower limit. -/
theorem five_clauses_of_weighted_lower {δ : ℝ} (hδ : 0<δ) (weighted : WeightedLower δ) :
    let P₁ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,B (d+d) d≤A*(d:ℝ)*Real.sqrt d
    let P₂ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,beta d≤A*Real.sqrt d
    let P₃ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,∀q≥d,
      C (d+q) q≤A/Real.sqrt d ∧ C (d+q) d≤A/Real.sqrt d
    let P₄ := ∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d
    let P₅ := ∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k
    (P₁↔P₂) ∧ (P₂↔P₃) ∧ (P₃↔P₄) ∧ (P₄↔P₅) := by
  obtain ⟨D,hD,floor⟩ := weighted_lower_controls_floor hδ weighted
  exact five_clause_implications_constant hD floor (converse_of_weighted_lower hδ weighted)

#print axioms converse_of_weighted_lower
#print axioms five_clauses_of_weighted_lower
end VolumePaper.MultiEnd
