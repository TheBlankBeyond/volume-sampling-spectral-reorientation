import VolumePaper.MultiEndPhysicalFloor

namespace VolumePaper.MultiEnd
open VolumePaper.Model VolumePaper.Design

/-- Theorem 8.4 on every prescribed positive spectrum, from the Gaussian physical comparisons. -/
theorem physical_multilevel_converse :
    ∀A : ℝ,0<A → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃b₀ : ℕ,∀{n k : ℕ},k<n → b₀≤min k (n-k) →
      ∀v : Fin n → ℝ,(∀i,0<v i) → Real.sqrt (min k (n-k):ℕ)*rho v k≤A →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ) := by
  obtain ⟨D,hD,floor⟩ := physical_small_count_floor
  exact converse_of_qualitative_floor_and_mass hD floor physical_tail_mass

/-- Corollary 8.6. All five physical and design clauses are equivalent. -/
theorem physical_five_clause_equivalence :
    let P₁ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,B (d+d) d≤A*(d:ℝ)*Real.sqrt d
    let P₂ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,beta d≤A*Real.sqrt d
    let P₃ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,∀q≥d,
      C (d+q) q≤A/Real.sqrt d ∧ C (d+q) d≤A/Real.sqrt d
    let P₄ := ∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d
    let P₅ := ∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k
    (P₁↔P₂) ∧ (P₂↔P₃) ∧ (P₃↔P₄) ∧ (P₄↔P₅) := by
  obtain ⟨D,hD,floor⟩ := physical_small_count_floor
  exact five_clause_implications_constant hD floor physical_multilevel_converse

#print axioms physical_multilevel_converse
#print axioms physical_five_clause_equivalence
end VolumePaper.MultiEnd
