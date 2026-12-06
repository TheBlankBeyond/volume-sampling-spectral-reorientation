import VolumePaper.MultiEndConverseScale
import VolumePaper.MultiEndWeighted

namespace VolumePaper.MultiEnd
open VolumePaper.Model VolumePaper.Design

/-- Theorem 8.4 follows directly from two clauses of Theorem 8.3.
The second coefficient can be any strictly positive real lower bound. -/
theorem converse_of_positive_lower_scale {δ : ℝ} (hδ : 0<δ) (weighted : WeightedLower δ)
    (floor : ∀{n j : ℕ},0<j → j<n → ∀z : Fin n → ℝ,(∀i,0<z i) →
      1/(2000*Real.sqrt (min j (n-j):ℕ)) ≤ rho z j) :
    ∀A : ℝ,0<A → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃b₀ : ℕ,∀{n k : ℕ},k<n → b₀≤min k (n-k) →
      ∀v : Fin n → ℝ,(∀i,0<v i) → Real.sqrt (min k (n-k):ℕ)*rho v k≤A →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ) :=
  multilevel_converse_of_floor_and_mass floor (weighted_lower_controls_mass hδ weighted)

/-- Corollary 8.6, with all five unrestricted clauses, from exactly two of
the lower-scale clauses. Every deterministic and asymptotic transfer between
positive spectra, physical bases, all ranks and both count orders is proved. -/
theorem five_clauses_of_positive_lower_scale {δ : ℝ} (hδ : 0<δ) (weighted : WeightedLower δ)
    (floor : ∀{n j : ℕ},0<j → j<n → ∀z : Fin n → ℝ,(∀i,0<z i) →
      1/(2000*Real.sqrt (min j (n-j):ℕ)) ≤ rho z j) :
    let P₁ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,B (d+d) d≤A*(d:ℝ)*Real.sqrt d
    let P₂ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,beta d≤A*Real.sqrt d
    let P₃ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,∀q≥d,
      C (d+q) q≤A/Real.sqrt d ∧ C (d+q) d≤A/Real.sqrt d
    let P₄ := ∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d
    let P₅ := ∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k
    (P₁↔P₂) ∧ (P₂↔P₃) ∧ (P₃↔P₄) ∧ (P₄↔P₅) :=
  five_clause_implications floor (converse_of_positive_lower_scale hδ weighted floor)

#print axioms converse_of_positive_lower_scale
#print axioms five_clauses_of_positive_lower_scale
end VolumePaper.MultiEnd
