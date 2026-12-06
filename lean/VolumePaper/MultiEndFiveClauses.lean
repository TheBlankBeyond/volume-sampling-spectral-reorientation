import VolumePaper.MultiEndRankTransfer

namespace VolumePaper.MultiEnd
open VolumePaper.Model VolumePaper.Design VolumePaper.ExpansionMultilevel
open scoped BigOperators

/-- Exact five-clause synthesis of Corollary 8.6 downstream of the finite
floor in Theorem 8.3 and the uniformly quantified Theorem 8.4. -/
theorem five_clause_implications_constant {D : ℝ} (hD : 0<D)
    (floor : ∀ {n k : ℕ},0<k → k<n → ∀v : Fin n → ℝ,(∀i,0<v i) →
      1/(D*Real.sqrt (min k (n-k):ℕ)) ≤ rho v k)
    (converse : ∀a : ℝ,0<a → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ b₀ : ℕ,
      ∀{n k : ℕ},k<n → b₀≤min k (n-k) → ∀v : Fin n → ℝ,(∀i,0<v i) →
      Real.sqrt (min k (n-k):ℕ)*rho v k≤a →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ)) :
    let P₁ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,B (d+d) d≤A*(d:ℝ)*Real.sqrt d
    let P₂ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,beta d≤A*Real.sqrt d
    let P₃ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,∀q≥d,
      C (d+q) q≤A/Real.sqrt d ∧ C (d+q) d≤A/Real.sqrt d
    let P₄ := ∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d
    let P₅ := ∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k
    (P₁↔P₂) ∧ (P₂↔P₃) ∧ (P₃↔P₄) ∧ (P₄↔P₅) := by
  dsimp only
  let back := positive_witness_reverse_constant hD floor converse
  refine ⟨balanced_iff_design,⟨design_growth_implies_unrestricted,fun h =>
    back (Or.inl (uniform_to_witness_and_dimension h).1)⟩,⟨fun h =>
    (uniform_to_witness_and_dimension h).1,fun h => design_growth_implies_unrestricted (back (Or.inl h))⟩,?_⟩
  exact ⟨fun h => (uniform_to_witness_and_dimension (design_growth_implies_unrestricted
      (back (Or.inl h)))).2,fun h => (uniform_to_witness_and_dimension
      (design_growth_implies_unrestricted (back (Or.inr h)))).1⟩

theorem five_clause_implications
    (floor : ∀ {n k : ℕ},0<k → k<n → ∀v : Fin n → ℝ,(∀i,0<v i) →
      1/(2000*Real.sqrt (min k (n-k):ℕ)) ≤ rho v k)
    (converse : ∀a : ℝ,0<a → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ b₀ : ℕ,
      ∀{n k : ℕ},k<n → b₀≤min k (n-k) → ∀v : Fin n → ℝ,(∀i,0<v i) →
      Real.sqrt (min k (n-k):ℕ)*rho v k≤a →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ)) :
    let P₁ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,B (d+d) d≤A*(d:ℝ)*Real.sqrt d
    let P₂ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,beta d≤A*Real.sqrt d
    let P₃ := ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,∀q≥d,
      C (d+q) q≤A/Real.sqrt d ∧ C (d+q) d≤A/Real.sqrt d
    let P₄ := ∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d
    let P₅ := ∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k
    (P₁↔P₂) ∧ (P₂↔P₃) ∧ (P₃↔P₄) ∧ (P₄↔P₅) :=
  five_clause_implications_constant (by norm_num : (0:ℝ)<2000) floor converse

#print axioms five_clause_implications
end VolumePaper.MultiEnd
