import VolumePaper.ExpansionMultilevel
import VolumePaper.UniversalInfimum

namespace VolumePaper.MultiEnd
open VolumePaper.Model VolumePaper.Design VolumePaper.ExpansionMultilevel

/-- Infimum over every ambient dimension with the selected count fixed. -/
noncomputable def dimensionInfimum (k : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ n, k < n ∧ z = C n k}

theorem unrestricted_C_nonneg {k n : ℕ} (hk : k<n) : 0 ≤ C n k := by
  apply le_csInf
  · exact ⟨_,fun _ => 1,fun _ => zero_lt_one,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact div_nonneg (universal_x_nonnegative hk.le v hv) (universal_y_positive hk v hv).le

theorem positive_approximation {k n : ℕ} (ε : ℝ) (hε : 0<ε) :
    ∃ v : Fin n → ℝ, (∀ i, 0<v i) ∧ rho v k < C n k+ε := by
  have nonempty : {z : ℝ | ∃ v : Fin n → ℝ, (∀ i, 0<v i) ∧ z=rho v k}.Nonempty :=
    ⟨_,fun _ => 1,fun _ => zero_lt_one,rfl⟩
  obtain ⟨_,⟨v,hv,rfl⟩,h⟩ := exists_lt_of_csInf_lt nonempty
    (show C n k<C n k+ε by linarith)
  exact ⟨v,hv,h⟩

theorem dimensionInfimum_le {k n : ℕ} (hk : k<n) : dimensionInfimum k ≤ C n k := by
  apply csInf_le (s := {z : ℝ | ∃ n, k<n ∧ z=C n k})
  · exact ⟨0,by rintro _ ⟨n,h,rfl⟩; exact unrestricted_C_nonneg h⟩
  · exact ⟨n,hk,rfl⟩

/-- An arbitrary positive tolerance is shared between the dimension choice
and the strictly positive spectrum. Neither infimum needs an optimizer. -/
theorem dimension_and_positive_approximation (k : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ n, k<n ∧ ∃ v : Fin n → ℝ, (∀ i, 0<v i) ∧
      rho v k < dimensionInfimum k + ε := by
  have nonempty : {z : ℝ | ∃ n, k<n ∧ z=C n k}.Nonempty :=
    ⟨_,k+1,by omega,rfl⟩
  obtain ⟨_,⟨n,hkn,rfl⟩,h⟩ := exists_lt_of_csInf_lt nonempty
    (show dimensionInfimum k < dimensionInfimum k+ε/2 by linarith)
  obtain ⟨v,hv,h'⟩ := positive_approximation (k:=k) (n:=n) (ε/2) (by positivity)
  exact ⟨n,hkn,v,hv,by linarith⟩

/-- From uniform unrestricted estimates, obtain actual positive spectra at
each smaller count, and the unrestricted dimension-infimum estimate. -/
theorem uniform_to_witness_and_dimension
    (h : ∃ A : ℝ, 0<A ∧ ∃ d₀ : ℕ, ∀ d≥d₀, ∀ q≥d,
      C (d+q) q ≤ A / Real.sqrt d ∧ C (d+q) d ≤ A / Real.sqrt d) :
    (∃ A : ℝ, 0<A ∧ ∃ d₀ : ℕ, ∀ d≥d₀, ∃ n k, k<n ∧ min k (n-k)=d ∧
      ∃ v : Fin n → ℝ, (∀ i, 0<v i) ∧ rho v k ≤ A / Real.sqrt d) ∧
    (∃ A : ℝ, 0<A ∧ ∃ k₀ : ℕ, ∀ k≥k₀, dimensionInfimum k ≤ A / Real.sqrt k) := by
  obtain ⟨A,hA,d₀,H⟩ := h
  constructor
  · refine ⟨A+1,by positivity,max 1 d₀,?_⟩
    intro d hd
    have hdpos : 0<d := by omega
    have hp : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hdpos)
    obtain ⟨v,hv,hv'⟩ := positive_approximation (k:=d) (n:=d+d) (1/Real.sqrt d) (by positivity)
    exact ⟨d+d,d,by omega,by omega,v,hv,by
      rw [add_div]
      exact hv'.le.trans (add_le_add (H d (by omega) d le_rfl).2 le_rfl)⟩
  · refine ⟨A,hA,max 1 d₀,?_⟩
    intro k hk
    exact (dimensionInfimum_le (by omega : k<k+k)).trans (H k (by omega) k le_rfl).2

/-- The final assertion of the order corollary is equivalent to choosing
one actual positive spectrum in some dimension at every sufficiently large
selected count, with a common selected-count normalization. -/
theorem dimension_growth_iff_positive_witness :
    (∃ A : ℝ, 0<A ∧ ∃ k₀ : ℕ, ∀ k≥k₀, dimensionInfimum k ≤ A / Real.sqrt k) ↔
    (∃ A : ℝ, 0<A ∧ ∃ k₀ : ℕ, ∀ k≥k₀, ∃ n, k<n ∧ ∃ v : Fin n → ℝ,
      (∀ i, 0<v i) ∧ rho v k ≤ A / Real.sqrt k) := by
  constructor
  · rintro ⟨A,hA,k₀,H⟩
    refine ⟨A+1,by positivity,max 1 k₀,?_⟩
    intro k hk
    have hkpos : 0<k := by omega
    have hp : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hkpos)
    obtain ⟨n,hkn,v,hv,hv'⟩ := dimension_and_positive_approximation k
      (ε:=1/Real.sqrt k) (by positivity)
    refine ⟨n,hkn,v,hv,?_⟩
    rw [add_div]
    exact hv'.le.trans (add_le_add (H k (by omega)) le_rfl)
  · rintro ⟨A,hA,k₀,H⟩
    refine ⟨A,hA,k₀,?_⟩
    intro k hk
    obtain ⟨n,hkn,v,hv,hv'⟩ := H k hk
    exact (dimensionInfimum_le hkn).trans ((universal_C_le_rho hkn v hv).trans hv')

#print axioms dimension_and_positive_approximation
#print axioms uniform_to_witness_and_dimension
#print axioms dimension_growth_iff_positive_witness

end VolumePaper.MultiEnd
