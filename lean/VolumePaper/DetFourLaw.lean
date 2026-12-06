import VolumePaper.DetFourTheorem

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

/-- Probability of an unordered set of physical row labels. This also defines
the mass of events of the wrong cardinality, and singular bases have mass zero. -/
def probability {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) : ℝ :=
  if J.card=d then mass U J ^ 2 / normalizer U else 0

theorem probability_nonneg {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) : 0 ≤ probability U J := by
  unfold probability
  split_ifs
  · exact div_nonneg (sq_nonneg _) (normalizer_pos _ hU).le
  · rfl

theorem sum_probability {n d : ℕ} (U : RMat n d) (hU : Parseval U) :
    ∑ J : Finset (Fin n), probability U J = 1 := by
  simp only [probability,← sum_filter,← sum_div]
  exact div_self (normalizer_pos U hU).ne'

theorem probability_pos_iff {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) :
    0 < probability U J ↔ J.card=d ∧ (gram U J).det ≠ 0 := by
  by_cases hj : J.card=d
  · simp [probability,hj,div_pos_iff_of_pos_right (normalizer_pos U hU),sq_pos_iff,mass]
  · simp [probability,hj]

/-- Any chosen enumeration of a label set yields the same probability.
The physical squared determinant in mass gives the fourth power here. -/
theorem probability_det_fourth {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) (e : J ≃ Fin d) :
    probability U J = ((rows U J).submatrix id e).det^4 / normalizer U := by
  have hj : J.card=d := by simpa using Fintype.card_congr e
  simp only [probability,hj,if_true,mass_square U J e]
  ring

abbrev SelectedLabels (n d : ℕ) := {J : Finset (Fin n) // J.card=d}

/-- A square indexing always exists for each selected set. -/
def selectedIndex {n d : ℕ} (J : SelectedLabels n d) : J.val ≃ Fin d :=
  Fintype.equivOfCardEq (by simp [J.property])

/-- The normalizing denominator is the sum of fourth powers over all
label subsets of the prescribed size, for arbitrary independent choices
of the square column indexing on every selected set. -/
theorem normalizer_det_fourth {n d : ℕ} (U : RMat n d)
    (e : ∀ J : SelectedLabels n d, J.val ≃ Fin d) :
    normalizer U = ∑ J : SelectedLabels n d, ((rows U J.val).submatrix id (e J)).det^4 := by
  unfold normalizer
  rw [sum_subtype (p:=fun J : Finset (Fin n) => J.card=d) _ (by simp)]
  apply sum_congr rfl
  intro J _
  rw [mass_square _ _ (e J)]
  ring

/-- The quotient in the manuscript, written entirely in physical square
row determinants and squared inverse Frobenius norms. -/
theorem samplingMean_physical {n d : ℕ} (U : RMat n d)
    (e : ∀ J : SelectedLabels n d, J.val ≃ Fin d) :
    samplingMean U =
      (∑ J : SelectedLabels n d, ((rows U J.val).submatrix id (e J)).det^4 *
        ∑ i : J.val, ∑ j : J.val, (((rows U J.val).submatrix id (e J))⁻¹ i j)^2) /
      (∑ J : SelectedLabels n d, ((rows U J.val).submatrix id (e J)).det^4) := by
  rw [samplingMean,normalizer_det_fourth U e]
  congr 1
  rw [sum_subtype (p:=fun J : Finset (Fin n) => J.card=d) _ (by simp)]
  apply sum_congr rfl
  intro J _
  rw [mass_square _ _ (e J),inverse_gram_eq_frobenius_sq _ _ (e J)]
  ring

/-- The loss used by the theorem is the expectation under this normalized law. -/
theorem samplingMean_expectation {n d : ℕ} (U : RMat n d) :
    samplingMean U = ∑ J : Finset (Fin n), probability U J * (gram U J)⁻¹.trace := by
  simp only [samplingMean,probability,ite_mul,zero_mul,← sum_filter,div_mul_eq_mul_div,←sum_div]

/-- At least one positively sampled physical basis realizes the deterministic
minimum, including when several distinct label sets have the same loss. -/
theorem exists_basis_le_mean {n d : ℕ} (U : RMat n d) (hU : Parseval U) :
    ∃ J : Finset (Fin n), 0 < probability U J ∧
      (gram U J)⁻¹.trace = basisCost U ∧ (gram U J)⁻¹.trace ≤ samplingMean U := by
  let S : Set ℝ := {r | ∃ J : Finset (Fin n), J.card=d ∧ (gram U J).det≠0 ∧ r=(gram U J)⁻¹.trace}
  have hf : S.Finite := (Set.finite_range (fun J : Finset (Fin n) => (gram U J)⁻¹.trace)).subset
    (by rintro _ ⟨J,_,_,rfl⟩; exact ⟨J,rfl⟩)
  obtain ⟨J,hJ,hp⟩ := ProjectorLimit.parseval_hasBasis U hU
  have hne : S.Nonempty := ⟨_,J,hJ,hp,rfl⟩
  obtain ⟨T,hT,hpT,he⟩ := hne.csInf_mem hf
  change basisCost U = (gram U T)⁻¹.trace at he
  exact ⟨T,(probability_pos_iff U hU T).mpr ⟨hT,hpT⟩,he.symm,
    he.symm.le.trans (basisCost_le_samplingMean U hU)⟩

/-- The physical quotient satisfies the stated bound in every independent
enumeration of the selected square matrices. -/
theorem det4_physical {n d k : ℕ} (hn : n=d+k) (hd : 0<d) (hk : 1≤k)
    (U : RMat n d) (hU : Parseval U) (e : ∀ J : SelectedLabels n d, J.val ≃ Fin d) :
    (∑ J : SelectedLabels n d, ((rows U J.val).submatrix id (e J)).det^4 *
        ∑ i : J.val, ∑ j : J.val, (((rows U J.val).submatrix id (e J))⁻¹ i j)^2) /
      (∑ J : SelectedLabels n d, ((rows U J.val).submatrix id (e J)).det^4) ≤
        (d:ℝ)/3*((k:ℝ)+splitRank d k)*(1+2/(splitRank d k:ℝ)) := by
  rw [←samplingMean_physical U e]
  exact det4 hn hd hk U hU

/-- The single empty basis is the entire law at rank zero, with determinant
one and inverse trace zero. All frames of that rank have basis cost zero. -/
theorem zero_rank {n : ℕ} (U : RMat n 0) :
    normalizer U = 1 ∧ (∀ J, probability U J = if J=∅ then 1 else 0) ∧
    samplingMean U = 0 ∧ basisCost U = 0 := by
  have hL : univ.filter (fun J : Finset (Fin n) => J.card=0) = {∅} := by ext; simp
  have hN : normalizer U = 1 := by rw [normalizer,hL]; simp [mass]
  refine ⟨hN,fun J => ?_,?_,?_⟩
  · by_cases h : J=∅
    · subst J; simp [probability,hN,mass]
    · simp [probability,h]
  · rw [samplingMean,hL,hN]; simp
  · have hset : {r | ∃ J : Finset (Fin n), J.card=0 ∧ (gram U J).det ≠ 0 ∧ r=(gram U J)⁻¹.trace}
        = ({0} : Set ℝ) := by
      ext r
      simp
    unfold basisCost
    rw [hset,csInf_singleton]

#print axioms sum_probability
#print axioms exists_basis_le_mean
#print axioms samplingMean_physical
#print axioms det4_physical
#print axioms zero_rank
end
end VolumePaper.DetFour

