import VolumePaper.PairSharp
import VolumePaper.PairSharpRigidity
import VolumePaper.BoundaryAttainment

namespace VolumePaper.PairSharp
open VolumePaper.Model Matrix Finset
noncomputable section

/-- An actual maximizing physical frame, including the comparison to each
prescribed pair. -/
theorem maximizing_frame {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∃ U : RMat n 2, Parseval U ∧
      ∀ i j, i ≠ j → ridgeMaximum n 2 t ≤ rowCost U i j t := by
  classical
  let e := Fin.castLEEmb hn
  have hk : (n-2)+2=n := by omega
  obtain ⟨O,hO,h⟩ := matched_numerator_attained e hk ht
  rw [matched_numerator e hk ht] at h
  refine ⟨O.submatrix id e,compressed_orthogonal_parseval e O hO,?_⟩
  intro i j hij
  let J : Finset (Fin n) := {i,j}
  have hj : J.card=2 := by simp [J,hij]
  have hI : Jᶜ.card=n-2 := by rw [card_compl,Fintype.card_fin,hj]
  let K := orientation (matchedSpectrum e t) O
  have fin : {r | ∃ I : Finset (Fin n), I.card=n-2 ∧ r=residual K I}.Finite :=
    (Set.finite_range (fun I : Finset (Fin n) => residual K I)).subset
      (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
  have le : ridgeMaximum n 2 t ≤ residual K Jᶜ := by
    rw [h]; exact csInf_le fin.bddBelow ⟨Jᶜ,hI,rfl⟩
  simpa only [K,matched_residual e O hO ht,compl_compl,J,ridge_pair _ i j hij] using le

theorem optimal_invariants {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (U : RMat n 2) (hU : Parseval U)
    (h : ∀ i j, i ≠ j → F n t ≤ rowCost U i j t) :
    (∀ i, VolumePlanar.lev (U · 0) (U · 1) i=2/n) ∧
    (∀ i j, VolumePlanar.minor (U · 0) (U · 1) i j=0 ∨
      VolumePlanar.minor (U · 0) (U · 1) i j=3/(n:ℝ)^2) ∧
    (∀ i, 3*(univ.filter (fun j => VolumePlanar.minor (U · 0) (U · 1) i j=0)).card=n) ∧
    3 ∣ n :=
  VolumePlanar.pair_equality_invariants (by omega) (U · 0) (U · 1)
    (by simpa using gram_entries hU 0 0) (by simpa using gram_entries hU 1 1)
    (by simpa using gram_entries hU 0 1) t ht h

theorem maximum_eq_iff_three_dvd {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    ridgeMaximum n 2 t = F n t ↔ 3 ∣ n := by
  constructor
  · intro he
    obtain ⟨U,hU,hm⟩ := maximizing_frame hn ht
    rw [he] at hm
    exact (optimal_invariants hn ht U hU hm).2.2.2
  · rintro ⟨q,rfl⟩
    exact exact_multiple_three q (by omega) ht

theorem omission_eq_iff_three_dvd {n : ℕ} (hn : 2 ≤ n) (e : Fin 2 ↪ Fin n)
    {t : ℝ} (ht : 0 < t) : x (matchedSpectrum e t) (n-2) = F n t ↔ 3 ∣ n := by
  rw [matched_numerator e (by omega) ht, maximum_eq_iff_three_dvd hn ht]

end
end VolumePaper.PairSharp
