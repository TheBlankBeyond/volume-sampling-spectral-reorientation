import VolumePaper.PairSharpConverse
import VolumePaper.PairSharpPadding

namespace VolumePaper.PairSharp
open VolumePaper.Model Finset
noncomputable section

/-- The equality classification directly on the manuscript's physical
rotation of the omitted-pair spectrum. -/
theorem omission_orientation_classified {n : ℕ} (hn : 4≤n) (e : Fin 2 ↪ Fin n)
    (O : Square n) (hO : Orthogonal O) {t : ℝ} (ht : 0<t) :
    (∀ I : Finset (Fin n), I.card=n-2 →
      F n t ≤ residual (orientation (matchedSpectrum e t) O) I) ↔
      TriangularRows (O.submatrix id e) := by
  constructor
  · intro h
    apply classified_rows (by omega) ht _ (compressed_orthogonal_parseval e O hO)
    intro i j hij
    let J : Finset (Fin n) := {i,j}
    have hj : J.card=2 := by simp [J,hij]
    have hi : Jᶜ.card=n-2 := by rw [card_compl,Fintype.card_fin,hj]
    simpa only [matched_residual e O hO ht,compl_compl,J,ridge_pair _ i j hij] using h Jᶜ hi
  · intro h I hi
    have hj : Iᶜ.card=2 := by rw [card_compl,Fintype.card_fin,hi]; omega
    obtain ⟨i,j,hij,hJ⟩ := card_eq_two.mp hj
    rw [matched_residual e O hO ht,hJ,ridge_pair _ i j hij]
    exact triangular_guarantee (by omega) ht _ h i j

end
end VolumePaper.PairSharp
