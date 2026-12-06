import VolumePaper.FixedEndInverseWalshSpace
import VolumePaper.FixedEndInverseWalshWeights

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Finite-label weighted prefix comparison for an arbitrary fixed order E. -/
theorem finite_weighted_character_bound {N : ℕ} (hN : 0<N) {A : Type*}
    (E : Fin N ≃ A) (χ : A → ℝ) (w : Fin N → ℝ) (hw : ∀ i,0≤w i) (hd : Antitone w)
    (C f : ℝ) (hb : ∀ j : ℕ,-C-f*(j:ℝ)≤characterPrefix E χ j) :
    -C*w ⟨0,hN⟩-f*(∑ i,w i)≤∑ i,w i*χ (E i) := by
  let W (j : ℕ) := if h : j<N then w ⟨j,h⟩ else 0
  let u (j : ℕ) := if h : j<N then χ (E ⟨j,h⟩) else 0
  have dec j (hj : j<N) : W (j+1)≤W j := by
    dsimp only [W]
    rw [dif_pos hj]
    split_ifs with q
    · apply hd
      exact Nat.le_succ j
    · exact hw _
  have pref j (hj : j≤N) : -C-f*(j:ℝ)≤∑ i∈range j,u i := by
    have filter : range j=(range N).filter (· <j) := by ext i; simp; omega
    rw [filter,sum_filter,← Fin.sum_univ_eq_sum_range]
    simpa [characterPrefix,u] using hb j
  have H := inverse_weighted_prefix_lower N W u C f dec (by simp [W]) pref
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range] at H
  simpa [W,u,hN] using H

end
end VolumePaper.FixedEnd

