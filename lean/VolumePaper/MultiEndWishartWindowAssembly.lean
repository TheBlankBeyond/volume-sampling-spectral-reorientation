import VolumePaper.MultiEndWishartDecomposition

namespace VolumePaper.MultiEnd
open Finset Real
open scoped BigOperators

variable {β : Type*} [Fintype β] [DecidableEq β]

/-- A disjoint assignment of start rows makes the entropy tangent
additive. No regularity condition on the individual trial profiles is
needed. -/
theorem disjoint_window_tangent {r : ℕ} (b : Fin r→β) (w : β→Fin r→Fin r→ℝ)
    (only : ∀c i j,c≠b i→w c i j=0) (d u : ℕ→ℝ) :
    wishartTraceTangent (fun i j=>w (b i) i j) d u=∑c,wishartTraceTangent (w c) d u := by
  unfold wishartTraceTangent
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (b i)]
  · intro c _ ne
    rw [only c i j ne]
    simp
  · simp

/-- At each coordinate, the two log-radius coefficients only involve
interval profiles whose intervals cross that coordinate. -/
theorem disjoint_window_flux {r : ℕ} (b : Fin r→β) (w : β→Fin r→Fin r→ℝ)
    (k : Fin r) (c : β) (crossing : ∀i j,i≤k→k≤j→w (b i) i j=w c i j) :
    chiDiagonalFlux (fun i j=>w (b i) i j) k=chiDiagonalFlux (w c) k ∧
      chiSuperFlux (fun i j=>w (b i) i j) k=chiSuperFlux (w c) k := by
  constructor <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _
  · split_ifs with a
    · exact crossing i j a.1 a.2
    · rfl
  · split_ifs with a
    · exact crossing i j a.1 a.2.le
    · rfl

#print axioms disjoint_window_tangent
end VolumePaper.MultiEnd

