import VolumePaper.MultiEndInverse
import Mathlib.Order.Interval.Finset.Fin

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Exact Euclidean populations of the physical active sites, with integer
floor and ceiling bounds and a bijection onto the unpadded active labels. -/
theorem balanced_populations {N K : ℕ} (hN : 0<N) (hK : N≤K) :
    ∃ q : Fin N → ℕ, Nonempty ((Σ i, Fin (q i)) ≃ Fin K) ∧
      (∀ i, 0 < q i) ∧ ∀ i, K/N ≤ q i ∧ q i ≤ (K+N-1)/N := by
  classical
  let r : Fin N := ⟨K%N, Nat.mod_lt _ hN⟩
  let q (i : Fin N) := K/N + if i < r then 1 else 0
  have hd := Nat.mod_add_div K N
  have hpos : 0 < K/N := Nat.div_pos hK hN
  have count : ({i : Fin N | i < r} : Finset (Fin N)).card = K%N := by
    rw [show ({i : Fin N | i < r} : Finset (Fin N)) = Iio r by ext i; simp]
    simp [r]
  have total : ∑ i, q i = K := by
    rw [show (∑ i, q i) = (∑ _ : Fin N, K/N) + ∑ i : Fin N, if i<r then 1 else 0
      from sum_add_distrib]
    rw [sum_ite, sum_const_zero, add_zero]
    simp only [sum_const, nsmul_eq_mul, card_univ,Fintype.card_fin,mul_one,count]
    exact (Nat.add_comm _ _).trans hd
  refine ⟨q,⟨Fintype.equivOfCardEq (by simpa [Fintype.card_sigma] using total)⟩,?_ ,?_⟩
  · intro i
    exact hpos.trans_le (Nat.le_add_right _ _)
  · intro i
    refine ⟨Nat.le_add_right _ _,?_⟩
    apply (Nat.le_div_iff_mul_le hN).mpr
    unfold q
    split_ifs with h
    · have hr : 0<K%N := Nat.zero_lt_of_lt (show i.val<K%N from h)
      rw [Nat.add_mul, one_mul, Nat.mul_comm (K/N) N]
      omega
    · rw [add_zero, Nat.mul_comm (K/N) N]
      omega

#print axioms balanced_populations
end VolumePaper.MultiEnd
