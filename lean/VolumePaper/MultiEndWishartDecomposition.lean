import VolumePaper.MultiEndWishartIntervalFlux

namespace VolumePaper.MultiEnd
open Matrix Finset Real
open scoped BigOperators

noncomputable def wishartTraceTangent {r : ℕ} (w : Fin r→Fin r→ℝ) (d u : ℕ→ℝ) :=
  ∑i,∑j,if i≤j then w i j*(1+chiPathLog d u i.val j.val-log (w i j)) else 0

private theorem tangent_split {r : ℕ} (w : Fin r→Fin r→ℝ) (d u : ℕ→ℝ) :
    wishartTraceTangent w d u=
      (∑i,∑j,if i≤j then w i j*(1-log (w i j)) else 0)+
      ∑k : Fin r, (chiSuperFlux w k*(2*log (u k.val))-chiDiagonalFlux w k*(2*log (d k.val))) := by
  rw [←weighted_chi_log_flux]
  unfold wishartTraceTangent
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem wishart_tangent_decomposition {r : ℕ} (w : Fin r→Fin r→ℝ) (d u d₀ u₀ : ℕ→ℝ) :
    wishartTraceTangent w d₀ u₀-wishartTraceTangent w d u=
      ∑k : Fin r, (chiDiagonalFlux w k*(2*log (d k.val)-2*log (d₀ k.val))-
        chiSuperFlux w k*(2*log (u k.val)-2*log (u₀ k.val))) := by
  rw [tangent_split,tangent_split,add_sub_add_left_eq_sub,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem chi_flux_nonneg {r : ℕ} {w : Fin r→Fin r→ℝ} (wn : ∀i j,0≤w i j) (k : Fin r) :
    0≤chiDiagonalFlux w k ∧ 0≤chiSuperFlux w k := by
  constructor <;> apply sum_nonneg <;> intro i _ <;> apply sum_nonneg <;> intro j _
  all_goals split_ifs <;> first | exact wn _ _ | rfl

theorem last_super_flux_zero {r : ℕ} (w : Fin r→Fin r→ℝ) (k : Fin r) (last : r≤k.val+1) :
    chiSuperFlux w k=0 := by
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rw [if_neg (by omega)]

#print axioms wishart_tangent_decomposition
end VolumePaper.MultiEnd

