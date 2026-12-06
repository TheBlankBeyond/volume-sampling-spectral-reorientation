import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace VolumePaper.Design
open Finset

/-- Reciprocal-gap inequality for one lower-barrier step. -/
theorem reciprocal_gap {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (he : ∀ i, y i - x i = δ * (x i * y i))
    (hpot : δ * ∑ i, x i ≤ 1) :
    let Δ := (∑ i, y i) - ∑ i, x i
    0 < Δ ∧ 1 / δ - (∑ i, x i) ≤ (∑ i, y i ^ 2) / Δ - ∑ i, y i := by
  let s := ∑ i, x i * y i
  let T := ∑ i, x i * y i ^ 2
  let S := ∑ i, x i
  let R := ∑ i, y i
  let W := ∑ i, y i ^ 2
  have hs : 0 < s := sum_pos (fun i _ => mul_pos (hx i) (hy i)) univ_nonempty
  have hT : 0 ≤ T := sum_nonneg fun i _ => mul_nonneg (hx i).le (sq_nonneg _)
  have hd : R - S = δ*s := by
    dsimp [R,S,s]
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => he i
  have hw : W = s + δ*T := by
    dsimp [W,s,T]
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    linear_combination y i * he i
  have hc : s^2 ≤ S*T := by
    dsimp [s,S,T]
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (fun i _ => (hx i).le) (fun i _ => mul_nonneg (hx i).le (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
  have hD : δ*s^2 ≤ T := by
    have H := mul_le_mul_of_nonneg_left hc hδ.le
    have K := mul_le_mul_of_nonneg_right hpot hT
    change δ*S*T ≤ 1*T at K
    nlinarith only [H,K]
  have hE : δ*s ≤ T/s := (le_div_iff₀ hs).2 (by nlinarith only [hD])
  change 0 < R-S ∧ 1/δ - S ≤ W/(R-S)-R
  refine ⟨by rw [hd]; exact mul_pos hδ hs, ?_⟩
  have qeq : W/(R-S) = 1/δ + T/s := by
    rw [hw,hd]
    field_simp [hδ.ne',hs.ne']
  rw [qeq]
  linarith only [hd,hE]

end VolumePaper.Design
