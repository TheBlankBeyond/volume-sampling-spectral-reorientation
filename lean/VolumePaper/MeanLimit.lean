import VolumePaper.FrameModel
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace VolumePaper.Model

open Finset Filter
open scoped BigOperators Topology

/-- Elementary symmetric functions of a reciprocal spectrum. -/
theorem elementary_reciprocal {n k : ℕ} (hk : k ≤ n) (a : Fin n → ℝ)
    (ha : ∀ i, a i ≠ 0) :
    elementary (fun i => (a i)⁻¹) k =
      elementary a (n - k) / (∏ i, a i) := by
  classical
  unfold elementary
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_bij (fun I _ => Iᶜ) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [mem_powersetCard, subset_univ, true_and] at hI ⊢
    rw [Finset.card_compl, Fintype.card_fin, hI]
  · intro I _ J _ heq
    simpa only [compl_compl] using congrArg (fun H : Finset (Fin n) => Hᶜ) heq
  · intro J hJ
    have hj : J.card = n - k := (mem_powersetCard.mp hJ).2
    refine ⟨Jᶜ, ?_, compl_compl J⟩
    rw [mem_powersetCard]
    refine ⟨subset_univ _, ?_⟩
    rw [Finset.card_compl, Fintype.card_fin, hj, Nat.sub_sub_self hk]
  · intro I _
    rw [Finset.prod_inv_distrib, ← Finset.prod_mul_prod_compl I a]
    have h : (∏ i ∈ Iᶜ, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
    field_simp

theorem elementary_continuous {n k : ℕ} (a : ℝ → Fin n → ℝ)
    (ha : ∀ i, Continuous (fun t => a t i)) :
    Continuous (fun t => elementary (a t) k) := by
  unfold elementary
  exact continuous_finsetSum _ (fun I _ => continuous_finsetProd _ (fun i _ => ha i))

/-- With inverse spectrum `t + 1_S`, the mean residual on the matched
rank-`S.card` ray tends to `S.card * (k+1)`. -/
theorem matched_mean_limit {n k : ℕ} (hk : k < n) (S : Finset (Fin n))
    (hS : S.card = n - k) :
    Tendsto (fun t : ℝ => y (fun i => (t + if i ∈ S then 1 else 0)⁻¹) k)
      (𝓝[>] (0 : ℝ)) (𝓝 ((n - k : ℕ) * (k + 1) : ℝ)) := by
  classical
  let a (t : ℝ) (i : Fin n) : ℝ := t + if i ∈ S then 1 else 0
  have ea (j : ℕ) : elementary (a 0) j = (S.card.choose j : ℝ) := by
    unfold elementary
    have H : ((univ : Finset (Fin n)).powersetCard j).filter (fun A => A ⊆ S) =
        S.powersetCard j := by
      ext A
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      exact and_comm
    calc
      _ = ∑ _A ∈ ((univ : Finset (Fin n)).powersetCard j).filter (fun A => A ⊆ S),
          (1 : ℝ) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro A _
        by_cases Hsub : A ⊆ S
        · rw [if_pos Hsub]
          apply Finset.prod_eq_one
          intro i hi
          simp [a, Hsub hi]
        · rw [if_neg Hsub]
          obtain ⟨i,hi,hnot⟩ := Finset.not_subset.mp Hsub
          apply Finset.prod_eq_zero hi
          simp [a, hnot]
      _ = _ := by rw [H]; simp
  have eden : elementary (a 0) (n - k) = 1 := by rw [ea, ← hS, Nat.choose_self, Nat.cast_one]
  have enum : elementary (a 0) (n - (k + 1)) = (n - k : ℕ) := by
    have hpos : 1 ≤ S.card := by omega
    rw [ea, ← Nat.sub_sub, ← hS, Nat.choose_symm hpos, Nat.choose_one_right]
  have ha (j : ℕ) : Continuous (fun t => elementary (a t) j) := by
    apply elementary_continuous (k := j)
    intro i
    exact continuous_id.add continuous_const
  have limit : Tendsto (fun t : ℝ => (k + 1 : ℝ) *
    (elementary (a t) (n - (k + 1)) / elementary (a t) (n - k)))
    (𝓝[>] (0 : ℝ)) (𝓝 ((n - k : ℕ) * (k + 1) : ℝ)) := by
    have hc : ContinuousAt (fun _ : ℝ => (k + 1 : ℝ)) 0 := continuousAt_const
    have H := hc.mul
      (((ha (n - (k + 1))).continuousAt).div ((ha (n - k)).continuousAt) (by rw [eden]; norm_num))
    convert H.tendsto.mono_left nhdsWithin_le_nhds using 1
    change 𝓝 ((n - k : ℕ) * (k + 1) : ℝ) =
      𝓝 ((k + 1 : ℝ) * (elementary (a 0) (n - (k + 1)) / elementary (a 0) (n - k)))
    rw [enum, eden, div_one, mul_comm]
  refine limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp (i : Fin n) : a t i ≠ 0 := by
    have h : 0 < t := ht
    change t + (if i ∈ S then 1 else 0) ≠ 0
    split <;> linarith
  change (k + 1 : ℝ) * _ = y (fun i => (a t i)⁻¹) k
  unfold y
  rw [elementary_reciprocal (by omega : k + 1 ≤ n) _ hp,
    elementary_reciprocal (by omega : k ≤ n) _ hp]
  have hprod : (∏ i, a t i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hp i)
  rw [mul_div_assoc _ (_ / _) _, div_div_div_cancel_right₀ hprod]

end VolumePaper.Model
