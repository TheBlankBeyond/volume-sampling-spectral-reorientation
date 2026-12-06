import VolumePaper.UniversalSingleton
import Mathlib.Topology.Algebra.Order.Field

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
open scoped BigOperators Topology
noncomputable section

/-- On the interior, head chart coordinates are reciprocal eigenvalues while
tail coordinates are the eigenvalues themselves. -/
def chartSpectrum {n : ℕ} (H : Finset (Fin n)) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ H then (w i)⁻¹ else w i

def chartMonomial {n : ℕ} (H B : Finset (Fin n)) (w : Fin n → ℝ) : ℝ :=
  ∏ i, if i ∈ H then (if i ∈ B then 1 else w i) else (if i ∈ B then w i else 1)

def chartCoefficient {n : ℕ} (H : Finset (Fin n)) (w : Fin n → ℝ) (j : ℕ) : ℝ :=
  ∑ B ∈ (univ : Finset (Fin n)).powersetCard j, chartMonomial H B w

theorem chart_coefficient_physical {n : ℕ} (H : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i ∈ H, w i ≠ 0) (j : ℕ) :
    chartCoefficient H w j = (∏ i ∈ H, w i) * elementary (chartSpectrum H w) j := by
  unfold chartCoefficient elementary
  rw [mul_sum]
  apply sum_congr rfl
  intro B _
  rw [← prod_ite_mem_eq H w, ← prod_ite_mem_eq B (chartSpectrum H w), ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hh : i ∈ H <;> by_cases hb : i ∈ B <;> simp [hh,hb,chartSpectrum,hw]

theorem chart_coefficient_continuous {n : ℕ} (H : Finset (Fin n)) (j : ℕ) :
    Continuous (fun w : Fin n → ℝ => chartCoefficient H w j) := by
  unfold chartCoefficient chartMonomial
  apply continuous_finsetSum
  intro B _
  apply continuous_finsetProd
  intro i _
  by_cases h : i ∈ H <;> by_cases t : i ∈ B <;> simp [h,t] <;> fun_prop

theorem chart_denominators {n : ℕ} (H : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) {p : Fin n} (hp : p ∉ H) (hp' : w p = 1) :
    1 ≤ chartCoefficient H w H.card ∧ 1 ≤ chartCoefficient H w (H.card+1) := by
  have hnon (B : Finset (Fin n)) : 0 ≤ chartMonomial H B w := by
    apply prod_nonneg
    intro i _
    split <;> split <;> first | exact hw i | norm_num
  have hle (B : Finset (Fin n)) (j : ℕ) (hB : B.card = j) :
      chartMonomial H B w ≤ chartCoefficient H w j :=
    single_le_sum (fun A _ => hnon A) (mem_powersetCard.mpr ⟨subset_univ _,hB⟩)
  have h0 : chartMonomial H H w = 1 := by
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ H <;> simp [hi]
  have h1 : chartMonomial H (insert p H) w = 1 := by
    apply prod_eq_one
    intro i _
    by_cases hi : i ∈ H
    · simp [hi]
    · by_cases hip : i=p <;> simp [hi,hip,hp']
  exact ⟨h0 ▸ hle H H.card rfl,h1 ▸ hle (insert p H) _ (card_insert_of_notMem hp)⟩

def chartMean {n : ℕ} (H : Finset (Fin n)) (w : Fin n → ℝ) : ℝ :=
  ((H.card:ℝ)+1) * chartCoefficient H w (H.card+1) / chartCoefficient H w H.card

/-- Both the strictly positive continuous extension of the volume mean at
all mixed faces and its equality with the positive-spectrum physical mean. -/
theorem chart_mean_extension {n : ℕ} (H : Finset (Fin n)) (p : Fin n) (hp : p ∉ H) :
    (∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → w p = 1 →
      ContinuousAt (chartMean H) w ∧ 0 < chartMean H w) ∧
    (∀ w : Fin n → ℝ, (∀ i ∈ H, w i ≠ 0) →
      chartMean H w = y (chartSpectrum H w) H.card) := by
  constructor
  · intro w hw hp'
    have ⟨hd,hn⟩ := chart_denominators H w hw hp hp'
    have hd' : 0 < chartCoefficient H w H.card := by linarith
    have hn' : 0 < chartCoefficient H w (H.card+1) := by linarith
    constructor
    · exact (continuousAt_const.mul (chart_coefficient_continuous H _).continuousAt).div
        (chart_coefficient_continuous H _).continuousAt hd'.ne'
    · exact div_pos (mul_pos (by positivity) hn') hd'
  · intro w hw
    rw [chartMean,y,chart_coefficient_physical H w hw,chart_coefficient_physical H w hw]
    have hn : (∏ i ∈ H, w i) ≠ 0 := prod_ne_zero_iff.mpr hw
    rw [← mul_assoc,mul_comm ((H.card:ℝ)+1) _,mul_assoc,mul_div_mul_left _ _ hn]

/-- Coordinatewise error when clipping adjacent inverse eigenvalue ratios
from below at δ. Each head reciprocal and tail entry is such a product. -/
theorem clipped_coordinate {ι : Type*} (I : Finset ι) (z : ι → ℝ)
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ (∏ i ∈ I, max δ (z i))-(∏ i ∈ I, z i) ∧
    (∏ i ∈ I, max δ (z i))-(∏ i ∈ I, z i) ≤ δ := by
  classical
  constructor
  · exact sub_nonneg.mpr (prod_le_prod (fun i h => (hz i h).1) (fun _ _ => le_max_right _ _))
  by_cases h : ∀ i ∈ I, δ ≤ z i
  · have he : (∏ i ∈ I, max δ (z i)) = ∏ i ∈ I, z i := prod_congr rfl
      (fun i hi => max_eq_right (h i hi))
    simpa [he] using hδ
  push Not at h
  obtain ⟨i,hi,hil⟩ := h
  have he := prod_erase_mul I (fun j => max δ (z j)) hi
  dsimp only at he
  rw [max_eq_left hil.le] at he
  have hrest : (∏ j ∈ I.erase i, max δ (z j)) ≤ 1 := prod_le_one
    (fun j _ => hδ.trans (le_max_left _ _))
    (fun j hj => max_le hδ1 (hz j (mem_of_mem_erase hj)).2)
  have htotal := mul_le_mul_of_nonneg_right hrest hδ
  rw [he,one_mul] at htotal
  linarith only [htotal,prod_nonneg (fun j hj => (hz j hj).1)]

end
end VolumePaper.FixedEnd
