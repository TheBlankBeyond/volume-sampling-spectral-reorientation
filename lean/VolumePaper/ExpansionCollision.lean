import VolumePaper.DiffuseMean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace VolumePaper.ExpansionCollision

open Finset VolumePaper.Diffuse
open scoped BigOperators

private theorem esp_nonnegative {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset ι) (j : ℕ) : 0 ≤ espOn w s j :=
  sum_nonneg (fun _ _ => prod_nonneg (fun i _ => hw i))

theorem factorial_esp_le {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset ι) (j : ℕ) :
    (j.factorial : ℝ) * espOn w s j ≤ (∑ i ∈ s, w i)^j := by
  induction j with
  | zero => simp [espOn]
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have H := mul_le_mul_of_nonneg_left (esp_count w hw s j)
      (show 0 ≤ (j.factorial : ℝ) by positivity)
    calc
      _ = (j.factorial : ℝ) * ((j+1 : ℝ) * espOn w s (j+1)) := by push_cast; ring
      _ ≤ (j.factorial : ℝ) * ((∑ i ∈ s, w i) * espOn w s j) := H
      _ = (∑ i ∈ s, w i) * ((j.factorial : ℝ) * espOn w s j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (sum_nonneg fun i _ => hw i)

/-- The weighted loss of collision-free extensions is a sum over the
marked repeated index. -/
theorem extension_defect {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (s : Finset ι) (j : ℕ) :
    (∑ i ∈ s, w i) * espOn w s (j+1) -
       (j+2 : ℝ) * espOn w s (j+2) =
      ∑ i ∈ s, w i ^ 2 * espOn w (s.erase i) j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty =>
    have h : (∅ : Finset ι).card < j+2 := by simp
    simp [espOn, powersetCard_eq_empty.mpr h]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, erase_insert hi, esp_insert w hi (j+1),
      esp_insert w hi j]
    cases j with
    | zero =>
      have H := ih 0
      simp [espOn, powersetCard_one] at H ⊢
      nlinarith only [H]
    | succ j =>
      have hsplit : (∑ x ∈ s, w x ^ 2 * espOn w ((insert i s).erase x) (j+1)) =
          (∑ x ∈ s, w x ^ 2 * espOn w (s.erase x) (j+1)) +
          w i * (∑ x ∈ s, w x ^ 2 * espOn w (s.erase x) j) := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro x hx
        have hix : i ≠ x := by rintro rfl; exact hi hx
        rw [erase_insert_of_ne hix, esp_insert w (fun h => hi (mem_of_mem_erase h))]
        ring
      rw [hsplit, ← ih (j+1), ← ih j]
      push_cast
      ring

/-- The collision bound holds also beyond the cardinality of the weight list. -/
theorem normalized_esp_collision {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : Finset ι) (hm : ∑ i ∈ s, w i = 1) (j : ℕ) :
    0 ≤ 1-(j.factorial : ℝ)*espOn w s j ∧
    1-(j.factorial : ℝ)*espOn w s j ≤
      (j : ℝ)*((j : ℝ)-1)/2 * (∑ i ∈ s, w i^2) := by
  constructor
  · have H := factorial_esp_le w hw s j
    rwa [hm, one_pow, ← sub_nonneg] at H
  induction j with
  | zero => simp [espOn]
  | succ j ih =>
    cases j with
    | zero => simp [espOn, powersetCard_one, hm]
    | succ j =>
      have term : ∀ i ∈ s,
          (j.factorial : ℝ) * espOn w (s.erase i) j ≤ 1 := by
        intro i _
        apply (factorial_esp_le w hw (s.erase i) j).trans
        apply pow_le_one₀ (sum_nonneg fun i _ => hw i)
        rw [← hm]
        exact sum_le_sum_of_subset_of_nonneg (erase_subset i s) (fun i _ _ => hw i)
      have H := extension_defect w s j
      rw [hm, one_mul] at H
      have d' : (↑((j+1).factorial) : ℝ) * espOn w s (j+1) -
          (↑((j+2).factorial) : ℝ) * espOn w s (j+2) ≤
          (j+1 : ℝ) * (∑ i ∈ s, w i^2) := by
        have eq : (↑((j+2).factorial) : ℝ) = (j+2 : ℝ) * ↑((j+1).factorial) := by
          simp [Nat.factorial_succ, Nat.cast_mul, add_assoc]
        rw [eq, ← show (↑((j+1).factorial) : ℝ) *
          (espOn w s (j+1) - (j+2 : ℝ)*espOn w s (j+2)) =
            (↑((j+1).factorial) : ℝ)*espOn w s (j+1) -
            ((j+2 : ℝ)*↑((j+1).factorial))*espOn w s (j+2) by ring, H]
        rw [mul_sum, mul_sum]
        apply sum_le_sum
        intro i hi
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        calc
          _ = ((j+1 : ℝ)*w i^2)*((j.factorial : ℝ)*espOn w (s.erase i) j) := by ring
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (term i hi)
                           (show 0 ≤ (j+1 : ℝ)*w i^2 by positivity)
      push_cast at ih ⊢
      have hf : (↑((j+1).factorial) : ℝ) = (↑(j.succ.factorial) : ℝ) := rfl
      have hg : (↑((j+2).factorial) : ℝ) = (↑(j.succ.succ.factorial) : ℝ) := rfl
      rw [hf, hg] at d'
      nlinarith only [ih, d']

end VolumePaper.ExpansionCollision
