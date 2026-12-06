import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace VolumeCampaignIV

/-- Tangent inequality used at a maximizing squared-determinant tensor. -/
theorem radial_tangent (B C r : ℝ) (hB : B < 0) (hC : 0 < C)
    (h1 : 0 < B+C) (hr : 0 < B+C*r) :
    1/(B+C) + B/(B+C)^2*(r-1) ≤ r/(B+C*r) := by
  calc
    _ = ((B+C)+B*(r-1))/(B+C)^2 := by
      field_simp [ne_of_gt h1]
      <;> ring
    _ ≤ _ := (div_le_div_iff₀ (sq_pos_of_pos h1) hr).2 (by
      nlinarith only [mul_nonneg (mul_nonneg (neg_nonneg.mpr hB.le) hC.le) (sq_nonneg (r-1))])

/-- The average of the one-site tangent terms at a unit first moment. -/
theorem stationary_jensen {n : ℕ} (q r : Fin n → ℝ) (B C : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (hm : ∑ i, q i * r i = 1) (hB : B < 0) (hC : 0 < C)
    (h1 : 0 < B+C) (hpos : ∀ i, 0 < B+C*r i) :
    1/(B+C) ≤ ∑ i, q i * (r i/(B+C*r i)) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left
      (radial_tangent B C (r i) hB hC h1 (hpos i)) (hq i))
  have hx (i : Fin n) :
      q i * (1/(B+C) + B/(B+C)^2*(r i-1))
        = q i * (1/(B+C)) + (q i*r i)*(B/(B+C)^2) - q i*(B/(B+C)^2) := by ring
  simp only [hx, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, hs, hm, one_mul, add_sub_cancel_right] at h
  exact h

/-- The sharp rank-recursion factor preserves the spherical coefficient. -/
theorem spherical_step (m : ℝ) (h : 1 < m) :
    ((m-1+2)/(3*(m-1))) * (1-2/(m*(m+1))) = (m+2)/(3*m) := by
  have h0 : m ≠ 0 := by linarith
  have h1 : m-1 ≠ 0 := by linarith
  have h2 : m+1 ≠ 0 := by linarith
  field_simp [h0,h1,h2]
  <;> ring

#print axioms stationary_jensen
#print axioms spherical_step

end VolumeCampaignIV
