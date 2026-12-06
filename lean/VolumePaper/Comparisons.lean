import VolumePaper.Deletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open VolumeGeneral
namespace VolumePaper

/-- A two-coordinate transfer at fixed sum increases the adjacent ESP quotient
when it increases the product. The conclusion is cross-multiplied, so it also
covers zero weights and out-of-range degrees. -/
theorem esp_pair_transfer (tail : List ℝ) (ht : ∀ x ∈ tail, 0 ≤ x)
    (i : ℤ) (a b c d : ℝ) (hu : 0 ≤ a+b)
    (hs : a+b = c+d) (hp : a*b ≤ c*d) :
    esp (a::b::tail) i * esp (c::d::tail) (i-1) ≤
    esp (c::d::tail) i * esp (a::b::tail) (i-1) := by
  let E := esp tail
  have h₁ : E (i-3)*E i ≤ E (i-2)*E (i-1) := by
    convert esp_cross tail ht (i-2) (i-1) (by omega) using 1 <;>
      congr 2 <;> omega
  have h₂ : E (i-3)*E (i-1) ≤ E (i-2)*E (i-2) := by
    convert esp_cross tail ht (i-2) (i-2) (by omega) using 1 <;>
      congr 2 <;> omega
  have hn := add_nonneg (sub_nonneg.mpr h₁) (mul_nonneg hu (sub_nonneg.mpr h₂))
  have expand (x y : ℝ) (j : ℤ) :
      esp (x::y::tail) j = E j + (x+y)*E (j-1) + (x*y)*E (j-2) := by
    simp only [esp, show j-1-1 = j-2 by omega]
    dsimp [E]
    ring
  simp only [expand, ← hs, show i-1-1=i-2 by omega, show i-1-2=i-3 by omega]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hn]

/-- The exact scalar inequality left by harmonic-prefix packing, including the
fractional-only case. The integer variable is the number of capped head entries. -/
theorem harmonic_packed (k m : ℝ) (hk : 0 ≤ k) (hm : 1 ≤ m)
    (s : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hu : 0 < (s:ℝ)+z) :
    (k+m)/m ≤ ((k+1)+(m-1)*((s:ℝ)+z))/m *
      (((s:ℝ)+m*z)*((s:ℝ)+1))/(((s:ℝ)+z)*((s:ℝ)+1+(m-1)*z)) := by
  have hm0 : 0 < m := by linarith
  have hm' : 0 ≤ m-1 := by linarith
  have hden : 0 < ((s:ℝ)+z)*((s:ℝ)+1+(m-1)*z) := by
    apply mul_pos hu
    positivity
  rw [div_le_div_iff₀ hm0 hden]
  field_simp [ne_of_gt hm0]
  cases s with
  | zero =>
    simp only [Nat.cast_zero, zero_add] at *
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg hk hm') hz)
      (sub_nonneg.mpr hz')]
  | succ s =>
    have hcap : (1:ℝ) ≤ (s.succ:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le s)
    have hl : 0 ≤ ((s.succ:ℝ)+z)-1 := by linarith
    have hnum : 0 ≤ (k+1)+(m-1)*((s.succ:ℝ)+z) := by positivity
    have hprod := mul_nonneg (mul_nonneg (mul_nonneg hm' hz) (sub_nonneg.mpr hz')) hnum
    have hbase := mul_nonneg (mul_nonneg hm' hl) hden.le
    nlinarith only [hprod, hbase]

/-- A positive ridge satisfies the uniform cost-scale implication at each d.
At t=d^(-p) it sends the scale t H to t B, quantitatively in its bound.
The hypotheses are exactly the upper pilot completion and its nonnegative costs. -/
theorem ridge_scale_transfer (t H B C : ℝ) (ht : 0 < t) (ht' : t ≤ 1)
    (hH : 0 ≤ H) (hC : t*H ≤ C)
    (hcompletion : B ≤ (1+2*t)*H + t*(1+t)*H^2) :
    t*B ≤ 3*C + 2*C^2 := by
  have hr := mul_nonneg ht.le hH
  have hsq : (t*H)^2 ≤ C^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (add_nonneg (hr.trans hC) hr)]
  nlinarith only [mul_le_mul_of_nonneg_left hcompletion ht.le,
    mul_nonneg (sub_nonneg.mpr ht') hr,
    mul_nonneg (sub_nonneg.mpr ht') (sq_nonneg (t*H)), hC, hsq]

#print axioms esp_pair_transfer
#print axioms harmonic_packed
#print axioms ridge_scale_transfer
end VolumePaper
