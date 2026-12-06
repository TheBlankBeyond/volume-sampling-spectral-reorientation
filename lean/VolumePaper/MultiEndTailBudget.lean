import VolumePaper.MultiEndHeadBudget

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Explicit square-root prefix summability from the M5 quantile. -/
theorem root_prefix_sum (n : ℕ) :
    ∑j∈range n,1/Real.sqrt (j+1:ℕ) ≤ 2*Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ]
    have hp : 0<Real.sqrt ((n+1:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    have ne := Real.sqrt_nonneg (n:ℝ)
    have le := Real.sqrt_le_sqrt (show (n:ℝ)≤(n+1:ℕ) by exact_mod_cast Nat.le_succ n)
    have sq := Real.sq_sqrt (Nat.cast_nonneg n)
    have sq' := Real.sq_sqrt (Nat.cast_nonneg (n+1))
    have dist : ((n+1:ℕ):ℝ)-(n:ℝ) ≤
        2*(Real.sqrt ((n+1:ℕ):ℝ)-Real.sqrt n)*Real.sqrt ((n+1:ℕ):ℝ) := by
      nlinarith only [sq,sq',sq_nonneg (Real.sqrt ((n+1:ℕ):ℝ)-Real.sqrt n)]
    have step : 1/Real.sqrt ((n+1:ℕ):ℝ)≤2*(Real.sqrt ((n+1:ℕ):ℝ)-Real.sqrt n) :=
      (div_le_iff₀ hp).mpr (by simpa using dist)
    linarith

/-- Quantile control bounds any initial mass. If a later window still
contains substantial mass, its first atom has the lower size needed for
the inverse branch of the cone argument. -/
theorem prefix_and_window {a b n : ℕ} {C : ℝ} (hp : 0<b) (hc : 0≤C)
    (v : ℕ → ℝ) (hs : Antitone v) (quantile : ∀j<a,
      v j≤C/Real.sqrt ((b:ℝ)*(j+1:ℕ))) :
    (∑j∈range a,v j) ≤ 2*C*Real.sqrt a/Real.sqrt b ∧
      (∑j∈range (a+n),v j) ≤ 2*C*Real.sqrt a/Real.sqrt b+n*v a := by
  have bs := Real.sqrt_pos.mpr (show 0<(b:ℝ) by exact_mod_cast hp)
  have h : (∑j∈range a,v j)≤∑j∈range a,(C/Real.sqrt b)*(1/Real.sqrt (j+1:ℕ)) := by
    apply sum_le_sum
    intro j hj
    apply (quantile j (mem_range.mp hj)).trans_eq
    rw [Real.sqrt_mul (Nat.cast_nonneg b)]
    ring
  rw [←mul_sum] at h
  have factor : 0≤C/Real.sqrt b := div_nonneg hc bs.le
  have pref := h.trans (mul_le_mul_of_nonneg_left (root_prefix_sum a) factor)
  have pref' : (∑j∈range a,v j)≤2*C*Real.sqrt a/Real.sqrt b := by
    calc
      _ ≤ _ := pref
      _ = _ := by ring
  refine ⟨pref',?_⟩
  rw [sum_range_add]
  apply add_le_add pref'
  have bound := sum_le_sum (s:=range n) (fun j _ => hs (Nat.le_add_right a j))
  simpa using bound

#print axioms root_prefix_sum
#print axioms prefix_and_window
end VolumePaper.MultiEnd
