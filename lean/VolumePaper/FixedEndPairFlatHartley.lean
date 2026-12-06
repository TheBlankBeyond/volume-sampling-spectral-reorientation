import VolumePaper.PairEndHartleyDiagonal
import VolumePaper.PairEndSortedBulk

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairEnd VolumePaper.PairEnd.Hartley
open scoped BigOperators

private theorem all_mode_range (q : ℕ) (i : Fin (q+1)) :
    -((q/2:ℕ):ℤ)≤mode i ∧ mode i≤(q:ℤ)-((q/2:ℕ):ℤ) := by
  have hi := i.isLt
  dsimp [mode]
  split <;> omega

private theorem all_mode_separated (q : ℕ) (i j : Fin (q+1))
    (h : ((q+1:ℕ):ℤ)∣mode i-mode j) : i=j := by
  obtain ⟨il,ih⟩ := all_mode_range q i
  obtain ⟨jl,jh⟩ := all_mode_range q j
  have E : mode i=mode j := by
    by_cases pos : 0≤mode i-mode j
    · have z := Int.eq_zero_of_dvd_of_nonneg_of_lt pos (show mode i-mode j<((q+1:ℕ):ℤ) by omega) h
      omega
    · have z := Int.eq_zero_of_dvd_of_nonneg_of_lt (show 0≤ -(mode i-mode j) by omega)
        (show -(mode i-mode j)<((q+1:ℕ):ℤ) by omega) (dvd_neg.mpr h)
      omega
  apply Fin.ext
  dsimp [mode] at E
  split at E <;> split at E <;> omega

noncomputable def allHartley (q : ℕ) : Square (q+1) :=
  fun i j => cas (q+1) (mode j) i/Real.sqrt (q+1:ℕ)

theorem all_hartley_orthogonal (q : ℕ) : Orthogonal (allHartley q) :=
  hartley_parseval (by omega) (fun j => mode j) (all_mode_separated q)

theorem all_hartley_constant (q : ℕ) (i : Fin (q+1)) :
    allHartley q i 0=1/Real.sqrt (q+1:ℕ) := by simp [allHartley,mode]

private theorem paired_sum (h : ℕ) (f : ℕ→ℝ) :
    ∑j∈range (2*h),f j=∑j∈range h,(f (2*j)+f (2*j+1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

private theorem all_hartley_sum_error {n : ℕ} (i : Fin n) (u : ℕ→ℝ)
    (pos : ∀ j,0≤u j) (anti : Antitone u) (q : ℕ) :
    |∑ j∈range q,(u j*(cas n (mode (j+1)) i)^2-u j)|≤u 0 := by
  let f := fun j => u j*(cas n (mode (j+1)) i)^2-u j
  have pair (h : ℕ) : |∑ j∈range (2*h),f j|≤u 0-u (2*h) := by
    rw [paired_sum]
    convert bulk_diagonal_discrepancy i u anti h using 2
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [mode_odd,mode_even]
    push_cast
    ring
  let h := q/2
  by_cases e : q=2*h
  · rw [e]
    exact (pair h).trans (sub_le_self _ (pos _))
  · have k : q=2*h+1 := by dsimp [h] at *; omega
    change |∑ j∈range q,f j|≤_
    rw [k,sum_range_succ]
    have tail : |f (2*h)|≤u (2*h) := by
      change |u (2*h)*_ -u (2*h)|≤u (2*h)
      rw [←mul_sub_one,abs_mul,abs_of_nonneg (pos _)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (cas_pair_error n (mode (2*h+1)) i) (pos (2*h))
    exact (abs_add_le ..).trans (by linarith only [pair h,tail])

/-- Order the nonconstant Hartley modes in pairs of opposite frequencies.
In every row and every dimension the scaled diagonal error is bounded
by the largest assigned eigenweight. -/
theorem all_hartley_diagonal {q : ℕ} (u : Fin q→ℝ) (pos : ∀ j,0≤u j) (anti : Antitone u)
    (i : Fin (q+1)) :
    |((q+1:ℕ):ℝ)*(∑ j,u j*(allHartley q i j.succ)^2)-(∑ j,u j)|≤zeroExtend u 0 := by
  let w := zeroExtend u
  have pw (j : ℕ) : 0≤w j := by dsimp [w,zeroExtend]; split <;> simp_all
  have aw : Antitone w := zeroExtend_antitone pos anti
  have H := all_hartley_sum_error i w pw aw q
  rw [Finset.mul_sum,←sum_sub_distrib]
  have D (j : Fin q) :
      ((q+1:ℕ):ℝ)*(u j*(allHartley q i j.succ)^2)-u j=
        w j*(cas (q+1) (mode (j.val+1)) i)^2-w j := by
    rw [allHartley,div_pow,Real.sq_sqrt (by positivity)]
    simp only [w,zeroExtend,dif_pos j.isLt,Fin.val_succ]
    field_simp
  simp only [D]
  rw [Fin.sum_univ_eq_sum_range (fun j => w j*(cas (q+1) (mode (j+1)) i)^2-w j)]
  exact H

end VolumePaper.FixedEnd.PairLocal

