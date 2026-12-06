import VolumePaper.PairEndHartley
import Mathlib.Data.Int.Basic

namespace VolumePaper.PairEnd.Hartley
open Finset VolumePaper.Model
open scoped BigOperators

def mode (j : ℕ) : ℤ :=
  if j%2=0 then -((j/2:ℕ):ℤ) else ((j/2+1:ℕ):ℤ)

private theorem mode_range (h : ℕ) (i : Fin (2*h+1)) : -(h:ℤ)≤mode i ∧ mode i≤h := by
  have hi := i.isLt
  dsimp [mode]
  split <;> omega

theorem mode_separated (h : ℕ) (i j : Fin (2*h+1)) (hd : ((2*h+1:ℕ):ℤ)∣mode i-mode j) : i=j := by
  obtain ⟨hi,hi'⟩ := mode_range h i
  obtain ⟨hj,hj'⟩ := mode_range h j
  have he : mode i=mode j := by
    by_cases HH : 0≤mode i-mode j
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt HH (show mode i-mode j<((2*h+1:ℕ):ℤ) by omega) hd
      omega
    · have HD := dvd_neg.mpr hd
      have := Int.eq_zero_of_dvd_of_nonneg_of_lt (show 0≤ -(mode i-mode j) by omega)
        (show -(mode i-mode j)<((2*h+1:ℕ):ℤ) by omega) HD
      omega
  apply Fin.ext
  dsimp [mode] at he
  split at he <;> split at he <;> omega

noncomputable def oddBasis (h : ℕ) : Square (2*h+1) :=
  fun i j => cas (2*h+1) (mode j) i / Real.sqrt (2*h+1 : ℕ)

theorem odd_basis_parseval (h : ℕ) : Parseval (oddBasis h) :=
  hartley_parseval (by omega) (fun i => mode i) (mode_separated h)

private theorem paired_error {n : ℕ} (q : ℤ) (i : Fin n) {a b : ℝ} (hab : b≤a) :
    |a*(cas n q i)^2+b*(cas n (-q) i)^2-(a+b)|≤a-b := by
  have h := cas_pair n q i
  have h' := cas_pair_error n q i
  rw [show a*(cas n q i)^2+b*(cas n (-q) i)^2-(a+b)=(a-b)*((cas n q i)^2-1) by
    nlinarith only [congrArg (b * ·) h],abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
  simpa using mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hab)

/-- The scaled weighted diagonal differs from its mean by at most one
diffuse eigenvalue, independently of the number of modes and physical row. -/
theorem bulk_diagonal_discrepancy {n : ℕ} (i : Fin n) (u : ℕ → ℝ)
    (hu : Antitone u) (h : ℕ) :
    |∑ k ∈ range h, (u (2*k)*(cas n (k+1:ℕ) i)^2+
      u (2*k+1)*(cas n (-((k+1:ℕ):ℤ)) i)^2-(u (2*k)+u (2*k+1)))| ≤ u 0-u (2*h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    have hh := paired_error ((h+1:ℕ):ℤ) i (hu (show 2*h≤2*h+1 by omega))
    have ht := hu (show 2*h+1≤2*(h+1) by omega)
    exact (abs_add_le ..).trans (by linarith only [ih,hh,ht])

end VolumePaper.PairEnd.Hartley
