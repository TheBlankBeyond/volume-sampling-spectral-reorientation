import VolumePaper.PairEndHartleyBulk

namespace VolumePaper.PairEnd.Hartley
open Finset VolumePaper.Model
open scoped BigOperators

private theorem sum_pairs (h : ℕ) (f : ℕ → ℝ) :
    ∑j ∈ range (2*h), f j = ∑j ∈ range h,(f (2*j)+f (2*j+1)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem mode_odd (k : ℕ) : mode (2*k+1)=((k+1:ℕ):ℤ) := by
  simp [mode,show (2*k+1)/2=k by omega]

theorem mode_even (k : ℕ) : mode (2*k+1+1)= -((k+1:ℕ):ℤ) := by
  simp [mode,show (2*k+1+1)%2=0 by omega,show (2*k+1+1)/2=k+1 by omega]

def bulkWeight {h : ℕ} (u : ℕ → ℝ) (i : Fin (2*h+1)) : ℝ :=
  if i.val=0 then 0 else u (i.val-1)

/-- The exact diagonal bound on the covariance of a genuine orthogonal
matrix with flat first column. The first eigenvalue is reserved for the
three-dimensional core and is set to zero in this diffuse covariance. -/
theorem odd_basis_bulk_bound (h : ℕ) (u : ℕ → ℝ) (hu : Antitone u) (i : Fin (2*h+1)) :
    |((2*h+1:ℕ):ℝ)*(∑j, bulkWeight u j*(oddBasis h i j)^2)-
      ∑j : Fin (2*h+1),bulkWeight u j| ≤ u 0-u (2*h) := by
  have hh : 0<((2*h+1:ℕ):ℝ) := by positivity
  have scaled (j : Fin (2*h+1)) :
      ((2*h+1:ℕ):ℝ)*(bulkWeight u j*(oddBasis h i j)^2)=bulkWeight u j*(cas _ (mode j) i)^2 := by
    rw [oddBasis,div_pow,Real.sq_sqrt hh.le]
    field_simp
  rw [Finset.mul_sum]
  simp only [scaled]
  rw [←sum_sub_distrib,Fin.sum_univ_succ]
  simp only [bulkWeight,Fin.val_zero,Fin.val_succ,if_true,zero_mul,sub_self,zero_add,
    Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
  rw [Fin.sum_univ_eq_sum_range (fun j => u j*(cas (2*h+1) (mode (j+1)) i)^2-u j),sum_pairs]
  simp only [mode_odd,mode_even]
  convert bulk_diagonal_discrepancy i u hu h using 2
  apply sum_congr rfl
  intro k _
  ring

end VolumePaper.PairEnd.Hartley
