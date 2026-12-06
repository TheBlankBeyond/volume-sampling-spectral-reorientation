import VolumePaper.MultiEndWishartTangent
import Mathlib.Algebra.BigOperators.Intervals

namespace VolumePaper.MultiEnd
open Matrix Real Finset
open scoped BigOperators

private theorem half_open_sum {r : ℕ} (f : ℕ→ℝ) (i j : Fin r) :
    (∑a∈range (j.val-i.val),f (i.val+a))=∑k : Fin r,if i≤k ∧ k<j then f k.val else 0 := by
  change _=∑k : Fin r, (fun a : ℕ=>if i.val≤a ∧ a<j.val then f a else 0) k.val
  rw [←sum_Ico_eq_sum_range,Fin.sum_univ_eq_sum_range (fun a : ℕ=>if i.val≤a ∧ a<j.val then f a else 0) r]
  change _=∑k∈range r,if i.val≤k ∧ k<j.val then f k else 0
  rw [←sum_filter]
  congr 1
  ext k
  simp only [mem_Ico,mem_filter,mem_range]
  omega

noncomputable def chiDiagonalFlux {r : ℕ} (w : Fin r→Fin r→ℝ) (k : Fin r) :=
  ∑i,∑j,if i≤k ∧ k≤j then w i j else 0

noncomputable def chiSuperFlux {r : ℕ} (w : Fin r→Fin r→ℝ) (k : Fin r) :=
  ∑i,∑j,if i≤k ∧ k<j then w i j else 0

private theorem chi_log_flux_entry {r : ℕ} (d u : ℕ→ℝ) (i j : Fin r) (ij : i≤j) :
    chiPathLog d u i.val j.val=
      ∑k : Fin r, ((if i≤k ∧ k<j then 2*log (u k.val) else 0)-
        (if i≤k ∧ k≤j then 2*log (d k.val) else 0)) := by
  rw [chiPathLog,half_open_sum (fun k=>2*(log (u k)-log (d k))) i j]
  have split (k : Fin r) :
      (if i≤k ∧ k<j then 2*(log (u k.val)-log (d k.val)) else 0)-
        (if k=j then 2*log (d k.val) else 0)=
      ((if i≤k ∧ k<j then 2*log (u k.val) else 0)-
       (if i≤k ∧ k≤j then 2*log (d k.val) else 0)) := by
    split_ifs <;> first | omega | ring
  simp_rw [←split]
  rw [sum_sub_distrib,sum_ite_eq']
  simp
  ring

/-- Group every weighted interval in the inverse trace tangent by its
independent diagonal and superdiagonal radius. -/
theorem weighted_chi_log_flux {r : ℕ} (w : Fin r→Fin r→ℝ) (d u : ℕ→ℝ) :
    (∑i,∑j,if i≤j then w i j*chiPathLog d u i.val j.val else 0)=
      ∑k : Fin r, (chiSuperFlux w k*(2*log (u k.val))-
        chiDiagonalFlux w k*(2*log (d k.val))) := by
  have row (i j : Fin r) : (if i≤j then w i j*chiPathLog d u i.val j.val else 0)=
      ∑k : Fin r, ((if i≤k ∧ k<j then w i j else 0)*(2*log (u k.val))-
        (if i≤k ∧ k≤j then w i j else 0)*(2*log (d k.val))) := by
    by_cases ij : i≤j
    · rw [if_pos ij,chi_log_flux_entry d u i j ij,mul_sum]
      apply sum_congr rfl
      intro k _
      split_ifs <;> ring
    · rw [if_neg ij]
      symm
      apply sum_eq_zero
      intro k _
      rw [if_neg (by omega),if_neg (by omega)]
      ring
  simp_rw [row]
  calc
    _ = ∑k : Fin r,∑i : Fin r,∑j : Fin r,
        ((if i≤k ∧ k<j then w i j else 0)*(2*log (u k.val))-
         (if i≤k ∧ k≤j then w i j else 0)*(2*log (d k.val))) := by
      conv_lhs => enter [2,i]; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro k _
      simp only [sum_sub_distrib,←sum_mul,chiSuperFlux,chiDiagonalFlux]

#print axioms weighted_chi_log_flux
end VolumePaper.MultiEnd



