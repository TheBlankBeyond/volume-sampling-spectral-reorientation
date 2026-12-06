import VolumePaper.MultiEndGaussianBidiagonalExactLaw

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

def squareChiStair (r : ℕ) (d u : ℕ→ℝ) : Square r := fun i j =>
  (if i.val=j.val then d i.val else 0)+(if i.val+1=j.val then u i.val else 0)

noncomputable def stairInverseEntries (r : ℕ) (d u : ℕ→ℝ) : Square r := fun i j =>
  if i.val≤j.val then (∏a∈range (j.val-i.val),-(u (i.val+a))/(d (i.val+a)))/d j.val else 0

private theorem path_front (f : ℕ→ℝ) (i k : ℕ) :
    (∏a∈range (k+1),f (i+a))=f i*(∏a∈range k,f ((i+1)+a)) := by
  rw [prod_range_succ']
  simp only [Nat.add_zero]
  rw [mul_comm (f i)]
  congr 1
  apply prod_congr rfl
  intro j _
  congr 1
  omega

theorem square_stair_row {r : ℕ} (d u : ℕ→ℝ) (X : Square r) (i j : Fin r) :
    (squareChiStair r d u*X) i j=
      d i.val*X i j+(if h : i.val+1<r then u i.val*X ⟨i.val+1,h⟩ j else 0) := by
  simp only [mul_apply,squareChiStair,add_mul,sum_add_distrib,ite_mul,zero_mul]
  have same (k : Fin r) : i.val=k.val ↔ k=i := by simp [Fin.ext_iff,eq_comm]
  simp only [same,sum_ite_eq',mem_univ,if_true]
  split_ifs with h
  · have succ (k : Fin r) : i.val+1=k.val ↔ k=⟨i.val+1,h⟩ := by simp [Fin.ext_iff,eq_comm]
    simp [succ]
  · have no (k : Fin r) : i.val+1≠k.val := by omega
    simp [no]

theorem square_bidiagonal_inverse {r : ℕ} {d u : ℕ→ℝ} (nz : ∀i<r,d i≠0) :
    (squareChiStair r d u)⁻¹=stairInverseEntries r d u := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [square_stair_row]
  rcases lt_trichotomy i.val j.val with less|eq|greater
  · have next : i.val+1<r := by omega
    have ne : i≠j := fun e=>less.ne (congrArg Fin.val e)
    rw [dif_pos next,Matrix.one_apply,if_neg ne]
    dsimp only [stairInverseEntries]
    rw [if_pos less.le,if_pos (by omega : i.val+1≤j.val),
      show j.val-i.val=(j.val-(i.val+1))+1 by omega,path_front (fun k => -u k/d k)]
    field_simp [nz i.val i.isLt,nz j.val j.isLt]
    ring
  · obtain rfl : i=j := Fin.ext eq
    rw [Matrix.one_apply_eq]
    by_cases h : i.val+1<r
    · simp [h,stairInverseEntries,nz i.val i.isLt]
    · simp [h,stairInverseEntries,nz i.val i.isLt]
  · have ne : i≠j := fun e=>greater.ne (congrArg Fin.val e).symm
    rw [Matrix.one_apply,if_neg ne]
    by_cases h : i.val+1<r
    · simp [h,stairInverseEntries,not_le.mpr greater,show ¬i.val+1≤j.val by omega]
    · simp [h,stairInverseEntries,not_le.mpr greater]

/-- The square inverse-Wishart trace in bidiagonal coordinates is the
sum of the squared entries along all upper-triangular index intervals. -/
theorem square_bidiagonal_inverse_trace {r : ℕ} {d u : ℕ→ℝ} (nz : ∀i<r,d i≠0) :
    let B := squareChiStair r d u
    (B*Bᵀ)⁻¹.trace=∑i : Fin r,∑j : Fin r,(stairInverseEntries r d u i j)^2 := by
  let B := squareChiStair r d u
  change (B*Bᵀ)⁻¹.trace=_
  rw [Matrix.mul_inv_rev,←Matrix.transpose_nonsing_inv]
  rw [show B⁻¹=stairInverseEntries r d u from square_bidiagonal_inverse nz]
  simp only [Matrix.trace,diag_apply,mul_apply,transpose_apply,pow_two]
  exact sum_comm

#print axioms square_bidiagonal_inverse_trace
end VolumePaper.MultiEnd
