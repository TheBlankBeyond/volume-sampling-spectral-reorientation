import VolumePaper.MultiEndWishartTangent

namespace VolumePaper.MultiEnd
open Real Finset
open scoped BigOperators

theorem chi_path_recursion (d u : ℕ→ℝ) {i j : ℕ} (ij : i≤j) :
    chiPathLog d u i (j+1)=chiPathLog d u i j+2*log (u j)-2*log (d (j+1)) := by
  simp only [chiPathLog,show j+1-i=(j-i)+1 by omega,sum_range_succ,
    show i+(j-i)=j by omega]
  ring

private theorem twice_log_sqrt {x : ℝ} (xp : 0<x) : 2*log (sqrt x)=log x := by
  have h := Real.log_pow (sqrt x) 2
  rw [Real.sq_sqrt xp.le] at h
  simpa using h.symm

/-- The nominal path weight for a rectangular Wishart with s excess
columns. For a square block each squared path has mass 1/(r-i). -/
theorem rectangular_reference_path {s r i j : ℕ} (ij : i≤j) (jr : j<r) :
    chiPathLog (fun k=>sqrt ((r:ℝ)+s-k)) (fun k=>sqrt ((r:ℝ)-(k+1))) i j=
      -log ((r:ℝ)+s-i)-
      ∑k∈range (j-i),log (1+(s:ℝ)/((r:ℝ)-(i+k+1))) := by
  induction j, ij using Nat.le_induction with
  | base =>
    have xp : 0<(r:ℝ)+s-i := sub_pos.mpr (by exact_mod_cast (by omega : i<r+s))
    simp [chiPathLog,show -2*log (sqrt ((r:ℝ)+s-i))= -log ((r:ℝ)+s-i) by linarith only [twice_log_sqrt xp]]
  | succ j ij ih =>
    have less : ((j:ℝ)+1)<r := by exact_mod_cast jr
    have sp : 0≤(s:ℝ) := Nat.cast_nonneg _
    have xp : 0<(r:ℝ)-(j+1) := by linarith only [less]
    have yp : 0<(r:ℝ)+s-(j+1) := by linarith only [less,sp]
    rw [chi_path_recursion _ _ ij,ih (by omega),show j+1-i=(j-i)+1 by omega,sum_range_succ,Nat.cast_sub ij,Nat.cast_add_one]
    rw [show (i:ℝ)+((j:ℝ)-i)=j by ring]
    rw [twice_log_sqrt xp,twice_log_sqrt yp]
    have h : 1+(s:ℝ)/((r:ℝ)-(j+1))=((r:ℝ)+s-(j+1))/((r:ℝ)-(j+1)) := by field_simp; ring
    rw [h,Real.log_div yp.ne' xp.ne']
    ring

theorem rectangular_reference_path_floor {s r i j : ℕ} (ij : i≤j) (jr : j<r) :
    -log ((r:ℝ)+s-i)-(j-i:ℕ)*((s:ℝ)/((r:ℝ)-j))≤
      chiPathLog (fun k=>sqrt ((r:ℝ)+s-k)) (fun k=>sqrt ((r:ℝ)-(k+1))) i j := by
  rw [rectangular_reference_path ij jr]
  have den : 0<(r:ℝ)-j := sub_pos.mpr (by exact_mod_cast jr)
  have bound (k : ℕ) (hk : k∈range (j-i)) :
      log (1+(s:ℝ)/((r:ℝ)-(i+k+1)))≤(s:ℝ)/((r:ℝ)-j) := by
    have less : (i:ℝ)+k+1≤j := by exact_mod_cast (by have := mem_range.mp hk; omega : i+k+1≤j)
    have pos : 0<(r:ℝ)-(i+k+1) := by linarith
    have t := Real.log_le_sub_one_of_pos (by positivity : 0<1+(s:ℝ)/((r:ℝ)-(i+k+1)))
    have m := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) s) den (by linarith : (r:ℝ)-j≤(r:ℝ)-(i+k+1))
    linarith only [t,m]
  have total := sum_le_sum (s:=range (j-i)) bound
  simp only [sum_const,card_range,nsmul_eq_mul] at total
  linarith only [total]

#print axioms rectangular_reference_path_floor
end VolumePaper.MultiEnd


