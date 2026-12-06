import VolumePaper.MultiEndWishartBidiagonalInverse

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

noncomputable def chiPathLog (d u : ℕ→ℝ) (i j : ℕ) : ℝ :=
  -2*log (d j)+∑a∈range (j-i),2*(log (u (i+a))-log (d (i+a)))

theorem chi_path_entry_sq {r : ℕ} {d u : ℕ→ℝ} (dp : ∀i<r,0<d i) (up : ∀i,i+1<r→0<u i)
    (i j : Fin r) (le : i≤j) :
    (stairInverseEntries r d u i j)^2=exp (chiPathLog d u i.val j.val) := by
  have each (a : ℕ) (mem : a∈range (j.val-i.val)) :
      exp (2*(log (u (i.val+a))-log (d (i.val+a))))=(-(u (i.val+a))/d (i.val+a))^2 := by
    have ar := mem_range.mp mem
    have fit : i.val+a<r := by omega
    rw [two_mul,Real.exp_add,Real.exp_sub,Real.exp_log (up _ (by omega)),Real.exp_log (dp _ fit)]
    ring
  have base : exp (-2*log (d j.val))=(d j.val^2)⁻¹ := by
    rw [show (-2:ℝ)*log (d j.val)=-(log (d j.val)+log (d j.val)) by ring,exp_neg,exp_add,exp_log (dp _ j.isLt)]
    ring
  rw [chiPathLog,exp_add,base,exp_sum]
  rw [prod_congr rfl each,prod_pow]
  dsimp only [stairInverseEntries]
  rw [if_pos (show i.val≤j.val from le),div_pow]
  ring

theorem exp_tangent_at_weight (a : ℝ) {w : ℝ} (wn : 0≤w) : w*(1+a-log w)≤exp a := by
  rcases wn.eq_or_lt with eq|pos
  · subst w; simpa using (exp_pos a).le
  have tangent := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-log w)) pos.le
  rw [exp_sub,exp_log pos] at tangent
  have quotient : w*(exp a/w)=exp a := by field_simp
  rw [quotient] at tangent
  linarith only [tangent]

/-- A finite affine lower supporting bound for the true inverse Gram
trace. The trial weight on each upper triangular interval is arbitrary.
Consequently a small trace forces a single weighted aggregate of the
independent log radii to deviate. -/
theorem square_wishart_trace_support {r : ℕ} {d u : ℕ→ℝ} (dp : ∀i<r,0<d i) (up : ∀i,i+1<r→0<u i)
    (w : Fin r→Fin r→ℝ) (wn : ∀i j,0≤w i j) :
    (∑i,∑j,if i≤j then w i j*(1+chiPathLog d u i.val j.val-log (w i j)) else 0)≤
      ((squareChiStair r d u)*(squareChiStair r d u)ᵀ)⁻¹.trace := by
  rw [square_bidiagonal_inverse_trace (fun i h=>(dp i h).ne')]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split_ifs with h
  · rw [chi_path_entry_sq dp up i j h]
    exact exp_tangent_at_weight _ (wn i j)
  · exact sq_nonneg _

#print axioms square_wishart_trace_support
end VolumePaper.MultiEnd

