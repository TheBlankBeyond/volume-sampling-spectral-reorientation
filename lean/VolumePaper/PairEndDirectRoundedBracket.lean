import VolumePaper.PairEndBounds
import VolumePaper.PairEndConcentrationRigidity
import Mathlib.Analysis.Asymptotics.Defs

namespace VolumePaper.PairEnd
open Filter Finset VolumePaper.Model
open scoped Topology Asymptotics
noncomputable section

/-- The manuscript's ceiling 1+3⌈(m−1)/3⌉, for m≥1. -/
def roundedTailCount (m : ℕ) : ℕ := 1+3*((m-1+2)/3)

theorem rounded_tail_count_bounds {m : ℕ} (hm : 1≤m) :
    m≤roundedTailCount m ∧ roundedTailCount m≤m+2 := by
  unfold roundedTailCount
  omega

theorem physical_C_lower_of_ordered {n k : ℕ} (hk : k<n) (c : ℝ)
    (bound : ∀ v : Fin n→ℝ,(∀i,0<v i) → Antitone v → c≤rho v k) :
    c≤C n k := by
  unfold C
  apply le_csInf
  · exact ⟨rho (fun _ : Fin n => 1) k,fun _ => 1,fun _ => zero_lt_one,rfl⟩
  rintro t ⟨v,pos,rfl⟩
  let σ := Tuple.sort (fun i => -v i)
  have sorted : Antitone (fun i => v (σ i)) := fun i j h => 
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v i) h)
  exact (bound _ (fun i => pos _) sorted).trans_eq (rho_permute v σ k)

theorem exact_rounded_bracket_error {n : ℕ} (hn : 4≤n)
    (l : 7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2) :
    |C n 2-(7/9+2/(9*((n:ℝ)-2)))|≤4/(9*((n:ℝ)-2)^2) := by
  let m : ℝ := (n:ℝ)-2
  let p : ℝ := roundedTailCount (n-2)
  have nc : (4:ℝ)≤n := by exact_mod_cast hn
  have me : ((n-2:ℕ):ℝ)=m := Nat.cast_sub (by omega)
  have mp : 0<m := by dsimp [m]; linarith only [nc]
  have hlo : m≤p := by
    rw [←me]
    change ((n-2:ℕ):ℝ)≤(roundedTailCount (n-2):ℝ)
    exact_mod_cast (rounded_tail_count_bounds (by omega : 1≤n-2)).1
  have hhi : p≤m+2 := by
    rw [←me]
    change (roundedTailCount (n-2):ℝ)≤((n-2:ℕ):ℝ)+2
    exact_mod_cast (rounded_tail_count_bounds (by omega : 1≤n-2)).2
  have pp : 0<p := mp.trans_le hlo
  have up := (finite_upper hn).1
  change C n 2≤7/9+2/(9*m) at up
  rw [abs_of_nonpos (sub_nonpos.mpr up)]
  have step : 2/(9*m)-2/(9*p)=2*(p-m)/(9*m*p) := by
    field_simp [mp.ne',pp.ne'] <;> ring
  have gain : 2*(p-m)/(9*m*p)≤4/(9*m^2) := by
    have p1 : 2*(p-m)≤4 := by linarith only [hhi]
    have den : 9*m^2≤9*m*p := by
      nlinarith only [mul_le_mul_of_nonneg_left hlo mp.le]
    exact (div_le_div_of_nonneg_right p1 (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) den)
  change 7/9+2/(9*p)≤C n 2 at l
  linarith only [l,step,gain]

theorem unrestricted_direct_second_order_infimum_from_lower
    (l : ∀ n : ℕ,4≤n → 7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2) :
    (fun n : ℕ => C n 2-(7/9+2/(9*((n:ℝ)-2)))) =O[atTop] (fun n : ℕ => ((n:ℝ)-2)⁻¹^2) := by
  apply Asymptotics.IsBigO.of_bound (4/9)
  filter_upwards [eventually_ge_atTop 4] with n h
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (((n:ℝ)-2)⁻¹))]
  exact (exact_rounded_bracket_error h (l n h)).trans_eq (by rw [inv_pow,div_eq_mul_inv,mul_inv]; ring)

#print axioms exact_rounded_bracket_error
#print axioms unrestricted_direct_second_order_infimum_from_lower
end
end VolumePaper.PairEnd
