import VolumePaper.MultiEndWishartRadialFactors

namespace VolumePaper.MultiEnd
open Real Finset
open scoped BigOperators

theorem paired_chi_cost_cap {D U p : ℕ} {L : ℝ}
    (belowD : L≤D) (belowU : L≤U) (room : 2*(p:ℝ)<L) :
    positiveChiCost D p+negativeChiCost U p≤2*(p:ℝ)*(p+1)/(L-2*p) := by
  have pn : 0≤(p:ℝ) := Nat.cast_nonneg _
  have dn : 0<(D:ℝ) := by linarith only [room,belowD,pn]
  have ln : 0<L-2*(p:ℝ) := by linarith
  have num : 0≤(p:ℝ)*(p+1) := by positivity
  have pp : positiveChiCost D p≤(p:ℝ)*(p+1)/(L-2*p) := by
    unfold positiveChiCost
    exact (div_le_div_of_nonneg_right (by nlinarith only [pn] : (p:ℝ)*(p-1)≤p*(p+1)) dn.le).trans
      (div_le_div_of_nonneg_left num ln (by linarith only [belowD,pn]))
  have nn : negativeChiCost U p≤(p:ℝ)*(p+1)/(L-2*p) :=
    div_le_div_of_nonneg_left num ln (by linarith only [belowU])
  apply (add_le_add pp nn).trans_eq
  ring

theorem window_degree_floor {r s b : ℕ} {k : Fin r} (fit : k.val<b) (br : b≤r) :
    (r:ℝ)-b≤(s+r-k.val:ℕ) ∧ (r:ℝ)-b≤(r-(k.val+1):ℕ) := by
  rw [Nat.cast_sub (by omega : k.val≤s+r),Nat.cast_add,Nat.cast_sub (by omega : k.val+1≤r),Nat.cast_add_one]
  have h : (k.val:ℝ)+1≤b := by exact_mod_cast fit
  have sn := Nat.cast_nonneg (α:=ℝ) s
  constructor <;> linarith

#print axioms paired_chi_cost_cap
end VolumePaper.MultiEnd

