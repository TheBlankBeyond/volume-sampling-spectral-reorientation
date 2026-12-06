import VolumePaper.PairEndBounds
import VolumePaper.PairEndThree

namespace VolumePaper.PairEnd
open VolumePaper.Model VolumePaper.PairTail Finset

/-- Padding for the normalized adjacent volume means on the actual labeled
suffix. The split is fixed before applying the estimate. -/
theorem ordered_mean_padding (a r s : ℕ) (hr : s<r) (v : Fin (a+r) → ℝ)
    (hv : ∀ i, 0<v i) :
    ((s+1:ℝ)/((a:ℝ)+s+1))*y v (a+s) ≤ y (fun i : Fin r => v (i.natAdd a)) s := by
  let d (i : Fin r) := v (i.natAdd a)
  have hd (i) : 0<d i := hv _
  have hdel := universal_esp_padding a r s v (fun i => (hv i).le)
  have jpos := universal_elementary_positive hr.le d hd
  have kpos := universal_elementary_positive (show a+s≤a+r by omega) v hv
  change _ ≤ y d s
  dsimp only [y]
  push_cast
  have h0 : (0:ℝ)<a+s+1 := by positivity
  field_simp [h0.ne',kpos.ne',jpos.ne']
  nlinarith only [mul_le_mul_of_nonneg_left hdel (by positivity : 0 ≤ (s+1:ℝ))]

/-- Keeping the prescribed sorted suffix in both optimizations propagates
its proved spectral estimate to the original physical ratio. -/
theorem sorted_rho_padding (a r s : ℕ) (hr : s<r) (v : Fin (a+r) → ℝ)
    (hv : ∀ i, 0<v i) (hs : Antitone v) :
    ((s+1:ℝ)/((a:ℝ)+s+1))*rho (fun i : Fin r => v (i.natAdd a)) s ≤ rho v (a+s) := by
  let d (i : Fin r) := v (i.natAdd a)
  have hd (i) : 0<d i := hv _
  have hx := universal_padding a r s hr v hv hs
  have hy := ordered_mean_padding a r s hr v hv
  have jmean := universal_y_positive hr d hd
  have kmean := universal_y_positive (show a+s<a+r by omega) v hv
  have hx0 := universal_x_nonnegative hr.le d hd
  let g := (s+1:ℝ)/((a:ℝ)+s+1)
  change g*(x d s/y d s) ≤ x v (a+s)/y v (a+s)
  apply (le_div_iff₀ kmean).mpr
  calc
    _ = ((g*y v (a+s))/y d s)*(x d s) := by ring
    _ ≤ 1*x d s := mul_le_mul_of_nonneg_right ((div_le_one jmean).mpr hy) hx0
    _ ≤ _ := (one_mul _).le.trans hx

/-- Small last retained head in Corollary 5.6. This holds in the original
scale for arbitrary other heads, with the stronger coefficient 27/11. -/
theorem small_head_all_counts (a m : ℕ) (hm : 0<m) (v : Fin (a+(m+2)) → ℝ)
    (hv : ∀ i, 0<v i) (hs : Antitone v)
    (hb : 10*v ((1 : Fin (m+2)).natAdd a) ≤ S₂ (fun i : Fin (m+2) => v (i.natAdd a))) :
    (27/11)/((a:ℝ)+3) ≤ rho v (a+2) := by
  let d (i : Fin (m+2)) := v (i.natAdd a)
  have hd (i) : 0<d i := hv _
  have hmono : Antitone d := fun _ _ h => hs (by simpa using h)
  have lower := small_second_head hm d hd hmono hb
  have pad := sorted_rho_padding a (m+2) 2 (by omega) v hv hs
  apply le_trans _ pad
  calc
    _ = ((2+1:ℝ)/((a:ℝ)+2+1))*(9/11) := by
      rw [show (a:ℝ)+2+1=a+3 by ring]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lower (by positivity)

/-- Exact finite-dimensional mean estimate for the three-head part. The
smallest retained head is b and the sum of all later positive weights is T. -/
theorem three_head_mean {m : ℕ} (hm : 0<m) (v : Fin (2+(m+1)) → ℝ)
    (hv : ∀ i, 0<v i) :
    let d := fun i : Fin (m+1) => v (i.natAdd 2)
    let b := d 0
    let T := ∑ i : Fin m, d i.succ
    y v 3 ≤ 4*T*(b+T/2)/(b+T) := by
  let d := fun i : Fin (m+1) => v (i.natAdd 2)
  let b := d 0
  let T := ∑ i : Fin m, d i.succ
  have hd (i) : 0<d i := hv _
  have hpad := ordered_mean_padding 2 (m+1) 1 (by omega) v hv
  norm_num at hpad
  change (1/2:ℝ)*y v 3 ≤ y d 1 at hpad
  have upper := Diffuse.diffuse_mean (by decide : 1≤1) (by omega) d hd 0
  rw [Diffuse.tailSum_zero] at upper
  change y d 1 ≤ T+b*T/((1:ℕ)*b+T) at upper
  norm_num at hpad upper
  have hT : 0≤T := sum_nonneg (fun i _ => (hd _).le)
  have hb : 0<b := hd _
  change y v 3 ≤ 4*T*(b+T/2)/(b+T)
  calc
    _ ≤ 2*(T+b*T/(b+T)) := by linarith
    _ = _ := by field_simp [show b+T≠0 by linarith]; ring

end VolumePaper.PairEnd

