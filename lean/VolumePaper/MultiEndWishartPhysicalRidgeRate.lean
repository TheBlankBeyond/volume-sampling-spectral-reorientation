import VolumePaper.MultiEndWishartRidgeRate
import VolumePaper.MultiEndWishartPhysicalRowUnion
import VolumePaper.MultiEndWishartRowEntropy

namespace VolumePaper.MultiEnd
open Filter Matrix Real MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

/-- All unordered physical q-row minors of one Gaussian array satisfy the
raw bound simultaneously. The exponent charges their exact aspect entropy. -/
theorem gaussian_physical_minor_ridge_rate {N q s : ℕ→ℕ} {z H : ℕ→ℝ} {g h b : ℝ}
    (grow : Tendsto q atTop atTop) (aspect : 1<g)
    (sizes : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g))
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (q n)) atTop (𝓝 0))
    (zn : ∀ᶠn in atTop,0≤z n) (zero : Tendsto z atTop (𝓝 0))
    (hp : 0<h) (hl : Tendsto H atTop (𝓝 h)) (slack : aspectEntropy g-27/(64*h^2)<b) :
    ∀ᶠn in atTop, standardArray (N n) (s n+q n)
      (smallPhysicalRowMinor (N n) (s n+q n) (q n) (z n) (H n*sqrt (q n))) ≤
      ENNReal.ofReal (exp ((q n:ℝ)*b)) := by
  obtain ⟨B,left,right⟩ := exists_between (show aspectEntropy g < b+27/(64*h^2) by linarith)
  have raw := gaussian_ridge_inverse_trace_hard_edge grow ex zn zero hp hl
    (show -27/(64*h^2)<b-B by rw [neg_div]; linarith only [right])
  filter_upwards [raw,physical_count_aspect grow aspect sizes left] with n block count
  apply (physical_row_minor_probability _ _ _ _ _).trans
  have cost := ENNReal.ofReal_le_ofReal count
  simp only [ENNReal.ofReal_natCast] at cost
  apply (mul_le_mul' cost block).trans_eq
  rw [←ENNReal.ofReal_mul (exp_pos _).le,←Real.exp_add]
  congr 2
  ring

#print axioms gaussian_physical_minor_ridge_rate
end VolumePaper.MultiEnd
