import VolumePaper.FixedEndChartExtension
import VolumePaper.FixedEndAlgebraicCuts

namespace VolumePaper.FixedEnd
open Filter Set Finset Matrix VolumePaper.Model
open scoped Topology

noncomputable section

/-- One common reciprocal parameter on the hard rows and the same direct
parameter on the vanishing tail rows. Positive weights are fixed. -/
def chartThreeScale {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (a : ℝ) (i : Fin n) : ℝ :=
  if w i=0 then (if i∈H then a⁻¹ else a) else chartSpectrum H w i

theorem chart_three_scale_limit {n : ℕ} (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (hn : H.card<n) (w : Fin n→ℝ) (wm : w∈closedChart H p) :
    (∀ a>0,∀ i,0<chartThreeScale H w a i) ∧
    Tendsto (fun a => rho (chartThreeScale H w a) H.card) (𝓝[>] (0:ℝ))
      (𝓝 (chartRatio H w)) := by
  constructor
  · intro a ap i
    unfold chartThreeScale
    split
    · split <;> first | exact ap | exact inv_pos.mpr ap
    · rename_i iz
      have wp : 0<w i := lt_of_le_of_ne (wm.1.1 i) (Ne.symm iz)
      unfold chartSpectrum
      split <;> first | exact wp | exact inv_pos.mpr wp
  · let g (a : ℝ) (i : Fin n) := max a (w i)
    have idT : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left inf_le_left
    have gt : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 w) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have wi : 0≤w i := wm.1.1 i
      simpa only [g,max_eq_right wi] using idT.max (tendsto_const_nhds (x:=w i))
    have pos : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),g a ∈ positiveChart H p := by
      filter_upwards [self_mem_nhdsWithin, idT.eventually_lt_const (show (0:ℝ)<1 by norm_num)]
        with a ap a1
      exact chart_raised_coordinates wm ap a1.le
    have gt' := tendsto_nhdsWithin_iff.mpr
      ⟨gt, pos.mono (fun a ha => ha.1)⟩
    have h := ((chart_ratio_continuous H p hp hn) w wm).tendsto.comp gt'
    have exact_scale : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ),∀ i,
        chartSpectrum H (g a) i=chartThreeScale H w a i := by
      apply Filter.eventually_all.mpr
      intro i
      by_cases wi : w i=0
      · filter_upwards [self_mem_nhdsWithin] with a ap
        have ap' : 0<a := ap
        simp [chartSpectrum, chartThreeScale, g, wi, max_eq_left ap'.le]
      · have wp : 0<w i := lt_of_le_of_ne (wm.1.1 i) (Ne.symm wi)
        filter_upwards [idT.eventually_lt_const wp] with a aw
        simp [chartSpectrum, chartThreeScale, g, wi, max_eq_right aw.le]
    apply h.congr'
    filter_upwards [pos,exact_scale] with a ap eq
    change chartRatio H (g a)=rho (chartThreeScale H w a) H.card
    rw [chart_ratio_positive H p hp hn (g a) ap.2,funext eq]

theorem chart_three_scale_algebraic_middle {n : ℕ} (H : Finset (Fin n))
    (w : Fin n→ℝ) (hw : ∀ i,IsAlgebraic ℤ (w i)) (a : ℝ) (i : Fin n) (ih : w i≠0) :
    IsAlgebraic ℤ (chartThreeScale H w a i) := by
  unfold chartThreeScale chartSpectrum
  simp only [ih,if_false]
  split
  · exact (hw i).inv
  · exact hw i

#print axioms chart_three_scale_limit
#print axioms chart_three_scale_algebraic_middle
end
end VolumePaper.FixedEnd
