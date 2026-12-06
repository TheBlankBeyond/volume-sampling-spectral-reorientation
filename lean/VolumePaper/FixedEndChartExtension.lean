import VolumePaper.FixedEndChartContinuity
import VolumePaper.FixedEndChartInterior
import VolumePaper.FixedEndChartNormalize
import VolumePaper.FixedEndChartClipActual

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set VolumePaper.Model
open scoped Topology
noncomputable section

def chartOptimum {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) : ℝ :=
  sSup (Set.range (fun O : {O : Square n | Orthogonal O} => chartFixedScore (k:=H.card) H w O.val))

def chartRatio {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) : ℝ :=
  chartOptimum H w/chartMean H w

theorem chart_ratio_positive {n : ℕ} (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (kn : H.card<n) (w : Fin n→ℝ) (hw : ∀ i,0<w i) :
    chartRatio H w=rho (chartSpectrum H w) H.card := by
  rw [chartRatio,chartOptimum,rho]
  rw [(chart_mean_extension H p hp).2 _ (fun i _ => (hw i).ne')]
  congr 1
  congr 1
  ext b
  constructor
  · rintro ⟨O,rfl⟩
    exact ⟨O.val,O.property,chart_physical_fixed_score H w hw O.val O.property le_rfl kn.le⟩
  · rintro ⟨O,hO,eq⟩
    exact ⟨⟨O,hO⟩,(chart_physical_fixed_score H w hw O hO le_rfl kn.le).trans eq.symm⟩

theorem chart_ratio_continuous {n : ℕ} (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (kn : H.card<n) : ContinuousOn (chartRatio H) (closedChart H p) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have top := (chart_active_optimum_continuous H p le_rfl kn.le).2
  have bottom : Continuous ((closedChart H p).restrict (chartMean H)) := by
    exact continuousOn_iff_continuous_restrict.mp (fun w hw =>
      ((chart_mean_extension H p hp).1 w (fun i => hw.1.1 i) hw.2.1).1.continuousWithinAt)
  have pos (w : closedChart H p) : 0<chartMean H w.val :=
    ((chart_mean_extension H p hp).1 w.val (fun i => w.property.1.1 i) w.property.2.1).2
  exact top.div bottom (fun w => (pos w).ne')

theorem chart_attains_physical_infimum {n k : ℕ} (hk : k<n) :
    let H := matchedPositions (Fin.castLEEmb hk.le)
    let p : Fin n := ⟨k,hk⟩
    ∃ w ∈ closedChart H p,IsMinOn (chartRatio H) (closedChart H p) w ∧ chartRatio H w=C n k := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  have hp : p∉H := fun h => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp h)
  have hcard : H.card=k := by simp [H,matchedPositions]
  have fit : H.card<n := hcard ▸ hk
  have con := chart_ratio_continuous H p hp fit
  obtain ⟨w,hw,hmin,res⟩ := chart_minimum_of_extension H p (chartRatio H) con
  refine ⟨w,hw,hmin,?_⟩
  rw [res,C]
  congr 1
  have im : (chartRatio H) '' positiveChart H p=(fun u => rho (chartSpectrum H u) k) '' positiveChart H p := by
    apply Set.image_congr
    intro u hu
    rw [chart_ratio_positive H p hp fit u hu.2,hcard]
  rw [im]
  exact chart_all_positive_ratios hk

/-- Truncating all adjacent eigenvalue ratios at a common dyadic cap
changes the original positive-spectrum tightness by less than any
prescribed tolerance. This root proves existence of a cap. -/
theorem chart_physical_dyadic_cap {n k : ℕ} (hk : k<n) (ε : ℝ) (ep : 0<ε) :
    ∃ h : ℕ,∀ (v : Fin n→ℝ), (∀ i,0<v i) → Antitone v →
      ∃ t : Fin n→ℝ,(∀ i,0<t i) ∧ |rho t k-rho v k|<ε ∧
        ∀ i : ℕ,∀ hn : i+1<n,
          t ⟨i+1,hn⟩/t ⟨i,by omega⟩=max ((2:ℝ)⁻¹^h) (v ⟨i+1,hn⟩/v ⟨i,by omega⟩) := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  have hp : p∉H := fun h => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp h)
  have hcard : H.card=k := by simp [H,matchedPositions]
  have fit : H.card<n := hcard ▸ hk
  have con := chart_ratio_continuous H p hp fit
  obtain ⟨h,close⟩ := chart_dyadic_uniform_tolerance H p (chartRatio H) con ep
  refine ⟨h,fun v vp ord => ?_⟩
  let δ := (2:ℝ)⁻¹^h
  have δp : 0<δ := by dsimp [δ]; positivity
  have δ1 : δ≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨u,up,ineq,clip⟩ := chart_adjacent_clip hk v vp ord δ δp δ1
  let w (i : Fin n) := if i∈H then v p/v i else v i/v p
  have wp (i : Fin n) : 0<w i := by dsimp only [w]; split <;> exact div_pos (vp _) (vp _)
  have mc (i) : w i≤1 := by
    by_cases inH : i∈H
    · simp only [w,if_pos inH]
      exact (div_le_one (vp i)).mpr (ord (show i≤p from ((mem_initial_heads _ _).mp inH).le))
    · simp only [w,if_neg inH]
      have pi : p ≤ i := Nat.le_of_not_gt (fun h => inH ((mem_initial_heads _ _).mpr h))
      exact (div_le_one (vp p)).mpr (ord pi)
  have wc : w∈positiveChart H p := by
    refine ⟨⟨⟨fun i => (wp i).le,mc⟩,by simp [w,hp,(vp p).ne'],?_,?_⟩,wp⟩
    · intro i j hi hj le
      simp only [w,if_pos hi,if_pos hj]
      exact div_le_div_of_nonneg_left (vp p).le (vp j) (ord le)
    · intro i j hi hj le
      simp only [w,if_neg hi,if_neg hj]
      exact div_le_div_of_nonneg_right (ord le) (vp p).le
  let t := chartSpectrum H u
  have tp (i) : 0<t i := by
    dsimp only [t,chartSpectrum]
    split <;> first | exact up.2 i | exact inv_pos.mpr (up.2 i)
  have conv : chartSpectrum H w = fun i => (v p)⁻¹*v i := by
    funext i
    by_cases hi : i∈H <;> simp [chartSpectrum,w,hi,div_eq_inv_mul,div_eq_mul_inv,mul_comm]
  have z := close u up.1 w wc.1 ineq
  rw [chart_ratio_positive H p hp fit u up.2,chart_ratio_positive H p hp fit w wp,
    hcard,conv,physical_rho_scale hk.le v vp _ (inv_pos.mpr (vp p))] at z
  exact ⟨t,tp,z,clip⟩

#print axioms chart_attains_physical_infimum
#print axioms chart_physical_dyadic_cap
end
end VolumePaper.FixedEnd
