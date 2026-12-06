import VolumePaper.FixedEndChartCapFromQE

namespace VolumePaper.FixedEnd
open Finset Set VolumePaper.Model

def physicalChartCapFromQE (E : OneVariableEliminator) (e : EliminatesOneVariable E)
    {n k : ℕ} (hk : k<n) (num : ℤ) (np : 0<num) (den : ℕ) (dp : 0<den) : ℕ :=
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  chartCapFromQE E e H p (fun h => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp h))
    (by simpa [H,matchedPositions] using hk) num np den dp

theorem physical_chart_cap_from_qe_spec (E : OneVariableEliminator) (e : EliminatesOneVariable E)
    {n k : ℕ} (hk : k<n) (num : ℤ) (np : 0<num) (den : ℕ) (dp : 0<den) :
    let h := physicalChartCapFromQE E e hk num np den dp
    ∀ (v : Fin n→ℝ), (∀ i,0<v i) → Antitone v →
      ∃ t : Fin n→ℝ,(∀ i,0<t i) ∧ |rho t k-rho v k|<(num:ℝ)/den ∧
        ∀ i : ℕ,∀ hn : i+1<n,
          t ⟨i+1,hn⟩/t ⟨i,by omega⟩=max ((2:ℝ)⁻¹^h) (v ⟨i+1,hn⟩/v ⟨i,by omega⟩) := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  have hp : p∉H := fun h => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp h)
  have hcard : H.card=k := by simp [H,matchedPositions]
  have fit : H.card<n := hcard ▸ hk
  have close := chart_cap_from_qe_spec E e H p hp fit num np den dp
  dsimp only
  let h := physicalChartCapFromQE E e hk num np den dp
  intro v vp ord
  let δ := (2:ℝ)⁻¹^h
  have δp : 0<δ := by dsimp [δ]; positivity
  have δ1 : δ≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨u,up,ineq,clip⟩ := chart_adjacent_clip hk v vp ord δ δp δ1
  let w (i : Fin n) := if i∈H then v p/v i else v i/v p
  have wp (i : Fin n) : 0<w i := by dsimp only [w]; split <;> exact div_pos (vp _) (vp _)
  have mc (i : Fin n) : w i≤1 := by
    by_cases inH : i∈H
    · simp only [w,if_pos inH]
      exact (div_le_one (vp i)).mpr (ord (show i≤p from ((mem_initial_heads _ _).mp inH).le))
    · simp only [w,if_neg inH]
      have pi : p ≤ i := Nat.le_of_not_gt (fun h => inH ((mem_initial_heads _ _).mpr h))
      exact (div_le_one (vp p)).mpr (ord pi)
  have wc : w∈positiveChart H p := by
    refine ⟨⟨⟨fun i => (wp i).le,mc⟩,by simp [w,(vp p).ne'],?_,?_⟩,wp⟩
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
    by_cases hi : i∈H <;> simp [chartSpectrum,w,hi,div_eq_inv_mul,mul_comm]
  have z := close u up.1 w wc.1 ineq
  rw [chart_ratio_positive H p hp fit u up.2,chart_ratio_positive H p hp fit w wp,
    hcard,conv,physical_rho_scale hk.le v vp _ (inv_pos.mpr (vp p))] at z
  exact ⟨t,tp,z,clip⟩

#print axioms physical_chart_cap_from_qe_spec
end VolumePaper.FixedEnd
