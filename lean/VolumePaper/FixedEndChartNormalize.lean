import VolumePaper.FixedEndChartTopology
import VolumePaper.FixedEndDirectOriginal

namespace VolumePaper.FixedEnd
open Matrix Finset Set VolumePaper.Model
noncomputable section

theorem chart_all_positive_ratios {n k : ℕ} (hk : k<n) :
    let H := matchedPositions (Fin.castLEEmb hk.le)
    let p : Fin n := ⟨k,hk⟩
    (fun w => rho (chartSpectrum H w) k) '' positiveChart H p =
      {z | ∃ a : Fin n→ℝ,(∀ i,0<a i) ∧ z=rho a k} := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨chartSpectrum H w,fun i => ?_,rfl⟩
    have ww := hw.2 i
    unfold chartSpectrum
    split <;> first | exact ww | exact inv_pos.mpr ww
  · rintro ⟨a,ha,rfl⟩
    let σ := Tuple.sort (fun i => -a i)
    let v := a ∘ σ
    have vn : Antitone v := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -a i) h)
    let s := (v p)⁻¹
    have sp : 0<s := inv_pos.mpr (ha _)
    let u i := s*v i
    have up (i : Fin n) : 0<u i := mul_pos sp (ha _)
    have us : Antitone u := fun _ _ le => mul_le_mul_of_nonneg_left (vn le) sp.le
    have ut : u p=1 := inv_mul_cancel₀ (ha _).ne'
    let w i := if i∈H then (u i)⁻¹ else u i
    have wp i : 0<w i := by
      unfold w
      split <;> first | exact up i | exact inv_pos.mpr (up i)
    have col : p∉H := fun h => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp h)
    have less i : w i≤1 := by
      by_cases hi : i∈H
      · have e : i≤p := ((mem_initial_heads _ i).mp hi).le
        have f : 1≤u i := ut ▸ us e
        simp only [w,if_pos hi]
        exact inv_le_one_of_one_le₀ f
      · have e : p ≤ i := Nat.le_of_not_gt (fun h => hi ((mem_initial_heads _ i).mpr h))
        simp only [w,if_neg hi]
        simpa only [ut] using us e
    have chart : w∈positiveChart H p := by
      refine ⟨⟨⟨fun i => (wp i).le,less⟩,by simp [w,col,ut],?_,?_⟩,wp⟩
      · intro i j hi hj order
        simp only [w,if_pos hi,if_pos hj]
        exact inv_anti₀ (up _) (us order)
      · intro i j hi hj order
        simp only [w,if_neg hi,if_neg hj]
        exact us order
    have converted : chartSpectrum H w=u := by
      funext i
      by_cases hi : i∈H <;> simp [chartSpectrum,w,hi]
    refine ⟨w,chart,?_⟩
    change rho (chartSpectrum H w) k=rho a k
    rw [converted,physical_rho_scale hk.le v (fun _ => ha _) s sp,
      VolumePaper.PairEnd.rho_permute]

#print axioms chart_all_positive_ratios

end
end VolumePaper.FixedEnd
