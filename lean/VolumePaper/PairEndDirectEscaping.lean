import VolumePaper.PairEndBounds
import VolumePaper.FixedEndPlanarGame

namespace VolumePaper.PairEnd
open Filter Finset Matrix VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped Topology

theorem direct_tail_sum {n : ℕ} (hn : 2≤n) (v : Fin n → ℝ) :
    S₂ v=∑ i∈(matchedPositions (Fin.castLEEmb hn))ᶜ,v i := by
  classical
  unfold S₂ tailEv
  rw [←sum_filter]
  congr 1
  ext i
  simp [mem_initial_heads]
  <;> omega

/-- For arbitrary ordered positive spectra, both original physical observables
have the sharp first-order limits under exactly the two direct spectral conditions. -/
theorem direct_first_sufficiency {N : ℕ → ℕ} (hn : ∀ j, 3 ≤ N j)
    (v : ∀ j, Fin (N j) → ℝ) (hv : ∀ j i, 0<v j i) (hs : ∀ j, Antitone (v j))
    (hA : Tendsto (fun j => v j ⟨2,by have := hn j; omega⟩ / S₂ (v j)) atTop (𝓝 0))
    (hH : Tendsto (fun j => S₂ (v j) / v j ⟨1,by have := hn j; omega⟩) atTop (𝓝 0)) :
    Tendsto (fun j => x (v j) 2/S₂ (v j)) atTop (𝓝 (7/3)) ∧
    Tendsto (fun j => y (v j) 2/S₂ (v j)) atTop (𝓝 3) ∧
    Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) := by
  let h2 (j) : 2<N j := hn j
  have sp (i) : 0<S₂ (v i) := by
    rw [direct_tail_sum (h2 i).le]
    have mem : (⟨2,h2 i⟩ : Fin (N i))∈(matchedPositions (Fin.castLEEmb (h2 i).le))ᶜ := by
      rw [mem_compl,mem_initial_heads]; exact lt_irrefl _
    exact (hv i _).trans_le (single_le_sum (fun j _ => (hv i j).le) mem)
  have head (j : Fin 2) : Tendsto (fun i => S₂ (v i) / v i (Fin.castLEEmb (h2 i).le j)) atTop (𝓝 (0:ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hH
      (fun i => div_nonneg (sp i).le (hv i _).le) (fun i => ?_)
    apply div_le_div_of_nonneg_left (sp i).le (hv i _)
    apply hs i
    change j.val≤1
    have := j.isLt
    omega
  obtain ⟨X,Y⟩ := finite_spike_transfer_ordered (r:=2) (k:=2) (by decide) (by decide) N h2
    (fun i => (h2 i).le) v hv hs (fun i => S₂ (v i)) (fun i => direct_tail_sum (h2 i).le _)
    hA (fun _ => 0) head (by simp)
  rw [diagonal_zero,planar_two_design_exact,EReal.toReal_coe] at X
  rw [SpikeEnd.no_finite_spikes_coefficient (by decide : 2≤2+1),
    SpikeEnd.no_finite_spikes_coefficient (by decide : 2≤2)] at Y
  norm_num at X Y
  refine ⟨X,Y,?_⟩
  have R := X.div Y (by norm_num)
  norm_num at R
  apply R.congr
  intro j
  exact div_div_div_cancel_right₀ (sp j).ne' _ _

#print axioms direct_first_sufficiency
end VolumePaper.PairEnd
