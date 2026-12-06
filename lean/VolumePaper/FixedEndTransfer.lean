import VolumePaper.FixedEndGeometricLower
import VolumePaper.SpikeEndMean

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.SpikeEnd
open scoped BigOperators Topology Classical
noncomputable section

/-- Proposition A.1, both limits in the original physical observables for
arbitrary fixed head rank and selection count. The finite real design game
assigns infinite loss to singular words before taking its finite value.
The factor-coefficient convention omits negative factorials. -/
theorem finite_spike_transfer {r k : ℕ} (hr : 0<r) (_hk : 0<k) (n : ℕ → ℕ)
    (hrn : ∀ i,r≤n i) (hkn : ∀ i,k≤n i) (ev : ∀ i, Fin (n i) → ℝ)
    (hv : ∀ i j,0<ev i j) (hs : ∀ i, Antitone (ev i))
    (S : ℕ → ℝ) (hS : ∀ i,S i=∑ j∈(matchedPositions (Fin.castLEEmb (hrn i)))ᶜ, ev i j)
    (hSp : ∀ i,0<S i) (A : ℕ → ℝ) (hA : Tendsto A atTop (𝓝 0))
    (hcap : ∀ i j, j∈(matchedPositions (Fin.castLEEmb (hrn i)))ᶜ → ev i j/S i≤A i)
    (a : Fin r → ℝ) (ha : ∀ j, Tendsto (fun i => S i/ev i (Fin.castLEEmb (hrn i) j)) atTop (𝓝 (a j)))
    (hker : (univ.filter fun j => a j=0).card≤k) :
    Tendsto (fun i => x (ev i) k/S i) atTop (𝓝 (1+(extendedDesign k (diagonal a)).toReal)) ∧
    Tendsto (fun i => y (ev i) k/S i) atTop
      (𝓝 (((k:ℝ)+1)*spikeCoefficient a (k+1)/spikeCoefficient a k)) := by
  let Γ := (extendedDesign k (diagonal a)).toReal
  have hnon j : 0≤a j := ge_of_tendsto' (ha j) (fun i => (div_pos (hSp i) (hv i _)).le)
  obtain ⟨R,hR⟩ := extended_design_finite hr a hnon hker
  have hreal : (Γ:EReal)=extendedDesign k (diagonal a) := extended_design_real_of_bound _ hR
  constructor
  · apply tendsto_order.mpr
    constructor
    · intro b hb
      change b<1+Γ at hb
      let z := (1+Γ-b)/3
      have hz : 0<z := by dsimp [z]; linarith
      have hC : (↑(Γ-z):EReal)<extendedDesign k (diagonal a) := by rw [←hreal]; exact EReal.coe_lt_coe (by linarith)
      have h := finite_spike_geometric_lower n hrn hkn ev hv hs S hS hSp A hA hcap a ha (Γ-z) z hC hz
      filter_upwards [h] with i hi
      dsimp only [z] at hi
      linarith
    · intro b hb
      change 1+Γ<b at hb
      let z := (b-(1+Γ))/3
      have hz : 0<z := by dsimp [z]; linarith
      have hC : extendedDesign k (diagonal a)<(↑(Γ+z):EReal) := by rw [←hreal]; exact EReal.coe_lt_coe (by linarith)
      have h := finite_spike_geometric_upper n hkn ev (fun i => Fin.castLEEmb (hrn i)) hv S hS hSp A hA hcap a ha (Γ+z) z hC hz
      filter_upwards [h] with i hi
      dsimp only [z] at hi
      linarith
  · exact finite_spike_volume_mean n ev (fun i => Fin.castLEEmb (hrn i)) hv S hS hSp A hA hcap a ha hker

/-- On ordered spectra, the single ratio of the first tail weight to its
total mass is the entire diffuseness hypothesis, as in the manuscript. -/
theorem finite_spike_transfer_ordered {r k : ℕ} (hr : 0<r) (hk : 0<k) (n : ℕ → ℕ)
    (hrn : ∀ i,r<n i) (hkn : ∀ i,k≤n i) (ev : ∀ i, Fin (n i) → ℝ)
    (hv : ∀ i j,0<ev i j) (hs : ∀ i, Antitone (ev i))
    (S : ℕ → ℝ) (hS : ∀ i,S i=∑ j∈(matchedPositions (Fin.castLEEmb (hrn i).le))ᶜ, ev i j)
    (hfirst : Tendsto (fun i => ev i ⟨r,hrn i⟩/S i) atTop (𝓝 0))
    (a : Fin r → ℝ) (ha : ∀ j,Tendsto (fun i => S i/ev i (Fin.castLEEmb (hrn i).le j)) atTop (𝓝 (a j)))
    (hker : (univ.filter fun j => a j=0).card≤k) :
    Tendsto (fun i => x (ev i) k/S i) atTop (𝓝 (1+(extendedDesign k (diagonal a)).toReal)) ∧
    Tendsto (fun i => y (ev i) k/S i) atTop
      (𝓝 (((k:ℝ)+1)*spikeCoefficient a (k+1)/spikeCoefficient a k)) := by
  have hp i : 0<S i := by
    rw [hS i]
    have hj : (⟨r,hrn i⟩ : Fin (n i))∈(matchedPositions (Fin.castLEEmb (hrn i).le))ᶜ := by
      rw [mem_compl,mem_initial_heads]; exact lt_irrefl _
    exact (hv i _).trans_le (single_le_sum (fun j _ => (hv i j).le) hj)
  apply finite_spike_transfer hr hk n (fun i => (hrn i).le) hkn ev hv hs S hS hp _ hfirst _ a ha hker
  intro i j hj
  have h : r≤j.val := le_of_not_gt (fun h => (mem_compl.mp hj) ((mem_initial_heads _ _).mpr h))
  exact div_le_div_of_nonneg_right (hs i (show (⟨r,hrn i⟩ : Fin (n i))≤j from h)) (hp i).le

end
end VolumePaper.FixedEnd
