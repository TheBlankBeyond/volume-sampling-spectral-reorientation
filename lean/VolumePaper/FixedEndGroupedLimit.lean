import VolumePaper.FixedEndSelectedDesign
import VolumePaper.FixedEndGeometricUpper
import VolumePaper.UniversalHarmonic

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Topology Classical
noncomputable section

/-- Geometric lower comparison for one fixed isotropic law and sequences
of exact labeled physical pile spectra. This quantifies over all physical
selections and places the result in the original orientation maximin. -/
theorem grouped_law_geometric_lower {ι : Type*} {l : Filter ι} {r m k : ℕ}
    (n : ι → ℕ) (hk : ∀ i, k≤n i) (d : ι → Fin m → ℕ)
    (f : ∀ i, (Fin m ⊕ (Σ j, Fin (d i j))) ≃ Fin (n i))
    (idx : Fin r ↪ Fin m) (ev : ∀ i, Fin (n i) → ℝ) (hv : ∀ i j, 0<ev i j)
    (b : ι → ℝ) (hb : ∀ i, 0≤b i) (hB : Tendsto b l (𝓝 0))
    (hcap : ∀ i j, j∈(matchedPositions (pileHeadEmbedding (f i) idx))ᶜ → ev i j≤b i)
    (hs : ∀ i g, Antitone (fun j : Fin (d i g) => ev i (f i (.inr ⟨g,j⟩))))
    (hmass : ∀ i, ∑ j ∈ (matchedPositions (pileHeadEmbedding (f i) idx))ᶜ, ev i j=1)
    (W : RMat m r) (p : Fin m → ℝ) (hp : Isotropic p W)
    (ht : ∀ g, Tendsto (fun i => ∑ j : Fin (d i g), ev i (f i (.inr ⟨g,j⟩))) l (𝓝 (p g)))
    (D : Square r) (hD : D.PosSemidef)
    (hprior : Tendsto (fun i => (diagonal (ev i ∘ pileHeadEmbedding (f i) idx))⁻¹) l (𝓝 D))
    (C η : ℝ) (hη : 0<η)
    (hc : ∀ w : Fin k → Fin m, let X := W.submatrix w id
      (D+Xᵀ*X).PosDef → C<(D+Xᵀ*X)⁻¹.trace) :
    ∀ᶠ i in l, 1+C-η≤x (ev i) k := by
  let load (i) (g : Fin m) := ∑ j : Fin (d i g), ev i (f i (.inr ⟨g,j⟩))
  let V : RMat m r := fun j a => Real.sqrt (p j)*W j a
  let Dn (i) := (diagonal (ev i ∘ pileHeadEmbedding (f i) idx))⁻¹
  have hDn (i) : (Dn i).PosDef := (posDef_diagonal_iff.mpr (fun j => hv i (pileHeadEmbedding (f i) idx j))).inv
  have scores := pile_pattern_limit W p hp.positive D hD Dn hprior (Eventually.of_forall hDn)
    load ht b hB C hc
  have k0 : Tendsto (fun i => (k:ℝ)*b i) l (𝓝 0) := by simpa using (tendsto_const_nhds (x := (k:ℝ))).mul hB
  have room : ∀ᶠ i in l, ∀ j, (k:ℝ)*b i<load i j := Filter.eventually_all.mpr
    (fun j => k0.eventually_lt (ht j) (hp.positive j))
  filter_upwards [scores,room,k0.eventually_lt_const hη] with i hscores hroom hsmall
  let E := (VolumePaper.MultiEnd.pileAxes (d i)).symm.trans (f i)
  obtain ⟨O,ho,hfull⟩ := physical_protective_orbit (d i) E (f i) idx V (law_signal_parseval W p hp)
    (ev i) (hv i) (b i) (hb i) (hcap i) (hs i) hroom
  apply x_lower_of_orientation (hk i) _ (hv i) O ho
  intro I hI
  obtain ⟨w,hw⟩ := selected_pile_word E I hI
  have den (j) : 0<load i j-((wordCount w j:ℝ)-1)*b i := by
    have hc' : wordCount w j≤k := (card_le_univ _).trans_eq (Fintype.card_fin k)
    have hck : (wordCount w j:ℝ)≤k := by exact_mod_cast hc'
    exact sub_pos.mpr ((mul_le_mul_of_nonneg_right (show (wordCount w j:ℝ)-1≤k by linarith) (hb i)).trans_lt (hroom j))
  have val := selected_pile_information E I w hw W p (load i) hp.positive (b i) den
  have low := hfull I hI
  change (∑ j∈(matchedPositions (pileHeadEmbedding (f i) idx))ᶜ, ev i j)-(k:ℝ)*b i+
    (Dn i+(activePileRows E I V)ᵀ*(diagonal (pileFloor E I (load i) (b i)))⁻¹*
      activePileRows E I V)⁻¹.trace≤_ at low
  rw [hmass i,val] at low
  have h := hscores w
  dsimp only at h
  linarith

end
end VolumePaper.FixedEnd
