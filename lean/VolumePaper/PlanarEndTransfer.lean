import VolumePaper.FixedEndTransfer
import VolumePaper.SpikeEndTwo
import VolumePaper.FixedEndPlanarUpper

namespace VolumePaper.PlanarSpikeEnd
open Filter Finset Matrix VolumePaper.Model VolumePaper.FixedEnd
open scoped Topology

/-- Exact physical ordered-spectrum transfer for two escaping heads.
The only remaining input at this stage is the value of the planar design
game. No relative bound on the two dominant eigenvalues is required. -/
theorem two_spike_ratio_of_design {k : ℕ} (hk : 2≤k) (n : ℕ → ℕ)
    (hn : ∀ i,2<n i) (hkn : ∀ i,k≤n i) (v : ∀ i, Fin (n i) → ℝ)
    (hv : ∀ i j,0<v i j) (order : ∀ i,Antitone (v i)) (S : ℕ → ℝ)
    (hS : ∀ i,S i=∑ j∈(matchedPositions (Fin.castLEEmb (hn i).le))ᶜ,v i j)
    (hlarge : Tendsto (fun i => v i ⟨1,by have := hn i; omega⟩ / S i) atTop atTop)
    (hdiff : Tendsto (fun i => v i ⟨2,hn i⟩ / S i) atTop (𝓝 0))
    (design : extendedDesign k (diagonal (fun _ : Fin 2 => (0:ℝ))) =
      ((2*(k:ℝ)/((k:ℝ)^2-1):ℝ):EReal)) :
    Tendsto (fun i => rho (v i) k) atTop (𝓝 (1-2/((k:ℝ)+1)^2)) := by
  let e (i : ℕ) : Fin 2 ↪ Fin (n i) := Fin.castLEEmb (hn i).le
  have es i : S i=∑ j∈(univ.map (e i))ᶜ,v i j := hS i
  have hSp i : 0<S i := by
    rw [es]
    have mem : (⟨2,hn i⟩ : Fin (n i))∈(univ.map (e i))ᶜ := by
      rw [mem_compl]
      intro h
      obtain ⟨j,_,ej⟩ := mem_map.mp h
      have eq := congrArg Fin.val ej
      change j.val=2 at eq
      have := j.isLt
      omega
    exact (hv i _).trans_le (single_le_sum (fun j _ => (hv i j).le) mem)
  have r₁ : Tendsto (fun i => S i/v i (e i 1)) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp hlarge).congr
    intro i
    change (v i (e i 1) / S i)⁻¹=_
    rw [inv_div]
  have r (j : Fin 2) : Tendsto (fun i => S i/v i (e i j)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r₁
      (fun i => div_nonneg (hSp i).le (hv i _).le) (fun i => ?_)
    apply div_le_div_of_nonneg_left (hSp i).le (hv i _)
    apply order i
    change j.val≤1
    have := j.isLt
    omega
  have ker : (univ.filter fun _ : Fin 2 => (0:ℝ)=0).card≤k := by simpa using hk
  have xlim := (finite_spike_transfer_ordered (r:=2) (by decide) (by omega) n hn hkn v hv order
    S hS hdiff (fun _ => 0) r ker).1
  rw [design,EReal.toReal_coe] at xlim
  have hi (i : ℕ) (j : Fin (n i)) (hj : j ∈ (univ.map (e i))ᶜ) : 2≤j.val := by
    by_contra! bad
    exact (mem_compl.mp hj) (mem_map.mpr ⟨⟨j.val,bad⟩,mem_univ _,Fin.ext rfl⟩)
  have ylim := SpikeEnd.two_spike_physical_mean hk n v e hv S es hSp _ hdiff
    (fun i j hj => div_le_div_of_nonneg_right (order i (hi i j hj)) (hSp i).le) r
  have k₂ : (2:ℝ)≤k := by exact_mod_cast hk
  have kn : (k:ℝ)-1≠0 := by linarith
  have kp : (k:ℝ)+1≠0 := by linarith
  have den : ((k:ℝ)+1)/((k:ℝ)-1)≠0 := div_ne_zero kp kn
  have h := xlim.div ylim den
  have hf : (1+2*(k:ℝ)/((k:ℝ)^2-1))/(((k:ℝ)+1)/((k:ℝ)-1)) =
      1-2/((k:ℝ)+1)^2 := by
    rw [show (k:ℝ)^2-1=((k:ℝ)-1)*((k:ℝ)+1) by ring]
    field_simp [kn,kp]
    <;> ring
  rw [hf] at h
  apply h.congr
  intro i
  change (x (v i) k/S i)/(y (v i) k/S i)=rho (v i) k
  rw [rho, div_div_div_cancel_right₀ (hSp i).ne']

#print axioms two_spike_ratio_of_design

/-- Theorem 9.1 for arbitrary positive ordered spectra. -/
theorem two_escaping_eigenvalues {k : ℕ} (hk : 2≤k) (n : ℕ → ℕ)
    (hn : ∀ i,2<n i) (hkn : ∀ i,k<n i) (v : ∀ i, Fin (n i) → ℝ)
    (hv : ∀ i j,0<v i j) (order : ∀ i,Antitone (v i)) (S : ℕ → ℝ)
    (hS : ∀ i,S i=∑ j∈(matchedPositions (Fin.castLEEmb (hn i).le))ᶜ,v i j)
    (hlarge : Tendsto (fun i => v i ⟨1,by have := hn i; omega⟩ / S i) atTop atTop)
    (hdiff : Tendsto (fun i => v i ⟨2,hn i⟩ / S i) atTop (𝓝 0)) :
    Tendsto (fun i => rho (v i) k) atTop (𝓝 (1-2/((k:ℝ)+1)^2)) :=
  two_spike_ratio_of_design hk n hn (fun i => (hkn i).le) v hv order S hS hlarge hdiff
    (by simpa only [Matrix.diagonal_zero] using planar_design_exact hk)

#print axioms two_escaping_eigenvalues
end VolumePaper.PlanarSpikeEnd
