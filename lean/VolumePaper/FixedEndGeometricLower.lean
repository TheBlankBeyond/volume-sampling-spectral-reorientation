import VolumePaper.FixedEndActualPacks
import VolumePaper.FixedEndGroupedLimit
import VolumePaper.FixedEndHomogeneity
import VolumePaper.FixedEndDomain
import VolumePaper.FixedEndRealGame
import VolumePaper.FixedEndDesignBound

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- The geometric lower inequality of Appendix A.1 for actual arbitrary
ordered positive spectra. All prescribed tail weights are used. -/
theorem finite_spike_geometric_lower {r k : ℕ} (n : ℕ → ℕ) (hrn : ∀ i, r≤n i) (hk : ∀ i,k≤n i)
    (ev : ∀ i, Fin (n i) → ℝ) (hv : ∀ i j, 0<ev i j) (hs : ∀ i, Antitone (ev i))
    (S : ℕ → ℝ) (hS : ∀ i, S i=∑ j∈(matchedPositions (Fin.castLEEmb (hrn i)))ᶜ, ev i j)
    (hSp : ∀ i, 0<S i) (A : ℕ → ℝ) (hA : Tendsto A atTop (𝓝 0))
    (hcap : ∀ i j, j∈(matchedPositions (Fin.castLEEmb (hrn i)))ᶜ → ev i j/S i≤A i)
    (a : Fin r → ℝ) (ha : ∀ j, Tendsto (fun i => S i/ev i (Fin.castLEEmb (hrn i) j)) atTop (𝓝 (a j)))
    (C η : ℝ) (hC : (C:EReal)<extendedDesign k (diagonal a)) (hη : 0<η) :
    ∀ᶠ i in atTop, 1+C-η≤x (ev i) k/S i := by
  obtain ⟨m,p,W,iso,cost⟩ := extended_design_lower_witness (diagonal a) C hC
  have hrm := support_dimension p W iso
  let head (i : ℕ) := Fin.castLEEmb (hrn i)
  let T (i : ℕ) := (matchedPositions (head i))ᶜ
  let v (i) (j : Fin (n i)) := ev i j/S i
  have pos i j : 0<v i j := div_pos (hv i j) (hSp i)
  have order i : Antitone (v i) := fun j l h => div_le_div_of_nonneg_right (hs i h) (hSp i).le
  have mass (i) : ∑ j∈T i, v i j=1 := by simp only [v,←sum_div,show ∑ j∈T i,ev i j=S i from (hS i).symm,div_self (hSp i).ne']
  have nneg (i) : 0≤A i := by
    by_contra! h
    have empty : T i=∅ := eq_empty_iff_forall_notMem.mpr (fun j hj => (pos i j).not_ge ((hcap i j hj).trans h.le))
    have H := mass i
    simp [empty] at H
  have growth := tail_dimension_grows n v T mass A hA hcap
  obtain ⟨N,hN⟩ := eventually_atTop.mp (growth (eventually_ge_atTop m))
  let σ (i : ℕ) := N+i
  have hiN i : m≤n (σ i) := (hN (σ i) (by dsimp [σ]; omega)).trans
    ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have hiσ : Tendsto σ atTop atTop := tendsto_atTop_mono (fun i => by dsimp [σ]; omega) tendsto_id
  choose d f hF hsort hload using fun i => pack_initial_spectrum hrm (hiN i)
    (v (σ i)) (pos _) (order _) p (fun j => (iso.positive j).le) iso.mass (A (σ i)) (nneg _)
    (hcap _) (mass _)
  let idx := Fin.castLEEmb hrm
  have ef i : pileHeadEmbedding (f i) idx=head (σ i) := hF i
  have hloadlim j : Tendsto (fun i => ∑ t : Fin (d i j), v (σ i) (f i (.inr ⟨j,t⟩))) atTop (𝓝 (p j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun i => norm_nonneg _)
    · intro i; simpa only [Real.norm_eq_abs] using hload i j
    · simpa using (tendsto_const_nhds (x := 1+(m:ℝ))).mul (hA.comp hiσ)
  have Dpos : (diagonal a).PosSemidef := posSemidef_diagonal_iff.mpr
    (fun j => ge_of_tendsto' (ha j) (fun i => (div_pos (hSp i) (hv i _)).le))
  have Dlim : Tendsto (fun i => (diagonal (v (σ i) ∘ pileHeadEmbedding (f i) idx))⁻¹) atTop (𝓝 (diagonal a)) := by
    have ee i : (diagonal (v (σ i) ∘ pileHeadEmbedding (f i) idx))⁻¹=
        diagonal (fun j => S (σ i)/ev (σ i) (head (σ i) j)) := by
      apply Matrix.inv_eq_right_inv
      rw [ef,diagonal_mul_diagonal,← diagonal_one]
      apply congrArg diagonal
      funext j
      change ev (σ i) _/S (σ i)*(S (σ i)/ev (σ i) _)=1
      field_simp [(hSp _).ne',(hv _ _).ne']
    simp_rw [ee]
    exact continuous_id.matrix_diagonal.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun j => (ha j).comp hiσ))
  have cap' (i : ℕ) (j : Fin (n (σ i))) (hj : j∈(matchedPositions (pileHeadEmbedding (f i) idx))ᶜ) : v (σ i) j≤A (σ i) := by
    rw [ef i] at hj
    exact hcap _ j hj
  have mass' (i : ℕ) : ∑ j∈(matchedPositions (pileHeadEmbedding (f i) idx))ᶜ, v (σ i) j=1 := by
    rw [ef i]; exact mass (σ i)
  have result := grouped_law_geometric_lower (fun i => n (σ i)) (fun i => hk (σ i)) d f idx
    (fun i => v (σ i)) (fun i => pos (σ i)) (A ∘ σ) (fun i => nneg (σ i)) (hA.comp hiσ)
    cap' hsort mass' W p iso hloadlim
    (diagonal a) Dpos Dlim C η hη cost
  obtain ⟨M,hM⟩ := eventually_atTop.mp result
  filter_upwards [eventually_ge_atTop (N+M)] with j hj
  have back := hM (j-N) (by omega)
  change 1+C-η≤x (v (σ (j-N))) k at back
  rw [show σ (j-N)=j by dsimp [σ]; omega] at back
  have scale := physical_maximin_scale (hk j) (ev j) (hv j) (S j)⁻¹ (inv_pos.mpr (hSp j))
  have xr : x (v j) k=x (ev j) k/S j := by simpa [v,div_eq_mul_inv,mul_comm] using scale
  rwa [xr] at back

end
end VolumePaper.FixedEnd
