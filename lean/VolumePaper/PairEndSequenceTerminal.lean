import VolumePaper.PairEndProfileTerminal
import VolumePaper.PairEndReserveDimensions

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

private theorem low_sequence_large {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hN : ∀j,9≤k j+2)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ho : ∀j,Antitone (w j))
    {L : ℝ} (hL : L≤2/3) (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L)) :
    L=2/3 ∧ Tendsto (fun j => w j 0) atTop (𝓝 (1/2)) ∧ Tendsto (fun j => w j 1) atTop (𝓝 (1/2)) := by
  let N j := k j+2
  obtain ⟨R,D,hn,hD,hR,hDg,hshare⟩ := reserve_dimensions N
    (tendsto_atTop_mono (fun j => show k j≤N j by dsimp [N]; omega) hk) hN
  let U := Set.Icc (0:ℝ) 1
  let m (j : ℕ) := ∑i,reserveSlice (w j) (R j) (D j) (hn j) i
  let E (j : ℕ) := elementary (w j) 2
  have hh j := slice_prefix_estimates (hn j) (hD j) (w j) (hw j) (hs j) (ho j)
  let v (j : ℕ) : (Fin 3 → U) × U × U :=
    (fun i => ⟨leadingThree (w j) (by have := hN j; omega) i,(hw j _).le,
      by rw [←hs j]; exact single_le_sum (fun z _ => (hw j z).le) (mem_univ _)⟩,
    ⟨m j,(hh j).2.1,(hh j).2.2.1⟩,⟨E j,(hh j).2.2.2.1,(hh j).2.2.2.2.1⟩)
  have extract (ns : ℕ→ℕ) (hns : Tendsto ns atTop atTop) : ∃φ : ℕ→ℕ,
      L=2/3 ∧ Tendsto (fun j => (w (ns (φ j)) 0,w (ns (φ j)) 1)) atTop (𝓝 ((1/2:ℝ),(1/2:ℝ))) := by
    obtain ⟨A,φ,hφ,hl⟩ := CompactSpace.tendsto_subseq (fun j => v (ns j))
    let J := ns ∘ φ
    have hJ : Tendsto J atTop atTop := hns.comp hφ.tendsto_atTop
    have h (i : Fin 3) : Tendsto (fun j => leadingThree (w (J j)) (by have := hN (J j); omega) i) atTop (𝓝 (A.1 i:ℝ)) := by
      have hc : Continuous (fun z : (Fin 3 → U) × U × U => (z.1 i:ℝ)) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
      exact hc.continuousAt.tendsto.comp hl
    have hW : Tendsto (fun j => m (J j)) atTop (𝓝 (A.2.1:ℝ)) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt.tendsto.comp hl
    have hE : Tendsto (fun j => E (J j)) atTop (𝓝 (A.2.2:ℝ)) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hl
    obtain ⟨h₀,h₁,hEq⟩ := low_profile_terminal (hk.comp hJ) (fun j => hn (J j)) (fun j => hD (J j))
      (hDg.comp hJ) (hR.comp hJ) (hshare.comp hJ) (fun j => w (J j)) (fun j => hw (J j))
      (fun j => hs (J j)) (fun j => ho (J j)) (fun i => (A.1 i:ℝ)) hL h hW (hρ.comp hJ) hE
    have h0 := h 0
    have h1 := h 1
    rw [h₀] at h0
    rw [h₁] at h1
    exact ⟨φ,hEq,h0.prodMk_nhds h1⟩
  obtain ⟨_,hL',_⟩ := extract id tendsto_id
  have pair : Tendsto (fun j => (w j 0,w j 1)) atTop (𝓝 ((1/2:ℝ),(1/2:ℝ))) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨φ,_,hφ⟩ := extract ns hns
    exact ⟨φ,hφ⟩
  exact ⟨hL',continuous_fst.continuousAt.tendsto.comp pair,continuous_snd.continuousAt.tendsto.comp pair⟩

/-- Every subsequential limit at most two thirds equals two thirds. Both
largest normalized inverse weights must then converge to one half, without
any concentration hypothesis on the spectrum. -/
theorem inverse_low_sequence_terminal {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ho : ∀j,Antitone (w j))
    {L : ℝ} (hL : L≤2/3) (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L)) :
    L=2/3 ∧ Tendsto (fun j => w j 0) atTop (𝓝 (1/2)) ∧ Tendsto (fun j => w j 1) atTop (𝓝 (1/2)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hk.eventually_ge_atTop 7)
  let J (j : ℕ) := j+M
  have hJ : Tendsto J atTop atTop := tendsto_add_atTop_nat M
  have n (j : ℕ) : 9≤k (J j)+2 := by have := hM (j+M) (by omega); dsimp [J]; omega
  obtain ⟨eq,h0,h1⟩ := low_sequence_large (hk.comp hJ) n (fun j => w (J j)) (fun j => hw (J j))
    (fun j => hs (J j)) (fun j => ho (J j)) hL (hρ.comp hJ)
  exact ⟨eq,(tendsto_add_atTop_iff_nat M).mp h0,(tendsto_add_atTop_iff_nat M).mp h1⟩

theorem inverse_rigidity_iff {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ho : ∀j,Antitone (w j)) :
    Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3)) ↔
    Tendsto (fun j => w j 0) atTop (𝓝 (1/2)) ∧ Tendsto (fun j => w j 1) atTop (𝓝 (1/2)) := by
  refine ⟨fun h => (inverse_low_sequence_terminal hk w hw hs ho le_rfl h).2,?_⟩
  rintro ⟨h0,h1⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hk.eventually_ge_atTop 7)
  let J (j : ℕ) := j+M
  have hJ : Tendsto J atTop atTop := tendsto_add_atTop_nat M
  apply (tendsto_add_atTop_iff_nat M).mp
  exact inverse_equal_atoms_sufficient (hk.comp hJ) (fun j => by have := hM (j+M) (by omega); dsimp [J]; omega)
    (fun j => w (J j)) (fun j => hw (J j)) (fun j => hs (J j)) (fun j => ho (J j)) (h0.comp hJ) (h1.comp hJ)

end VolumePaper.PairEnd
