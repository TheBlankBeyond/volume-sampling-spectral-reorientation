import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model
open scoped Topology BigOperators

theorem descending_elementary_bounds {k : ℕ} (w : Fin (k+2) → ℝ) (hw : ∀i,0<w i)
    (hs : ∑i,w i=1) (ho : Antitone w) :
    let e := elementary w 2
    let R := rho (fun i => (w i)⁻¹) k
    max (1-w 0) (w 0)≤R ∧ 2*e≤R ∧ e≤R*(1-w 0) := by
  let v := w ∘ Fin.revPerm
  have hv i : 0<v i := hw _
  have hS : ∑i,v i=1 := (Equiv.sum_comp Fin.revPerm w).trans hs
  have ord : Monotone v := fun i j h => ho (Fin.rev_le_rev.mpr h)
  have he : elementary v 2=elementary w 2 := universal_elementary_permute Fin.revPerm w 2
  have hR : rho (fun i => (v i)⁻¹) k=rho (fun i => (w i)⁻¹) k :=
    rho_permute (fun i => (w i)⁻¹) Fin.revPerm k
  have hf := inverse_largest_weight_lower v hv hS ord
  have HH := ExpansionPairs.inverse_pair_elementary_orientations v hv ord hS
  have hl : v (Fin.last (k+1))=w 0 := by simp [v]
  dsimp only at hf HH
  rw [hl,hR] at hf
  rw [hl,he,hR] at HH
  let e := elementary w 2
  let R := rho (fun i => (w i)⁻¹) k
  have hpos := universal_elementary_positive (show 2≤k+2 by omega) w hw
  have hK : 0<(k:ℝ)+1 := by positivity
  have h₀ : 0<1-w 0 := by
    have h := hs
    rw [Fin.sum_univ_succ] at h
    have hh := sum_pos (s:=(univ : Finset (Fin (k+1)))) (fun i _ => hw i.succ) univ_nonempty
    linarith only [hh,h]
  have factor : 0≤e/((k:ℝ)+1) := div_nonneg hpos.le hK.le
  have L := (mul_le_mul_of_nonneg_right (le_max_left ..) factor).trans HH
  have H := (mul_le_mul_of_nonneg_right (le_max_right ..) factor).trans HH
  refine ⟨hf,?_,?_⟩
  · apply le_trans _ L
    change 2*e≤2*((k:ℝ)+2)*(e/((k:ℝ)+1))
    field_simp
    linarith only [hpos]
  · apply (div_le_iff₀ h₀).mp
    apply le_trans _ H
    change e/(1-w 0)≤(((k:ℝ)+1)/(1-w 0)+(w 0)⁻¹)*(e/((k:ℝ)+1))
    calc
      _ = (((k:ℝ)+1)/(1-w 0))*(e/((k:ℝ)+1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr (hw 0).le)) factor

end VolumePaper.PairEnd
