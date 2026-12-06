import VolumePaper.PairEndConcentrationRigidity
import VolumePaper.FixedEndHomogeneity

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- Normalized inverse weights in decreasing order for an arbitrary
positive spectrum supplied in its original order and scale. -/
noncomputable def orderedInverse {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :=
  (v (Tuple.sort v i))⁻¹/(∑j,(v j)⁻¹)

theorem ordered_inverse_representation {k : ℕ} (v : Fin (k+2) → ℝ) (hv : ∀i,0<v i) :
    (∀i,0<orderedInverse v i) ∧ (∑i,orderedInverse v i)=1 ∧ Antitone (orderedInverse v) ∧
    rho (fun i => (orderedInverse v i)⁻¹) k=rho v k := by
  let S := ∑j,(v j)⁻¹
  let z := v ∘ Tuple.sort v
  have hS : 0<S := sum_pos (fun i _ => inv_pos.mpr (hv i)) univ_nonempty
  have hz i : 0<z i := hv _
  refine ⟨fun i => div_pos (inv_pos.mpr (hv _)) hS,?_,?_,?_⟩
  · rw [show (fun i => orderedInverse v i)=(fun i => (v (Tuple.sort v i))⁻¹/S) from rfl,
      ←sum_div,Equiv.sum_comp (Tuple.sort v) (fun i => (v i)⁻¹)]
    exact div_self hS.ne'
  · intro i j hij
    exact div_le_div_of_nonneg_right (inv_anti₀ (hv _) (Tuple.monotone_sort v hij)) hS.le
  · have rep : (fun i => (orderedInverse v i)⁻¹)=fun i => S*z i := by
      funext i
      change ((z i)⁻¹/S)⁻¹=_
      simp [div_eq_mul_inv,mul_comm]
    have mean : y (fun i => S*z i) k=S*y z k := by
      rw [y,universal_elementary_scale,universal_elementary_scale,pow_succ,y]
      have h := universal_elementary_positive (show k≤k+2 by omega) z hz
      field_simp
    rw [rep,rho,FixedEnd.physical_maximin_scale (by omega) z hz S hS,mean,mul_div_mul_left _ _ hS.ne']
    exact rho_permute v (Tuple.sort v) k

end VolumePaper.PairEnd
