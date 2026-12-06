import VolumePaper.MultiEndOriginalStrongCut
import VolumePaper.MultiEndOmissionPowers
import VolumePaper.MultiEndSharpTailTruncation

namespace VolumePaper.MultiEnd
open Finset Real Filter VolumePaper.Model
open scoped BigOperators Topology

/-- Construct the strong inverse axes and the retained capped mass on the
original normalized omission sequence with an arbitrarily small trace loss. -/
theorem localized_omission_cut {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n j,0<v n j) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A ε : ℝ} (ap : 0<A) (ep : 0<ε) (grow : Tendsto m atTop atTop)
    (side : ∀ᶠn in atTop,m n≤k n) (hard : ∀ᶠn in atTop,sqrt (m n:ℝ)*rho (v n) (k n)≤A) :
    ∃C B : ℝ,0<C ∧ 0<B ∧ ∀ᶠn in atTop,
      let S := ∑j : Fin (m n),v n (j.natAdd (k n))
      let y := omissionRoot (m n)
      let P := originalStrongSet (v n) (y^2)
      1≤S ∧ S≤B ∧ m n≤P.card ∧ (P.card:ℝ)≤m n+(1+y^2)*B ∧
        (∀i∉P,(v n i)⁻¹≤(y^2)⁻¹) ∧ S-ε≤∑i∈P,min (v n i) (C/m n) := by
  obtain ⟨C,cp,d,clip⟩ := sharp_tail_truncation ap ep
  obtain ⟨B,bp,d',boundMass⟩ := physical_tail_mass A ap
  refine ⟨C,B,cp,bp,?_⟩
  have yg := omission_root_grows grow
  have high := (tendsto_pow_atTop (by decide : 2≠0)).comp yg
  filter_upwards [side,hard,grow.eventually_ge_atTop d,grow.eventually_ge_atTop d',
    grow.eventually_gt_atTop 0,yg.eventually_gt_atTop 0,high.eventually_ge_atTop B]
    with n sk bd cd cd' pm py tall
  have hk := pm.trans_le sk
  have mn : min (k n) (m n)=m n := min_eq_right sk
  have afford : sqrt (min (k n) (m n):ℕ)*rho (v n) (k n)≤A := by simpa only [mn] using bd
  have loss := clip (k n) (m n) (by simpa only [mn] using cd) (v n) (vp n) (ord n) (norm n) afford
  rw [mn] at loss
  have maxS := boundMass (k n) (m n) (by simpa only [mn] using cd') (v n) (vp n) (ord n) (norm n) afford
  let y := omissionRoot (m n)
  have cut := original_strong_cut_controls hk pm (v n) (vp n) (norm n) (sq_pos_of_pos py)
    (div_nonneg cp.le (Nat.cast_nonneg _)) (maxS.trans tall) loss
  refine ⟨(normalized_mass_bounds hk pm (v n) (vp n) (norm n)).1,maxS,cut.1,?_,cut.2.2⟩
  exact cut.2.1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left maxS
    (add_nonneg zero_le_one (sq_nonneg y))))

#print axioms localized_omission_cut
end VolumePaper.MultiEnd
