import VolumePaper.MultiEndSharpQuantiles
import VolumePaper.MultiEndSharpPrefixMass
import VolumePaper.MultiEndTailSplit

namespace VolumePaper.MultiEnd
open Finset Real VolumePaper.Model
open scoped BigOperators

/-- Uniform bound on every genuine initial segment of the tail through
rank k/8; each quantile is allowed its own adversarial orientation. -/
theorem sharp_placed_prefix {k m n : ℕ} (hk : 0<k) (hm : 0<m) (v : Fin (k+m)→ℝ)
    (vp : ∀i,0<v i) (hs : Antitone v) (norm : elementary v (k+1)=elementary v k)
    (large : 202500*(x v k)^2≤k) (nm : n≤m) (nk : 8*n≤k) :
    (∑j∈range n,extendedTail (fun i : Fin m=>v (i.natAdd k)) j)≤18/100*(∑j : Fin m,v (j.natAdd k)) := by
  let S := ∑j : Fin m,v (j.natAdd k)
  let H := x v k
  have mass := normalized_mass_bounds hk hm v vp norm
  have SH : S≤H := by
    apply x_lower_of_orientation (by omega) v vp 1 (by simp [Orthogonal,Parseval])
    exact fun I hi => pca_tail_floor v vp hs 1 (by simp [Orthogonal,Parseval]) I hi
  have cap := first_atom_sharp_cap hk hm v vp hs norm mass.1 SH (tail_weight_comparison hm v vp hs).2.1 le_rfl large
  apply direct_prefix_mass_arithmetic (H:=H) mass.1 SH large nk
  · intro j jn
    have jm : j<m := by omega
    rw [extendedTail,dif_pos jm]
    have h : v ((⟨j,jm⟩ : Fin m).natAdd k)≤v ⟨k,by omega⟩ := hs (by change k≤k+j; omega)
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans cap
  · intro j jn ht early
    have jm : j<m := by omega
    rw [extendedTail,dif_pos jm]
    have q := large_direct_quantile hk hm v vp hs norm large (j+1) ht early (by omega) (by omega)
    have idx : (⟨k+(j+1)-1,by omega⟩ : Fin (k+m))=(⟨j,jm⟩ : Fin m).natAdd k := Fin.ext (by simp)
    simpa only [idx] using q

#print axioms sharp_placed_prefix
end VolumePaper.MultiEnd
