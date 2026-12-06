import VolumePaper.PairEndTerminalLargeHead
import VolumePaper.PairEndDirectRoundedBracket
import VolumePaper.PairEndPhysicalPairBranches

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.FixedEnd
open scoped BigOperators
noncomputable section

theorem normalizedPrefix_rounded_lower (r : ℕ) :
    1/3+2/(3*(roundedTailCount (r+1):ℝ))≤normalizedPrefix r := by
  let d := (r+2)/3
  have fm : roundedTailCount (r+1)=3*d+1 := by dsimp [roundedTailCount,d]; omega
  have rr : r≤3*d := by dsimp [d]; omega
  have h := normalizedPrefix_strictAnti.antitone rr
  have v : normalizedPrefix (3*d)=((d:ℝ)+1)/(3*(d:ℝ)+1) := by
    have h0 : (3*d)%3=0 := by omega
    have h1 : (3*d)/3=d := by omega
    rw [normalizedPrefix,h0,if_pos rfl,h1]
    ring_nf
  rw [v] at h
  rw [fm]
  apply le_trans _ h
  have den : (3*(d:ℝ)+1)≠0 := by positivity
  push_cast
  apply le_of_eq
  field_simp [den]
  ring

theorem terminal_original_exact_floor {r : ℕ} (rn : 22≤r+1)
    (v : Fin (2+(r+1))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (large : 54*(∑j : Fin (r+1),v (j.natAdd 2))≤v ((Fin.last 1).castAdd (r+1))) :
    (2+normalizedPrefix r)/3<rho v 2 := by
  let S := ∑j : Fin (r+1),v (j.natAdd 2)
  let w i := v i/S
  have sp : 0<S := sum_pos (fun j _ => vp _) univ_nonempty
  have wp i : 0<w i := div_pos (vp i) sp
  have wo : Antitone w := fun i j h => div_le_div_of_nonneg_right (ord h) sp.le
  have one : ∑j : Fin (r+1),w (j.natAdd 2)=1 := by
    change (∑j : Fin (r+1),v (j.natAdd 2)/S)=1
    rw [←sum_div]; exact div_self sp.ne'
  have h : 54≤w ((Fin.last 1).castAdd (r+1)) := (le_div_iff₀ sp).mpr large
  have q : rho w 2=rho v 2 := by
    simpa only [w,div_eq_inv_mul] using physical_rho_scale (by omega : 2≤2+(r+1)) v vp S⁻¹ (inv_pos.mpr sp)
  exact (terminal_large_head_physical rn w wp wo one h).trans_eq q

theorem terminal_original_rounded_floor {r : ℕ} (rn : 22≤r+1)
    (v : Fin (2+(r+1))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (large : 54*(∑j : Fin (r+1),v (j.natAdd 2))≤v ((Fin.last 1).castAdd (r+1))) :
    7/9+2/(9*(roundedTailCount (r+1):ℝ))<rho v 2 := by
  refine lt_of_le_of_lt ?_ (terminal_original_exact_floor rn v vp ord large)
  have D : (roundedTailCount (r+1):ℝ) ≠ 0 := by
    exact_mod_cast (show roundedTailCount (r+1)≠0 by have h := (rounded_tail_count_bounds (by omega : 1≤r+1)).1; omega)
  have h := normalizedPrefix_rounded_lower r
  have e : 2/(3*(roundedTailCount (r+1):ℝ))=3*(2/(9*(roundedTailCount (r+1):ℝ))) := by
    field_simp [D] <;> ring
  linarith only [e,h]

#print axioms terminal_original_exact_floor
#print axioms terminal_original_rounded_floor
end
end VolumePaper.PairEnd
