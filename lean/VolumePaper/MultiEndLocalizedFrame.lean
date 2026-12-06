import VolumePaper.MultiEndConcentratedBranch
import VolumePaper.MultiEndDiffuseBranch
import VolumePaper.MultiEndTailSplit

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- One localized positive spectrum at the indicated frame rank forces a
worst-frame bound. The proof decides which physical comparison is usable
from the actual tail atom and constructs all finite parameters. -/
theorem localized_frame_bound {k m b t g : ℕ} (hb : b=min k m) (hg : 0<g)
    (ht : 0<t) (size : 2*(t*g)≤b) (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    {M H : ℝ} (hM : 0<M) (big : 8*M<(k:ℝ)) (groupSize : 2*M<(g:ℝ))
    (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤M) (budget : x v k≤H)
    (strong : H<(k:ℝ)/(96*M)) (total : 1≤∑j : Fin m,v (j.natAdd k))
    (small : ∑j∈range (t*g),extendedTail (fun i : Fin m => v (i.natAdd k)) j≤1/8) :
    B (t+t) t ≤ 384*((t+t)*g:ℕ)*b*H/(k:ℝ) := by
  classical
  let s := t*g
  let τ (i : Fin m) := v (i.natAdd k)
  have sp : 0<s := Nat.mul_pos ht hg
  have bk : b≤k := hb ▸ min_le_left _ _
  have bm : b≤m := hb ▸ min_le_right _ _
  have bp : 0<b := by dsimp [s] at *; omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have sb : s≤b := by dsimp [s]; omega
  have sm : s≤m := sb.trans bm
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have ord : Antitone τ := fun i j h => hs (show i.natAdd k≤j.natAdd k by
    change k+i.val≤k+j.val; omega)
  by_cases atom : 1/(32*(b:ℝ))≤extendedTail τ (s-1)
  · apply concentrated_converse_branch (r:=k/2) hg ht (by dsimp [s] at *; omega)
      (by omega) (by dsimp [s] at *; omega) (by omega) sm v hv hs hM big
      groupSize head budget strong
    have si : s-1<m := by omega
    have e : (⟨s-1,si⟩ : Fin m).natAdd k = (⟨k+t*g-1,by dsimp [s] at *; omega⟩ : Fin (k+m)) :=
      Fin.ext (by change k+(s-1)=k+t*g-1; dsimp [s] at *; omega)
    rw [show extendedTail τ (s-1)=v ((⟨s-1,si⟩ : Fin m).natAdd k) from dif_pos si,e] at atom
    rw [←one_div]
    apply (div_le_iff₀ (hv _)).mpr
    have bd := (div_le_iff₀ (by positivity : 0<32*(b:ℝ))).mp atom
    linarith only [bd]
  · obtain ⟨equal,more,prefixMass,cap⟩ :=
      split_tail_schedule hb bp sp sb τ (fun _=>(hv _).le) ord total small (lt_of_not_ge atom)
    have extra : 4*k+s+1≤m := by omega
    obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le extra
    have shape : m=4*k+(t*g+(u+1)) := by dsimp [s] at *; omega
    clear eu
    subst m
    rw [equal] at prefixMass cap
    have ps : ∑i : Fin (4*k),τ (i.castAdd (t*g+(u+1)))≤1/4 := by
      have eq' : ∑i : Fin (4*k),τ (i.castAdd (t*g+(u+1))) =
          ∑i : Fin (4*k),extendedTail τ i.val := by
        apply sum_congr rfl
        intro i _
        have h : i.val<4*k+(t*g+(u+1)) := by have := i.isLt; omega
        rw [show extendedTail τ i.val=τ ⟨i.val,h⟩ from dif_pos h]
        rfl
      rw [eq',Fin.sum_univ_eq_sum_range]
      exact prefixMass
    have split := total
    change 1≤∑i,τ i at split
    rw [Fin.sum_univ_add] at split
    have remainder : 3/(4:ℝ)≤∑j : Fin (t*g+(u+1)),τ (j.natAdd (4*k)) := by linarith
    have H' : H<(k:ℝ)/(8*M) := by
      have nn : 0≤H := (universal_x_nonnegative (by omega) v hv).trans budget
      have bd := (lt_div_iff₀ (by positivity : 0<96*M)).mp strong
      apply (lt_div_iff₀ (by positivity)).mpr
      nlinarith only [bd,mul_nonneg nn hM.le]
    have bound := diffuse_converse_branch (p:=4*k) (m:=u+1) hg ht (by omega) (by omega) v hv hs
      hM big groupSize head budget H' remainder (fun j => cap (j.natAdd (4*k)) (by
        change 4*k≤4*k+j.val
        omega))
    apply bound.trans
    rw [equal]
    apply (le_div_iff₀ kp).mpr
    have nn : 0≤H := (universal_x_nonnegative (by omega) v hv).trans budget
    have pos : 0≤(((t+t)*g:ℕ):ℝ)*(k:ℝ)*H := by positivity
    nlinarith only [pos]

#print axioms localized_frame_bound
end VolumePaper.MultiEnd
