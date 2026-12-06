import VolumePaper.PairEndFiniteEndpointMoment
import VolumePaper.PairEndDirectUpperSorted

namespace VolumePaper.PairEnd.FiniteEndpoint
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem endpoint_physical_saving {r : ℕ} (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (mass : (∑j : Fin (r+3),v (j.natAdd 2))=1)
    {B : Box} {R k : ℚ} (ok : pass (r+3) R B k=true) (Rp : (0:ℝ)<R)
    (bR : (R:ℝ)≤v ((1:Fin 2).castAdd (r+3)))
    (box : inside B (v ((0:Fin (r+3)).natAdd 2)) (v ((1:Fin (r+3)).natAdd 2)))
    (rem : 0≤1-v ((0:Fin (r+3)).natAdd 2)-v ((1:Fin (r+3)).natAdd 2)) :
    let b := v ((1:Fin 2).castAdd (r+3))
    let a := v ((0:Fin 2).castAdd (r+3))
    let d := bounds (r+3) B k
    3*(1+b/a)*(1-d.u)/(1+2/(R:ℝ)+1/(2*(R:ℝ)^2))<b*(3-y v 2) := by
  let p : Fin 4 ↪ Fin (2+(r+3)) := Fin.castLEEmb (by omega)
  let f : Fin (r+3) ↪ Fin (2+(r+3)) := ⟨fun i => i.natAdd 2,by
    intro i j h
    apply Fin.ext
    have h' := congrArg Fin.val h
    change 2+i.val=2+j.val at h'
    omega⟩
  let s := (univ.erase (p 0)).erase (p 1)
  have smap : s=univ.map f := by
    ext i
    rw [mem_map]
    constructor
    · intro hi
      have h1 : i.val≠1 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
      have h0 : i.val≠0 := fun h => (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext h)
      exact ⟨⟨i.val-2,by omega⟩,mem_univ _,Fin.ext (by change 2+(i.val-2)=i.val;omega)⟩
    · rintro ⟨j,_,rfl⟩
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩ <;> intro eq
      · have en := congrArg Fin.val eq;change 2+j.val=1 at en;omega
      · have en := congrArg Fin.val eq;change 2+j.val=0 at en;omega
  have total : ∑i∈s,v i=1 := by rw [smap,sum_map];exact mass
  have sc : s.card=r+3 := by rw [smap];simp
  have hi : p 2∈s := by simp [s,p.injective.eq_iff,show (2:Fin 4)≠1 by decide]
  have hj : p 3∈s.erase (p 2) := by
    simp [s,p.injective.eq_iff,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide]
  have jc : ((s.erase (p 2)).erase (p 3)).card=r+1 := by
    rw [card_erase_of_mem hj,card_erase_of_mem hi,sc];omega
  have np : (0:ℝ)<(r+3:ℕ)-2 := by push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) r]
  have small := finite_two_reserved_moment v vp s (p 2) (p 3) hi hj total ((r+3:ℕ)-2:ℝ) np (by
    rw [jc];push_cast;linarith)
  have uniform : espOn v s 2≤(((r+3:ℕ):ℝ)-1)/(2*(r+3:ℕ)) := by
    have t := finite_second_count v s
    rw [total,sc] at t
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [t]
  change espOn v s 2≤finiteU _ (v ((0:Fin (r+3)).natAdd 2)) (v ((1:Fin (r+3)).natAdd 2)) at small
  obtain ⟨upper,half⟩ := leaf_moment (m:=r+3) (by omega) ok box rem small uniform
  exact finite_physical_mean_saving v vp (p 0) (p 1) (by simp [p.injective.eq_iff]) total R _ Rp bR
    (ord (by change (0:ℕ)≤1;decide)) upper half

end
end VolumePaper.PairEnd.FiniteEndpoint

