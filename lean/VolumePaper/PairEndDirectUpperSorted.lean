import VolumePaper.PairEndDirectUpperPhysical

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.PairEnd VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem sorted_unit_tail_mean_bounds {m : ℕ} (v : Fin (2+(m+2))→ℝ) (vp : ∀ i,0<v i)
    (ord : Antitone v) (B : Box) (dom : boxDomain B)
    (mass : ∑ i : Fin (m+2),v (i.natAdd 2)=1)
    (box : inside B ⟨v 1,v 1/v 0,v ((0 : Fin (m+2)).natAdd 2),v ((1 : Fin (m+2)).natAdd 2)⟩) :
    let b := v 1
    let A := v ((0 : Fin (m+2)).natAdd 2)
    let J := v ((1 : Fin (m+2)).natAdd 2)
    let u := elementary (fun i : Fin (m+2) => v (i.natAdd 2)) 2
    (7:ℝ)/9*y v 2+9/2000≤realUnit (bounds B).absolute ∧
      (7:ℝ)/9*(y v 2*((b+dustU A J)/(b+u)))+9/2000≤realUnit (bounds B).relative := by
  classical
  let p : Fin 4↪Fin (2+(m+2)) := Fin.castLEEmb (by omega)
  let f : Fin (m+2)↪Fin (2+(m+2)) := ⟨fun i => i.natAdd 2,by
    intro i j e
    apply Fin.ext
    have h := congrArg Fin.val e
    change 2+i.val=2+j.val at h
    omega⟩
  have tail : (univ.erase (p 0)).erase (p 1)=univ.map f := by
    ext i
    rw [mem_map]
    constructor
    · intro h
      have h1 := (mem_erase.mp h).1
      have h0 := (mem_erase.mp (mem_erase.mp h).2).1
      have h1' : i.val≠1 := fun h => h1 (Fin.ext h)
      have h0' : i.val≠0 := fun h => h0 (Fin.ext h)
      refine ⟨⟨i.val-2,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change 2+(i.val-2)=i.val
      omega
    · rintro ⟨j,_,rfl⟩
      refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_univ _⟩⟩ <;> intro h
      · have e := congrArg Fin.val h
        change 2+j.val=1 at e
        omega
      · have e := congrArg Fin.val h
        change 2+j.val=0 at e
        omega
  have mass' : ∑ i∈(univ.erase (p 0)).erase (p 1),v i=1 := by
    rw [tail,sum_map]; exact mass
  have mom : espOn v ((univ.erase (p 0)).erase (p 1)) 2 =
      elementary (fun i : Fin (m+2) => v (i.natAdd 2)) 2 := by
    unfold espOn elementary
    rw [tail,powersetCard_map,sum_map]
    apply sum_congr rfl
    intro I _
    change (∏ i∈I.map f,v i)=_
    rw [prod_map]
    rfl
  have rest : ∀ i∈((((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)),v i≤v (p 3) := by
    intro i hi
    have h2 := (mem_erase.mp (mem_erase.mp hi).2).1
    have h1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).1
    have h0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_erase.mp hi).2).2).2).1
    apply ord
    change (3 : ℕ) ≤ i.val
    by_contra! e
    have q0 : i.val≠0 := fun a => h0 (Fin.ext a)
    have q1 : i.val≠1 := fun a => h1 (Fin.ext a)
    have q2 : i.val≠2 := fun a => h2 (Fin.ext a)
    omega
  have r := physical_box_mean_bounds (by omega) v vp p B mass'
    (ord (show p 0≤p 1 by change (0:ℕ)≤1; omega))
    (ord (show p 2≤p 3 by change (2:ℕ)≤3; omega))
    (ord (show p 1≤p 2 by change (1:ℕ)≤2; omega)) rest dom box
  dsimp only at r
  rw [mom] at r
  exact r

#print axioms sorted_unit_tail_mean_bounds
end
end VolumePaper.PairEnd.DirectCover
