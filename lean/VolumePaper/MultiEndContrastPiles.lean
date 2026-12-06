import VolumePaper.MultiEndCyclic

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

def cyclicContrastPile {m N : ℕ} (i : Fin N) : Finset (Fin m) :=
  univ.filter (fun j=>j.val%N=i.val)

/-- Maximum mass on the genuinely cyclic allocation of all contrast axes. -/
theorem cyclic_contrast_upper {N m : ℕ} (hN : 0<N) (hm : 0<m) (v : Fin m→ℝ)
    (hv : ∀j,0≤v j) (hs : Antitone v) (i : Fin N) :
    (N:ℝ)*(∑j∈cyclicContrastPile (m:=m) i,v j)≤(∑j,v j)+(N:ℝ)*v ⟨0,hm⟩ := by
  classical
  let z (a : ℕ) := if h:a<m then v ⟨a,h⟩ else 0
  have pos a : 0≤z a := by dsimp [z]; split_ifs <;> first | apply hv | exact le_rfl
  have dec : Antitone z := by
    intro a b hb
    by_cases h : b<m
    · have ha := lt_of_le_of_lt hb h
      simp only [z,dif_pos h,dif_pos ha]
      exact hs hb
    · simpa [z,h] using pos a
  let pile := cyclicContrastPile (m:=m) (N:=N)
  have membership (i : Fin N) (j : Fin m) : j ∈ pile i ↔ j.val%N=i.val := by simp [pile,cyclicContrastPile]
  let A (i : Fin N) := ∑x∈pile i,v x
  let W (i : Fin N) := ∑q∈range m,z (i.val+N*q)
  have eq (i : Fin N) : W i=A i := by
    let Q := (range m).filter (fun q => i.val+N*q<m)
    have trunc : ∑q∈Q,z (i.val+N*q)=W i := sum_subset (filter_subset _ _) (fun q hq hbad => by
      have no : ¬i.val+N*q<m := fun lt => hbad (mem_filter.mpr ⟨hq,lt⟩)
      simp [z,no])
    rw [←trunc]
    apply sum_bij (fun q hq => (⟨i.val+N*q,(mem_filter.mp hq).2⟩ : Fin m))
    · intro q _; apply (membership _ _).mpr; simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
    · intro a _ b _ eq
      have e := congrArg (fun s : Fin m => s.val) eq
      dsimp at e
      exact Nat.eq_of_mul_eq_mul_left hN (Nat.add_left_cancel e)
    · intro x hx
      have e := (membership _ _).mp hx
      have h := Nat.mod_add_div x.val N
      rw [e] at h
      have hq : x.val/N<m := lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
      exact ⟨x.val/N,mem_filter.mpr ⟨mem_range.mpr hq,h.trans_lt x.isLt⟩,Fin.ext h⟩
    · intro q hq
      simp [z,(mem_filter.mp hq).2]
  have mass : (∑i,A i)=∑j,v j := by
    let tag (j : Fin m) : Fin N := ⟨j.val%N,Nat.mod_lt _ hN⟩
    have same i : pile i=univ.filter (fun j => tag j=i) := by
      ext j
      simp [membership,tag,Fin.ext_iff]
    simp only [A,same]
    exact sum_fiberwise_of_maps_to (fun j _ => mem_univ (tag j)) _

  have h := sum_le_sum (s:=univ) (fun j _=>cyclic_round_spread z dec pos m i j)
  change (∑_j : Fin N,W i)≤∑j : Fin N,(z 0+W j) at h
  simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,mass] at h
  simpa only [show z 0=v ⟨0,hm⟩ from dif_pos hm,add_comm] using h

/-- Each group obtains all full rounds of contrast axes. Together with the
constant coordinate, this gives the lower population used in row scaling. -/
theorem cyclic_contrast_count {N m : ℕ} (np : 0<N) (i : Fin N) :
    m/N≤(cyclicContrastPile (m:=m) i).card := by
  classical
  let e : Fin (m/N) ↪ Fin m := ⟨fun j=>⟨i.val+N*j.val,by
    have le : i.val+N*j.val<N*(j.val+1) := by rw [Nat.mul_succ]; have := i.isLt; omega
    exact le.trans_le ((Nat.mul_le_mul_left N j.isLt).trans (Nat.mul_div_le m N))⟩,
    fun a b eq=>Fin.ext (Nat.eq_of_mul_eq_mul_left np (Nat.add_left_cancel (congrArg Fin.val eq)))⟩
  have sub : univ.map e⊆cyclicContrastPile i := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hx
    change e j∈univ.filter _
    simp [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt]
  simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card sub

#print axioms cyclic_contrast_upper
#print axioms cyclic_contrast_count
end VolumePaper.MultiEnd
