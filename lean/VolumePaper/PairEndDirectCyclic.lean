import VolumePaper.MultiEndCyclic

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- A single true partition of every contrast axis into cyclic bins, with the
sharp pairwise spread and the improved smallest-load bound using N−1 competitors.
The returned equivalence preserves each individual input weight. -/
theorem sharp_cyclic_layout_tagged {N m : ℕ} (hN : 0<N) (B : ℝ) (v : Fin m → ℝ)
    (hv : ∀j,0≤v j) (hs : Antitone v) (hB : 0≤B) (cap : ∀j,v j≤B) :
    ∃ (d : Fin N → ℕ) (f : (Σ i, Fin (d i)) ≃ Fin m),
      let T := fun i => ∑a : Fin (d i),v (f ⟨i,a⟩)
      (∑i,T i)=∑j,v j ∧ (∀i j,T i≤T j+B) ∧
      (∀i,(∑j,v j)-((N:ℝ)-1)*B≤N*T i) ∧
      ∀i,T i=∑j : Fin m,if j.val%N=i.val then v j else 0 := by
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
  let pile (i : Fin N) := univ.filter (fun j : Fin m => j.val%N=i.val)
  have membership (i : Fin N) (j : Fin m) : j ∈ pile i ↔ j.val%N=i.val := by simp [pile]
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
  let tag (j : Fin m) : Fin N := ⟨j.val%N,Nat.mod_lt _ hN⟩
  let Fib (i : Fin N) := {j : Fin m // tag j=i}
  let d := fun i => Fintype.card (Fib i)
  let enum (i : Fin N) := (Fintype.equivFin (Fib i)).symm
  let f : (Σ i,Fin (d i)) ≃ Fin m := (Equiv.sigmaCongrRight enum).trans (Equiv.sigmaFiberEquiv tag)
  have transfer i : (∑a : Fin (d i),v (f ⟨i,a⟩))=A i := by
    change (∑a : Fin (d i),v (enum i a).val)=_
    rw [(enum i).sum_comp (fun j : Fib i => v j.val)]
    change (∑j : {j : Fin m // tag j=i},v j.val)=_
    let E : Fib i ≃ ↥(pile i) := Equiv.subtypeEquivRight (fun j => by
      simp [Fib,tag,membership,Fin.ext_iff])
    calc
      _ = ∑j : pile i,v j.val := E.sum_comp (fun j : pile i => v j.val)
      _ = A i := sum_coe_sort (pile i) v
  have start : z 0≤B := by dsimp [z]; split <;> first | exact cap _ | exact hB
  have spread (i j : Fin N) : A i≤A j+B := by
    have L := MultiEnd.cyclic_round_spread z dec pos m i j
    change W i≤z 0+W j at L
    rw [eq,eq] at L
    linarith
  refine ⟨d,f,?_⟩
  simp only [transfer]
  refine ⟨mass,spread,?_,?_⟩
  · intro i
    have each := sum_le_sum (s:=univ.erase i) (fun j _ => spread j i)
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul] at each
    rw [←sum_erase_add _ _ (mem_univ i)] at mass
    rw [←mass]
    rw [Nat.cast_sub hN] at each
    simp only [Nat.cast_one] at each
    linarith
  · intro i
    exact sum_filter (s:=univ) (p:=fun (j : Fin m) => j.val%N=i.val) (f:=v)

theorem sharp_cyclic_layout {N m : ℕ} (hN : 0<N) (B : ℝ) (v : Fin m → ℝ)
    (hv : ∀j,0≤v j) (hs : Antitone v) (hB : 0≤B) (cap : ∀j,v j≤B) :
    ∃ (d : Fin N → ℕ) (f : (Σ i, Fin (d i)) ≃ Fin m),
      let T := fun i => ∑a : Fin (d i),v (f ⟨i,a⟩)
      (∑i,T i)=∑j,v j ∧ (∀i j,T i≤T j+B) ∧
      ∀i,(∑j,v j)-((N:ℝ)-1)*B≤N*T i := by
  obtain ⟨d,f,mass,spread,low,_⟩ := sharp_cyclic_layout_tagged hN B v hv hs hB cap
  exact ⟨d,f,mass,spread,low⟩

end
end VolumePaper.PairEnd
