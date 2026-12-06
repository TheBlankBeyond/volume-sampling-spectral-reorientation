import VolumePaper.MultiEndLayout

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Interlacing adjacent rounds controls the spread of all cyclic pile sums,
even when the final round has been padded by zeros. -/
theorem cyclic_round_spread {N : ℕ} (z : ℕ → ℝ) (hz : Antitone z) (hn : ∀j,0≤z j)
    (m : ℕ) (i j : Fin N) :
    ∑ q ∈ range m,z (i.val+N*q) ≤ z 0 + ∑ q ∈ range m,z (j.val+N*q) := by
  let a (q : ℕ) := z (i.val+N*q)
  let b (q : ℕ) := z (j.val+N*q)
  have inter q : a (q+1)≤b q := hz (by rw [Nat.mul_succ]; have := j.isLt; omega)
  have tel : (∑q∈range m,a q)+a m=a 0+∑q∈range m,a (q+1) := by
    induction m with
    | zero => simp
    | succ k h => rw [sum_range_succ,sum_range_succ (fun q => a (q+1)),h]; ring
  have sum := sum_le_sum (s:=range m) (fun q _ => inter q)
  have first : a 0≤z 0 := hz (Nat.zero_le _)
  have last : 0≤a m := hn _
  change (∑q∈range m,a q)≤z 0+∑q∈range m,b q
  linarith

/-- Ordered cyclic assignment supplies genuine disjoint tail subsets with
the manuscript's minimum-pile mass bound. The starting list may be any
nonempty finite descending list of chosen tail atoms. -/
theorem cyclic_pile_mass {N m : ℕ} (hN : 0<N) (hm : 0<m) (v : Fin m → ℝ)
    (hv : ∀j,0≤v j) (hs : Antitone v) :
    ∃ pile : Fin N → Finset (Fin m), (∀ i j,i≠j → Disjoint (pile i) (pile j)) ∧
      (∀ j,∃! i,j ∈ pile i) ∧ ∀ i,(∑j,v j)-(N:ℝ)*v ⟨0,hm⟩ ≤ (N:ℝ)*∑j∈pile i,v j := by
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
  have parts : ∀j : Fin m,∃! i,j ∈ pile i := by
    intro j
    exact ⟨⟨j.val%N,Nat.mod_lt _ hN⟩,(membership _ _).mpr rfl,
      fun y hy => Fin.ext ((membership _ _).mp hy).symm⟩
  refine ⟨pile,fun i j hij => disjoint_left.mpr (fun x hi hj =>
    hij (Fin.ext (((membership _ _).mp hi).symm.trans ((membership _ _).mp hj)))),parts,?_⟩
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
  intro i
  have h := sum_le_sum (s:=univ) (fun j _ => cyclic_round_spread z dec pos m j i)
  change (∑j,W j)≤∑_ : Fin N,(z 0+W i) at h
  simp only [eq,mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have start : z 0=v ⟨0,hm⟩ := dif_pos hm
  rw [start,mul_add] at h
  linarith only [h]

#print axioms cyclic_round_spread
#print axioms cyclic_pile_mass
end VolumePaper.MultiEnd
