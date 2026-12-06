import VolumePaper.MultiEndCyclic

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Reserve an initial segment of tails, allocate the next c to the
complementary directions, and distribute the final segment cyclically.
The returned sets are in the original, unshortened index space. -/
theorem diffuse_tail_placement {p c m N : ℕ} (hN : 0<N) (hm : 0<m)
    (v : Fin (p+(c+m)) → ℝ) (hv : ∀i,0≤v i) (hs : Antitone v)
    (A : ℝ) (small : ∀j : Fin (c+m),v (j.natAdd p)≤A) :
    ∃ comp : Finset (Fin (p+(c+m))),comp.card=c ∧
      ∃pile : Fin N → Finset (Fin (p+(c+m))),
      (∀i j,i≠j → Disjoint (pile i) (pile j)) ∧ (∀i,Disjoint comp (pile i)) ∧
      ∀i,((∑j : Fin (c+m),v (j.natAdd p))-((c:ℝ)+N)*A)/(N:ℝ) ≤ ∑j∈pile i,v j := by
  classical
  let e : Fin c ↪ Fin (p+(c+m)) := ⟨fun j => (j.castAdd m).natAdd p,
    fun i j eq => Fin.ext (by have h := congrArg Fin.val eq; dsimp at h; omega)⟩
  let f : Fin m ↪ Fin (p+(c+m)) := ⟨fun j => (j.natAdd c).natAdd p,
    fun i j eq => Fin.ext (by have h := congrArg Fin.val eq; dsimp at h; omega)⟩
  let w (i : Fin m) := v (f i)
  have sorted : Antitone w := by
    intro i j le
    apply hs
    change p+(c+i.val)≤p+(c+j.val)
    exact Nat.add_le_add_left (Nat.add_le_add_left le c) p
  obtain ⟨pile,disj,_,mass⟩ := cyclic_pile_mass hN hm w (fun _=>hv _) sorted
  refine ⟨univ.map e,by simp,fun i=>(pile i).map f,?_,?_,?_⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨b,hb,e⟩ := mem_map.mp hj
    exact disjoint_left.mp (disj i j ne) ha (f.injective e ▸ hb)
  · intro i
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    obtain ⟨q,_,eq⟩ := mem_map.mp hb
    have vv := congrArg Fin.val eq
    change p+(c+q.val)=p+j.val at vv
    have := j.isLt
    omega
  · intro i
    rw [sum_map,Fin.sum_univ_add]
    have first := sum_le_sum (s:=univ) (fun (j : Fin c) _ => small (j.castAdd m))
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at first
    have cap := small ((⟨0,hm⟩ : Fin m).natAdd c)
    change w ⟨0,hm⟩ ≤ A at cap
    have l := mass i
    have sub := mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg N)
    apply (div_le_iff₀ (show 0<(N:ℝ) by exact_mod_cast hN)).mpr
    change (∑x : Fin c,v ((x.castAdd m).natAdd p))+(∑x : Fin m,w x)-((c:ℝ)+N)*A
      ≤ (∑j∈pile i,w j)*(N:ℝ)
    nlinarith only [l,first,sub]

#print axioms diffuse_tail_placement
end VolumePaper.MultiEnd
