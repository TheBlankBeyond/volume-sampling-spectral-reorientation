import VolumePaper.MultiEndHeadBudget

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- All small direct eigenvalues can be retained as strong inverse modes.
The cost of adding further modes beyond the tail is controlled by the same
reciprocal budget used to normalize the original spectral game. -/
theorem strong_inverse_cut {k m : ℕ} (v : Fin k ⊕ Fin m → ℝ)
    (vp : ∀ i,0<v i) (t : ℝ) (tp : 0<t)
    (tail : ∀ j,v (.inr j)≤t) :
    let P := (univ : Finset (Fin k ⊕ Fin m)).filter (fun i=>v i≤t)
    let V := ∑ i : Fin k,1/(1+v (.inl i))
    (m:ℝ)≤P.card ∧ (P.card:ℝ)≤m+(1+t)*V ∧
    (∀i∈P,0<v i) ∧ (∀i∉P,(v i)⁻¹≤t⁻¹) ∧
    (∀ c : ℝ, 0≤c → (∑j : Fin m,min (v (.inr j)) c)≤∑i∈P,min (v i) c) := by
  classical
  let P := (univ : Finset (Fin k ⊕ Fin m)).filter (fun i=>v i≤t)
  let H := (univ : Finset (Fin k)).filter (fun i=>v (.inl i)≤t)
  let V := ∑ i : Fin k,1/(1+v (.inl i))
  let e : Fin k ↪ Fin k ⊕ Fin m := ⟨Sum.inl,Sum.inl_injective⟩
  let f : Fin m ↪ Fin k ⊕ Fin m := ⟨Sum.inr,Sum.inr_injective⟩
  have union : P=H.map e ∪ univ.map f := by
    ext i
    cases i with
    | inl a => simp [P,H,e,f]
    | inr b => simp [P,H,e,f,tail b]
  have sep : Disjoint (H.map e) (univ.map f) := by
    apply Finset.disjoint_left.mpr
    intro i h e'
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    obtain ⟨j',_,eq⟩ := mem_map.mp e'
    change Sum.inr j'=Sum.inl j at eq
    cases eq
  have card : P.card=H.card+m := by
    rw [union,card_union_of_disjoint sep,card_map,card_map,card_univ,Fintype.card_fin]
  have count : (H.card:ℝ)≤(1+t)*V := by
    have lo : ∑ i∈H,(1:ℝ)≤∑i∈H,(1+t)*(1/(1+v (.inl i))) := by
      refine sum_le_sum (fun i hi=>?_ )
      have p : 0<1+v (.inl i) := by have := vp (.inl i); positivity
      have h := (mem_filter.mp hi).2
      rw [←mul_div_assoc,mul_one,le_div_iff₀ p,one_mul]
      exact add_le_add_right h 1
    rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at lo
    refine lo.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by have := vp (.inl i); positivity)
  refine ⟨?_,?_,fun i _=>vp i,?_,?_⟩
  · rw [card,Nat.cast_add]
    exact le_add_of_nonneg_left (by positivity)
  · rw [card,Nat.cast_add]
    linarith only [count]
  · intro i hi
    have lt : t<v i := lt_of_not_ge (fun h=>hi (mem_filter.mpr ⟨mem_univ i,h⟩))
    exact inv_anti₀ tp lt.le
  · intro c cp
    change (∑j : Fin m,min (v (.inr j)) c)≤∑i∈P,min (v i) c
    rw [union,sum_union sep,sum_map,sum_map]
    have pos : 0≤∑i∈H,min (v (e i)) c :=
      sum_nonneg (fun i _=>le_min (vp (e i)).le cp)
    change (∑j : Fin m,min (v (.inr j)) c)≤_+(∑j : Fin m,min (v (.inr j)) c)
    linarith only [pos]

#print axioms strong_inverse_cut
end VolumePaper.MultiEnd
