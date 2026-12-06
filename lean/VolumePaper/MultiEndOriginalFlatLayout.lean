import VolumePaper.MultiEndContrastLayout
import VolumePaper.MultiEndOriginalStrongCut

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Assign all original eigenvalue labels to strong signal, bridge signal,
and real cyclic contrast coordinates, retaining their physical values. -/
theorem original_flat_layout {n N : ℕ} (np : 0<N) (room : N<n)
    (v : Fin n→ℝ) (vp : ∀j,0<v j) (P : Finset (Fin n)) (fit : P.card≤N)
    {c S : ℝ} (weak : ∀i∉P,(v i)⁻¹≤c) (mass : (∑i∈Pᶜ,(v i)⁻¹)≤S) :
    ∃(axis : (Fin P.card⊕Fin (N-P.card))≃Fin N) (d : Fin N→ℕ)
      (e : (Σi,Fin (d i+1))≃Fin n) (f : (Fin N⊕(Σi,Fin (d i)))≃Fin n),
      (∀i,f (.inl (axis (.inl i)))=(P.equivFin.symm i).val) ∧
      (∀i,(v (f (.inl (axis (.inr i)))))⁻¹≤c) ∧
      (∀i,(n-N)/N≤d i) ∧ ∀i,(N:ℝ)*(∑j : Fin (d i),(v (f (.inr ⟨i,j⟩)))⁻¹)≤S+N*c := by
  classical
  let axis := (@finSumFinEquiv P.card (N-P.card)).trans (finCongr (by omega : P.card+(N-P.card)=N))
  let J := Pᶜ
  let pack : (Fin (N-P.card)⊕Fin (n-N))≃J := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega)
  let second : J≃{i : Fin n // i∉P} := Equiv.subtypeEquivRight (fun i=>by simp [J])
  let join := (Equiv.sumCongr P.equivFin.symm (pack.trans second)).trans (Equiv.sumCompl (fun i=>i∈P))
  let base := ((Equiv.sumCongr axis.symm (Equiv.refl (Fin (n-N)))).trans
    (Equiv.sumAssoc (Fin P.card) (Fin (N-P.card)) (Fin (n-N)))).trans join
  have lp (i : Fin P.card) : base (.inl (axis (.inl i)))=(P.equivFin.symm i).val := by
    simp only [base,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]; rfl
  have bp (i : Fin (N-P.card)) : base (.inl (axis (.inr i)))=(pack (.inl i)).val := by
    simp only [base,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inl,Equiv.symm_apply_apply]; rfl
  have cp (i : Fin (n-N)) : base (.inr i)=(pack (.inr i)).val := rfl
  have w (i : J) : (v i.val)⁻¹≤c := weak _ (mem_compl.mp i.property)
  have total : (∑i : Fin (n-N),(v (base (.inr i)))⁻¹)≤S := by
    have eq := Equiv.sum_comp pack (fun i : J=>(v i.val)⁻¹)
    rw [Fintype.sum_sum_type] at eq
    have all := Finset.sum_coe_sort J (fun j=>(v j)⁻¹)
    have pos : 0≤∑i : Fin (N-P.card),(v (pack (.inl i)).val)⁻¹ :=
      sum_nonneg (fun i _=>(inv_pos.mpr (vp _)).le)
    simp only [cp]
    exact (le_add_of_nonneg_left pos).trans ((eq.trans all).le.trans mass)
  obtain ⟨d,e,f,same,pop,pr⟩ := cyclic_weak_layout np (Nat.sub_pos_of_lt room) base v vp
    (fun i=>by rw [cp]; exact w _) total
  exact ⟨axis,d,e,f,fun i=>(same _).trans (lp i),fun i=>by rw [same,bp]; exact w _,pop,pr⟩

#print axioms original_flat_layout
end VolumePaper.MultiEnd
