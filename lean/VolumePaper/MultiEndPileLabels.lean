import VolumePaper.MultiEndLayout

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

private def mergeEmb {α β γ : Type} (a : α ↪ γ) (b : β ↪ γ)
    (apart : ∀i j,a i≠b j) : α ⊕ β ↪ γ where
  toFun := Sum.elim a b
  inj' := by
    rintro (i|j) (i'|j') eq
    · exact congrArg Sum.inl (a.injective eq)
    · exact (apart i j' eq).elim
    · exact (apart i' j eq.symm).elim
    · exact congrArg Sum.inr (b.injective eq)

private def fourParts (a b c d : Type) : (((a ⊕ b) ⊕ c) ⊕ d) ≃ ((a ⊕ d) ⊕ (b ⊕ c)) where
  toFun
    | .inl (.inl (.inl i)) => .inl (.inl i)
    | .inl (.inl (.inr i)) => .inr (.inl i)
    | .inl (.inr i) => .inr (.inr i)
    | .inr i => .inl (.inr i)
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inl (.inr i) => .inr i
    | .inr (.inl i) => .inl (.inl (.inr i))
    | .inr (.inr i) => .inl (.inr i)
  left_inv := by rintro (((i|j)|a)|b) <;> rfl
  right_inv := by rintro ((i|j)|(a|b)) <;> rfl

/-- Complete the actual subset of complementary tail labels and disjoint tail
piles to a spectral enumeration. Every unused head or tail rank becomes
an isolated coordinate, with no covering or ordering hypothesis required. -/
theorem tail_pile_labels {k m N r l : ℕ} (hr : r≤N) (hk : r+l≤k)
    (comp : Finset (Fin m)) (nc : comp.card=N-r) (pile : Fin N → Finset (Fin m))
    (apart : ∀i j,i≠j → Disjoint (pile i) (pile j)) (free : ∀i,Disjoint comp (pile i)) :
    ∃ u : ℕ, ∃ f : NoiseAxes N (fun i => (pile i).card) ⊕
      (Fin (k-r-l) ⊕ Fin u) ≃ Fin (k+m),
      (∀j : Fin r,(f (.inl (.inl (Fin.castLE hr j)))).val=j.val) ∧
      (∀j : Fin (k-r-l),(f (.inr (.inl j))).val=r+j.val) ∧
      (∀ i a,f (.inl (.inr ⟨i,a⟩))=((pile i).equivFin.symm a).val.natAdd k) := by
  classical
  let p := k-r-l
  let dm i := (pile i).card
  let split : (Fin r ⊕ Fin (N-r)) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have split_head (j : Fin r) : split.symm (Fin.castLE hr j)=.inl j := by
    apply split.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rfl
  let hd : Fin r ↪ Fin k := Fin.castLEEmb (by omega)
  let res : Fin p ↪ Fin k := ⟨fun j => ⟨r+j.val,by have := j.isLt; dsimp [p] at *; omega⟩,
    fun i j eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega)⟩
  let head := mergeEmb hd res (fun i j eq => by
    have h : i.val=r+j.val := congrArg Fin.val eq
    have := i.isLt
    omega)
  let ce : Fin (N-r) ↪ Fin m := ((finCongr nc.symm).trans comp.equivFin.symm).toEmbedding.trans
    (Function.Embedding.subtype (fun x => x ∈ comp))
  let pe : (Σ i,Fin (dm i)) ↪ Fin m :=
    ⟨fun y => ((pile y.1).equivFin.symm y.2).val,by
      rintro ⟨i,a⟩ ⟨j,b⟩ eq
      have ai := ((pile i).equivFin.symm a).property
      have bj := ((pile j).equivFin.symm b).property
      have eij : i=j := by
        by_contra ne
        have same : ((pile i).equivFin.symm a).val=((pile j).equivFin.symm b).val := eq
        exact (Finset.disjoint_left.mp (apart i j ne) ai) (same.symm ▸ bj)
      subst j
      exact congrArg (Sigma.mk i) ((pile i).equivFin.symm.injective (Subtype.ext eq))⟩
  let tail := mergeEmb ce pe (fun i j eq => by
    have ci := (comp.equivFin.symm (Fin.cast nc.symm i)).property
    have pj := ((pile j.1).equivFin.symm j.2).property
    have same : (comp.equivFin.symm (Fin.cast nc.symm i)).val=((pile j.1).equivFin.symm j.2).val := eq
    exact (Finset.disjoint_left.mp (free j.1) ci) (same.symm ▸ pj))
  let rotate := fourParts (Fin r) (Fin (N-r)) (Σ i,Fin (dm i)) (Fin p)
  let fromAxes : NoiseAxes N dm ⊕ Fin p ≃ _ :=
    (Equiv.sumCongr (Equiv.sumCongr split.symm (Equiv.refl _)) (Equiv.refl _)).trans rotate
  let B := (fromAxes.toEmbedding.trans (head.sumMap tail)).trans
    (@finSumFinEquiv k m).toEmbedding
  let S := Set.range B
  let W := (Sᶜ : Set (Fin (k+m)))
  let u := Fintype.card W
  let full : (NoiseAxes N dm ⊕ Fin p) ⊕ Fin u ≃ Fin (k+m) :=
    (Equiv.sumCongr (Equiv.ofInjective B B.injective) (Fintype.equivFin W).symm).trans
      (Equiv.Set.sumCompl S)
  let f := (Equiv.sumAssoc (NoiseAxes N dm) (Fin p) (Fin u)).symm.trans full
  have last (j : NoiseAxes N dm ⊕ Fin p) : full (.inl j)=B j := rfl
  refine ⟨u,f,?_,?_,?_⟩
  · intro j
    change (B (.inl (.inl (Fin.castLE hr j)))).val=j.val
    change ((@finSumFinEquiv k m) ((head.sumMap tail) (rotate (.inl (.inl
      (split.symm (Fin.castLE hr j))))))).val=j.val
    rw [split_head]
    rfl
  · intro j
    rfl
  · intro i a
    rfl

#print axioms tail_pile_labels
end VolumePaper.MultiEnd
