import VolumePaper.MultiEndGaussianSimultaneous

namespace VolumePaper.MultiEnd
open Finset

/-- A physical nested pair is encoded by the exceptional rows E and the
remaining tested rows D=J\E. The dimension conditions are exactly those
necessary for the projected Gaussian Gram to be square or tall. -/
abbrev GaussianNestedPair (t : ℕ) := {p : Finset (Fin (4*t)) × Finset (Fin (4*t)) //
  Disjoint p.1 p.2 ∧ p.1.card≤t ∧ t≤p.1.card+p.2.card}

theorem gaussian_nested_pair_count (t : ℕ) : Fintype.card (GaussianNestedPair t)≤3^(4*t) := by
  classical
  let tag (p : GaussianNestedPair t) (i : Fin (4*t)) : Fin 3 :=
    if i∈p.val.1 then 1 else if i∈p.val.2 then 2 else 0
  have first (p : GaussianNestedPair t) (i) : tag p i=1 ↔ i∈p.val.1 := by
    by_cases a : i∈p.val.1 <;> by_cases b : i∈p.val.2 <;> simp [tag,a,b]
  have second (p : GaussianNestedPair t) (i) : tag p i=2 ↔ i∈p.val.2 := by
    by_cases a : i∈p.val.1
    · have b := disjoint_left.mp p.property.1 a
      simp [tag,a,b]
    · by_cases b : i∈p.val.2 <;> simp [tag,a,b]
  have inj : Function.Injective tag := by
    intro p q eq
    apply Subtype.ext
    apply Prod.ext
    · ext i
      rw [←first,←first,eq]
    · ext i
      rw [←second,←second,eq]
  simpa using Fintype.card_le_of_injective _ inj

/-- Distinct indices for all actual tested rows and enough auxiliary
rows to complete E to a square independent frame. -/
noncomputable def gaussianNestedLabels {t : ℕ} (p : GaussianNestedPair t) :
    Fin t ⊕ Fin p.val.2.card ↪ Fin (4*t+t) := by
  classical
  let E := p.val.1
  let D := p.val.2
  let frozen (i : Fin t) : Fin (4*t) ⊕ Fin t :=
    if h : i.val<E.card then .inl ((E.equivFin.symm ⟨i.val,h⟩).val) else .inr i
  let more (i : Fin D.card) : Fin (4*t) ⊕ Fin t := .inl ((D.equivFin.symm i).val)
  refine (show (Fin t ⊕ Fin D.card) ↪ (Fin (4*t) ⊕ Fin t) from ⟨Sum.elim frozen more,?_⟩).trans
    finSumFinEquiv.toEmbedding
  rintro (i|i) (j|j) eq
  · change frozen i=frozen j at eq
    by_cases hi : i.val<E.card <;> by_cases hj : j.val<E.card <;> simp [frozen,hi,hj] at eq
    · exact congrArg Sum.inl (Fin.ext eq)
    · exact congrArg Sum.inl eq
  · change frozen i=more j at eq
    by_cases hi : i.val<E.card <;> simp [frozen,more,hi] at eq
    exact (disjoint_left.mp p.property.1 (E.equivFin.symm ⟨i.val,hi⟩).property
      (eq ▸ (D.equivFin.symm j).property)).elim
  · change more i=frozen j at eq
    by_cases hj : j.val<E.card <;> simp [frozen,more,hj] at eq
    exact (disjoint_left.mp p.property.1 (E.equivFin.symm ⟨j.val,hj⟩).property
      (eq ▸ (D.equivFin.symm i).property)).elim
  · change more i=more j at eq
    simpa [more] using eq

theorem gaussianNestedLabels_first {t : ℕ} (p : GaussianNestedPair t) (i : Fin p.val.1.card) :
    gaussianNestedLabels p (.inl ⟨i.val,lt_of_lt_of_le i.isLt p.property.2.1⟩)=
      (p.val.1.equivFin.symm i).val.castAdd t := by
  classical
  simp [gaussianNestedLabels,i.isLt]

theorem gaussianNestedLabels_more {t : ℕ} (p : GaussianNestedPair t) (i : Fin p.val.2.card) :
    gaussianNestedLabels p (.inr i)=(p.val.2.equivFin.symm i).val.castAdd t := rfl

def kernelSuffix {t : ℕ} (p : GaussianNestedPair t) : Fin (t-p.val.1.card) ↪ Fin t :=
  ⟨fun i => ⟨p.val.1.card+i.val,by have := i.isLt; have := p.property.2.1; omega⟩,
    fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

#print axioms gaussianNestedLabels
end VolumePaper.MultiEnd
