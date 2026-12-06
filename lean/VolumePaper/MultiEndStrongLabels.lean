import VolumePaper.PairEndConcentrationRigidity
import VolumePaper.MultiEndStrongInverseCut

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

theorem original_game_relabel {n m k : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i) (kn : k<n)
    (e : Fin m≃Fin n) : x (v ∘ e) k=x v k := by
  have eq : m=n := by simpa using Fintype.card_congr e
  subst m
  have h := VolumePaper.PairEnd.rho_permute v e k
  simp only [rho,y,universal_elementary_permute] at h
  exact (div_left_inj' (universal_y_positive kn v vp).ne').mp h

/-- Place the actual retained and omitted eigenvalues in their respective
blocks, without changing the original physical game value. -/
theorem strong_labels_game {n k : ℕ} (v : Fin n→ℝ) (vp : ∀i,0<v i) (kn : k<n)
    (P : Finset (Fin n)) (c : ℝ) (cp : 0<c) {t : ℝ} (weak : ∀i∉P,(v i)⁻¹≤t) :
    ∃(z : Fin (P.card+Pᶜ.card)→ℝ) (w : Fin P.card→ℝ),
      (∀i,0<z i) ∧ x z k=x v k ∧ (∀i,0<w i) ∧ (∀i,w i≤c) ∧
      (∀i,w i≤z (i.castAdd Pᶜ.card)) ∧ (∀j : Fin Pᶜ.card,(z (j.natAdd P.card))⁻¹≤t) ∧
      (∑i,w i)=∑j∈P,min (v j) c := by
  classical
  let J := Pᶜ
  let second : J≃{i : Fin n // i∉P} := Equiv.subtypeEquivRight (fun i=>by simp [J])
  let both := (Equiv.sumCongr P.equivFin.symm (J.equivFin.symm.trans second)).trans (Equiv.sumCompl (fun i=>i∈P))
  let e : Fin (P.card+J.card)≃Fin n := finSumFinEquiv.symm.trans both
  let w (j : Fin P.card) := min (v (P.equivFin.symm j)) c
  have head (i : Fin P.card) : e (i.castAdd J.card)=(P.equivFin.symm i).val := by
    change both (finSumFinEquiv.symm (i.castAdd J.card))=_
    rw [show finSumFinEquiv.symm (i.castAdd J.card)=Sum.inl i from
      finSumFinEquiv.symm_apply_apply (.inl i)]
    rfl
  have tail (i : Fin J.card) : e (i.natAdd P.card)=(J.equivFin.symm i).val := by
    change both (finSumFinEquiv.symm (i.natAdd P.card))=_
    rw [show finSumFinEquiv.symm (i.natAdd P.card)=Sum.inr i from
      finSumFinEquiv.symm_apply_apply (.inr i)]
    rfl
  refine ⟨v ∘ e,w,fun i=>vp _,original_game_relabel v vp kn e,
    fun i=>lt_min (vp _) cp,fun i=>min_le_right _ _,?_,?_,?_⟩
  · intro i
    change min (v (P.equivFin.symm i)) c≤v (e (i.castAdd J.card))
    rw [head]; exact min_le_left _ _
  · intro j; simp only [Function.comp_apply,tail]
    exact weak _ (mem_compl.mp (J.equivFin.symm j).property)
  · dsimp only [w]
    rw [P.equivFin.symm.sum_comp (fun i : P=>min (v i) c)]
    exact Finset.sum_coe_sort P (fun j=>min (v j) c)

#print axioms strong_labels_game
end VolumePaper.MultiEnd
