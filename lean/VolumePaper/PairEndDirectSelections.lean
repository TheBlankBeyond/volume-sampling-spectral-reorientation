import VolumePaper.PairEndDirectGroupedOrbit

namespace VolumePaper.PairEnd
open Finset
open scoped Classical
noncomputable section

/-- A real selected set either repeats a group, or admits the canonical
missing-group order on all its physical labels. -/
theorem split_group_support {r n : ℕ} (d : Fin (r+1) → ℕ) (p : (Σ i,Fin (d i+1)) ≃ Fin n)
    (I : Finset (Fin n)) (hI : I.card=r) :
    let src := fun x : I => (p.symm x.val).1
    (univ.image src).card<r ∨ ∃ (l : Fin (r+1)) (row : ∀i : Fin r,Fin (d (l.succAbove i)+1))
      (e : Fin r ≃ I),∀i,(e i).val=p ⟨l.succAbove i,row i⟩ := by
  let src (x : I) := (p.symm x.val).1
  let S := univ.image src
  by_cases few : S.card<r
  · exact Or.inl few
  right
  have le : S.card≤r := card_image_le.trans (by simp [hI])
  have cardS : S.card=r := Nat.le_antisymm le (Nat.le_of_not_lt few)
  have cardC : Sᶜ.card=1 := by rw [card_compl,cardS,Fintype.card_fin]; omega
  obtain ⟨l,eq⟩ := card_eq_one.mp cardC
  have mem (j : Fin (r+1)) : j∈S ↔ j≠l := by
    have := congrArg (fun A : Finset (Fin (r+1)) => j∈A) eq
    simp only [mem_compl,mem_singleton] at this
    tauto
  have chosen (i : Fin r) : ∃x : I,src x=l.succAbove i := by
    obtain ⟨x,_,hx⟩ := mem_image.mp ((mem _).mpr (Fin.succAbove_ne _ _))
    exact ⟨x,hx⟩
  choose F hF using chosen
  have inj : Function.Injective F := by
    intro i j h
    exact l.succAbove_right_injective ((hF i).symm.trans ((congrArg src h).trans (hF j)))
  have bij : Function.Bijective F := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨inj,by simp [hI]⟩
  let e := Equiv.ofBijective F bij
  let row (i : Fin r) : Fin (d (l.succAbove i)+1) :=
    Fin.cast (congrArg (fun j => d j+1) (hF i)) (p.symm (F i).val).2
  refine ⟨l,row,e,?_⟩
  intro i
  apply p.symm.injective
  rw [Equiv.symm_apply_apply]
  apply Sigma.ext (hF i)
  exact (Fin.heq_ext_iff (congrArg (fun j => d j+1) (hF i))).2 rfl

end
end VolumePaper.PairEnd
