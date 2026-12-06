import VolumePaper.FixedEndInverseCyclic
import VolumePaper.FixedEndBands

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Active eigenaxis permutation. The top r weights stay on their prescribed
head coordinates, the h−r smallest weights enter the bin means and the middle
weights go cyclically to h bins of d contrasts each. -/
theorem inverse_active_axes {r h d n : ℕ} (rh : r≤h) (size : n=h*(d+1)) :
    ∃ F : (Fin h ⊕ (Σ _i : Fin h,Fin d)) ≃ Fin n,
      (∀ i,(F (.inl i)).val=if i.val<r then i.val else d*h+i.val) ∧
      (∀ i j,(F (.inr ⟨i,j⟩)).val=r+(finProdFinEquiv (j,i)).val) := by
  have dim : n=h+d*h := by rw [size]; ring
  let left (i : Fin h) : Fin n := ⟨if i.val<r then i.val else d*h+i.val,by have := i.isLt; split <;> omega⟩
  let right (x : Σ _i : Fin h,Fin d) : Fin n := ⟨r+(finProdFinEquiv (x.2,x.1)).val,by
    have cap : (finProdFinEquiv (x.2,x.1)).val<d*h := (finProdFinEquiv (x.2,x.1)).isLt
    omega⟩
  let U := Sum.elim left right
  have inj : Function.Injective U := by
    intro i j e
    have eq := congrArg Fin.val e
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        apply congrArg Sum.inl
        apply Fin.ext
        dsimp [U,left] at eq
        split_ifs at eq <;> omega
      | inr z =>
        have cap : (finProdFinEquiv (z.2,z.1)).val<d*h := (finProdFinEquiv (z.2,z.1)).isLt
        change (if i.val<r then i.val else d*h+i.val)=r+(finProdFinEquiv (z.2,z.1)).val at eq
        split_ifs at eq <;> omega
    | inr x =>
      cases j with
      | inl i =>
        have cap : (finProdFinEquiv (x.2,x.1)).val<d*h := (finProdFinEquiv (x.2,x.1)).isLt
        change r+(finProdFinEquiv (x.2,x.1)).val=(if i.val<r then i.val else d*h+i.val) at eq
        split_ifs at eq <;> omega
      | inr y =>
        change r+(finProdFinEquiv (x.2,x.1)).val=r+(finProdFinEquiv (y.2,y.1)).val at eq
        have same := finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel eq))
        rcases x with ⟨x,i⟩; rcases y with ⟨y,j⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
        rfl
  have card : Fintype.card (Fin h ⊕ (Σ _i : Fin h,Fin d))=Fintype.card (Fin n) := by simp [dim,mul_comm]
  have bij := (Fintype.bijective_iff_injective_and_card U).mpr ⟨inj,card⟩
  exact ⟨Equiv.ofBijective U bij,fun _ => rfl,fun _ _ => rfl⟩

end
end VolumePaper.FixedEnd

