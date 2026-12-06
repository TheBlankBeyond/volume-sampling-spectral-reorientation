import VolumePaper.MultiEndContrastPiles
import VolumePaper.MultiEndFlatContrastGroups
import VolumePaper.MultiEndNormalize

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- A single real physical grouping realizes both the cyclic weak-eigenvalue
mass bound and the lower repetition count, leaving the signal axes in place. -/
theorem cyclic_weak_layout {N n t : ℕ} (np : 0<N) (tp : 0<t)
    (base : (Fin N⊕Fin t)≃Fin n) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    {c S : ℝ} (cap : ∀i,(v (base (.inr i)))⁻¹≤c)
    (mass : (∑i : Fin t,(v (base (.inr i)))⁻¹)≤S) :
    ∃(d : Fin N→ℕ) (e : (Σi,Fin (d i+1))≃Fin n)
      (f : (Fin N⊕(Σi,Fin (d i)))≃Fin n),
      (∀i,f (.inl i)=base (.inl i)) ∧ (∀i,t/N≤d i) ∧
      ∀i,(N:ℝ)*(∑j : Fin (d i),(v (f (.inr ⟨i,j⟩)))⁻¹)≤S+N*c := by
  classical
  let u (i : Fin t) := (v (base (.inr i)))⁻¹
  let σ := Tuple.sort (fun i=> -(u i))
  let w (i : Fin t) := u (σ i)
  have hs : Antitone w := fun _ _ le=>neg_le_neg_iff.mp (Tuple.monotone_sort (fun i=> -(u i)) le)
  let pile (i : Fin N) := cyclicContrastPile (m:=t) i
  let d (i : Fin N) := (pile i).card
  let tag (j : Fin t) : Fin N := ⟨j.val%N,Nat.mod_lt _ np⟩
  have mem (i : Fin N) (j : Fin t) : j∈pile i ↔ tag j=i := by
    simp [pile,cyclicContrastPile,tag,Fin.ext_iff]
  let g (i : Fin N) : Fin (d i)≃{j : Fin t // tag j=i} :=
    (pile i).equivFin.symm.trans (Equiv.subtypeEquivRight (mem i))
  let pack := (Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv tag)
  let f := (Equiv.sumCongr (Equiv.refl (Fin N)) (pack.trans σ)).trans base
  refine ⟨d,(pileAxes d).symm.trans f,f,fun _=>rfl,fun i=>cyclic_contrast_count np i,?_⟩
  intro i
  have h := cyclic_contrast_upper np tp w (fun j=>(inv_pos.mpr (vp _)).le) hs i
  have eq : (∑j : Fin (d i),(v (f (.inr ⟨i,j⟩)))⁻¹)=∑j∈pile i,w j := by
    change (∑j : Fin (d i),w (((pile i).equivFin.symm j).val))=_
    rw [(pile i).equivFin.symm.sum_comp (fun j : pile i=>w j),Finset.sum_coe_sort]
  rw [eq]
  apply h.trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (cap _) (Nat.cast_nonneg N))
  change (∑i,u (σ i))≤S
  exact (Equiv.sum_comp σ u).le.trans mass

#print axioms cyclic_weak_layout
end VolumePaper.MultiEnd
