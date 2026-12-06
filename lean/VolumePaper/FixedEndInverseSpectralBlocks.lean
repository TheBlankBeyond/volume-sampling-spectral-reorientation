import VolumePaper.FixedEndInverseBand

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
noncomputable section

/-- Exact physical partition of a spectrum into retained top atoms and
middle tail on the active block, and the skipped band and bottom suffix
on the reserve block. -/
theorem inverse_spectral_blocks {n r b c N A : ℕ}
    (h₁ : r≤b) (h₂ : b≤c) (h₃ : c≤n)
    (hN : N=r+(c-b)) (hA : A=(b-r)+(n-c)) (v : Fin n→ℝ) :
    ∃ e : Fin N ⊕ Fin A ≃ Fin n,
      (∀ i : Fin N, (e (.inl i)).val=(if i.val<r then i.val else b+(i.val-r))) ∧
      (∀ i : Fin A, (e (.inr i)).val=(if i.val<b-r then r+i.val else c+(i.val-(b-r)))) ∧
      (∑ j : Fin A,v (e (.inr j)))=massAfter v r-massAfter v b+massAfter v c := by
  let f (i : Fin N) : Fin n :=
    ⟨if i.val<r then i.val else b+(i.val-r),by have := i.isLt; split <;> omega⟩
  let g (i : Fin A) : Fin n :=
    ⟨if i.val<b-r then r+i.val else c+(i.val-(b-r)),by have := i.isLt; split <;> omega⟩
  let t : Fin N ⊕ Fin A → Fin n := Sum.elim f g
  have bij : Function.Bijective t := by
    constructor
    · intro x y he
      have eq := congrArg Fin.val he
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          apply congrArg Sum.inl
          apply Fin.ext
          dsimp [t,f] at eq
          split_ifs at eq <;> omega
        | inr j =>
          have h := i.isLt
          have h' := j.isLt
          dsimp [t,f,g] at eq
          split_ifs at eq <;> omega
      | inr i =>
        cases y with
        | inl j =>
          have h := i.isLt
          have h' := j.isLt
          dsimp [t,f,g] at eq
          split_ifs at eq <;> omega
        | inr j =>
          apply congrArg Sum.inr
          apply Fin.ext
          dsimp [t,g] at eq
          split_ifs at eq <;> omega
    · intro i
      have hi := i.isLt
      by_cases a : i.val<r
      · refine ⟨.inl ⟨i.val,by omega⟩,Fin.ext ?_⟩
        simp [t,f,a]
      by_cases d : i.val<b
      · refine ⟨.inr ⟨i.val-r,by omega⟩,Fin.ext ?_⟩
        dsimp [t,g]
        split <;> omega
      by_cases z : i.val<c
      · refine ⟨.inl ⟨r+(i.val-b),by omega⟩,Fin.ext ?_⟩
        dsimp [t,f]
        split <;> omega
      · refine ⟨.inr ⟨(b-r)+(i.val-c),by omega⟩,Fin.ext ?_⟩
        dsimp [t,g]
        split <;> omega
  let e := Equiv.ofBijective t bij
  refine ⟨e,fun _ => rfl,fun _ => rfl,?_⟩
  let g' (i : Fin ((b-r)+(n-c))) := g (Fin.cast hA.symm i)
  have hcast := (finCongr hA.symm).sum_comp (fun i => v (g i))
  change (∑ i,v (g' i))=(∑ i,v (g i)) at hcast
  change (∑ i,v (g i))=_
  rw [←hcast,Fin.sum_univ_add]
  have band (i : Fin (b-r)) : (g' (i.castAdd (n-c))).val=r+i.val := by
    simp [g',g,i.isLt]
  have far (i : Fin (n-c)) : (g' (i.natAdd (b-r))).val=c+i.val := by
    dsimp only [g',g]
    simp [Fin.val_natAdd]
  have fb : ∑ i : Fin (b-r),v (g' (i.castAdd (n-c)))=
      ∑ i : Fin (b-r),v ⟨r+i.val,by have := i.isLt; omega⟩ := by
    exact sum_congr rfl (fun i _ => congrArg v (Fin.ext (band i)))
  have ff : ∑ i : Fin (n-c),v (g' (i.natAdd (b-r)))=massAfter v c := by
    apply sum_bij (fun i _ => g' (i.natAdd (b-r)))
    · intro i _
      simp [far]
    · intro i _ j _ h
      have e := congrArg Fin.val h
      rw [far,far] at e
      exact Fin.ext (by omega)
    · intro j hj
      simp only [mem_filter,mem_univ,true_and] at hj
      have jn := j.isLt
      refine ⟨⟨j.val-c,by omega⟩,mem_univ _,Fin.ext ?_⟩
      rw [far]
      dsimp
      omega
    · intros
      rfl
  rw [fb,ff]
  linarith only [split_mass_after v h₁ (h₂.trans h₃)]

#print axioms inverse_spectral_blocks

end
end VolumePaper.FixedEnd
