import VolumePaper.FixedEndBandMean
import VolumePaper.MultiEndOrder

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The physical volume mean of a spectrum exceeds the retained mean by
at most (k+1) times the total mass of the deleted spectral coordinates. -/
theorem band_deletion_physical_mean {n m q k : ℕ} (hk : k≤m) (e : (Fin m ⊕ Fin q) ≃ Fin n)
    (v : Fin n → ℝ) (hv : ∀ j,0<v j) :
    y v k≤y (fun j => v (e (.inl j))) k+((k:ℝ)+1)*∑ j,v (e (.inr j)) := by
  obtain hdim : q+m=n := by
    have h := Fintype.card_congr e
    simpa [Nat.add_comm] using h
  subst n
  let σ : Equiv.Perm (Fin (q+m)) := finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans e)
  let B := fun i => v (e (.inr i))
  let H := fun i => v (e (.inl i))
  have perm : List.ofFn B++List.ofFn H=List.ofFn (v ∘ σ) := by
    rw [List.ofFn_add]
    congr 1 <;> apply congrArg List.ofFn <;> funext i <;> simp [B,H,σ]
    change v (e (.inr i))=v (e (finSumFinEquiv.symm (i.castAdd m)).swap)
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  have h := (finite_band_mean (List.ofFn B) (List.ofFn H) (List.forall_mem_ofFn_iff.mpr (fun i => hv _))
    (List.forall_mem_ofFn_iff.mpr (fun i => hv _)) (by simpa using hk)).2
  rw [perm,physical_list_mean,physical_list_mean] at h
  have ym : y (v ∘ σ) k=y v k := by simp [y,universal_elementary_permute]
  simpa only [ym,List.sum_ofFn,B,H] using h

/-- Ordered contiguous head, deleted band, and retained far tail, with
exact label maps into the original coordinate system. -/
theorem physical_band_split {n r b : ℕ} (hrb : r≤b) (hbn : b≤n) (v : Fin n → ℝ)
    (mono : Antitone v) :
    ∃ (e : (Fin (r+(n-b)) ⊕ Fin (b-r)) ≃ Fin n)
      (w : Fin (r+(n-b)) → ℝ), w=(fun i => v (e (.inl i))) ∧ Antitone w ∧
      (∀ i : Fin r,w (i.castAdd (n-b))=v ⟨i.val,by have := i.isLt; omega⟩) ∧
      (∀ j : Fin (n-b),w (j.natAdd r)=v ⟨b+j.val,by have := j.isLt; omega⟩) ∧
      ∀ i : Fin (b-r),v (e (.inr i))=v ⟨r+i.val,by have := i.isLt; omega⟩ := by
  let f (i : Fin (r+(n-b))) : Fin n :=
    ⟨if i.val<r then i.val else b+(i.val-r),by have := i.isLt; split <;> omega⟩
  let g (i : Fin (b-r)) : Fin n := ⟨r+i.val,by have := i.isLt; omega⟩
  let t : (Fin (r+(n-b)) ⊕ Fin (b-r)) → Fin n := Sum.elim f g
  have bij : Function.Bijective t := by
    constructor
    · intro x y he
      have eq := congrArg Fin.val he
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          apply congrArg Sum.inl; apply Fin.ext
          dsimp [t,f] at eq; split_ifs at eq <;> omega
        | inr j =>
          dsimp [t,f,g] at eq
          have := j.isLt; split_ifs at eq <;> omega
      | inr i =>
        cases y with
        | inl j =>
          dsimp [t,f,g] at eq
          have := i.isLt; split_ifs at eq <;> omega
        | inr j =>
          apply congrArg Sum.inr; apply Fin.ext
          change r+i.val=r+j.val at eq; omega
    · intro i
      have hi := i.isLt
      by_cases a : i.val<r
      · refine ⟨.inl ⟨i.val,by omega⟩,Fin.ext ?_⟩
        simp [t,f,a]
      by_cases c : i.val<b
      · refine ⟨.inr ⟨i.val-r,by omega⟩,Fin.ext ?_⟩
        dsimp [t,g]; omega
      · refine ⟨.inl ⟨r+(i.val-b),by omega⟩,Fin.ext ?_⟩
        dsimp [t,f]; split <;> omega
  let e := Equiv.ofBijective t bij
  refine ⟨e,v ∘ f,rfl,?_,?_,?_,fun _ => rfl⟩
  · intro i j h
    apply mono
    change (if i.val<r then i.val else b+(i.val-r))≤(if j.val<r then j.val else b+(j.val-r))
    change i.val≤j.val at h
    split_ifs <;> omega
  · intro i
    apply congrArg v; apply Fin.ext; simp [f,i.isLt]
  · intro j
    apply congrArg v; apply Fin.ext; simp [f,Fin.val_natAdd]

end
end VolumePaper.FixedEnd
