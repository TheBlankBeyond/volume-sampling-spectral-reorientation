import VolumePaper.MultiEndDirectTailCoordinates

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model

noncomputable def directSignalLabels {N d r b : ℕ} (α : (Fin r⊕Fin b)≃Fin N) :
    Fin ((d+1)*N) ≃ (Fin r⊕(Fin b⊕Fin (N*d))) :=
  (((@finProdFinEquiv (d+1) N).symm.trans (directCoreSplit N d).symm).trans
    (Equiv.sumCongr α.symm ((Equiv.prodComm (Fin d) (Fin N)).trans finProdFinEquiv))).trans
    (Equiv.sumAssoc _ _ _)

theorem direct_signal_labels {N d r b : ℕ} (α : (Fin r⊕Fin b)≃Fin N) :
    let z := directSignalLabels (d:=d) α
    (∀i : Fin r,z (finProdFinEquiv (0,α (.inl i)))=.inl i) ∧
    (∀i : Fin b,z (finProdFinEquiv (0,α (.inr i)))=.inr (.inl i)) ∧
    ∀a : Fin d,∀i : Fin N,z (finProdFinEquiv (a.succ,i))=.inr (.inr (finProdFinEquiv (i,a))) := by
  refine ⟨?_,?_,?_⟩
  · intro i; simp [directSignalLabels,directCoreSplit]
  · intro i; simp [directSignalLabels,directCoreSplit]
  · intro a i; simp [directSignalLabels,directCoreSplit]

/-- The precise eigenaxis bijection in the compact original subgame,
including bridge axes, cyclic contrast batches and arbitrary fine piles. -/
theorem original_direct_labels {N d r b y m : ℕ} (α : (Fin r⊕Fin b)≃Fin N)
    (size : b+(N*d+y)=m) (q : Fin ((d+1)*N)→ℕ) (g : (Σi,Fin (q i))≃Fin y) :
    let t := directTailCoordinates size
    let lab := @finProdFinEquiv (d+1) N
    ∃f : (Fin ((d+1)*N)⊕(Σi,Fin (q i)))≃Fin (r+m),
      (∀i : Fin r,f (.inl (lab (0,α (.inl i))))=i.castAdd m) ∧
      (∀i : Fin b,f (.inl (lab (0,α (.inr i))))=(t (.inl i)).natAdd r) ∧
      (∀a : Fin d,∀i : Fin N,f (.inl (lab (a.succ,i)))=(t (.inr (.inl (finProdFinEquiv (i,a))))).natAdd r) ∧
      ∀i j,f (.inr ⟨i,j⟩)=(t (.inr (.inr (g ⟨i,j⟩)))).natAdd r := by
  let t := directTailCoordinates size
  let lev := directSignalLabels (d:=d) α
  let assoc := (Equiv.sumAssoc (Fin r) (Fin b⊕Fin (N*d)) (Fin y)).trans
    (Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.sumAssoc (Fin b) (Fin (N*d)) (Fin y)))
  let f := (((Equiv.sumCongr lev g).trans assoc).trans (Equiv.sumCongr (Equiv.refl (Fin r)) t)).trans finSumFinEquiv
  have eq := direct_signal_labels (d:=d) α
  refine ⟨f,?_,?_,?_,fun i j=>rfl⟩
  · intro i
    change finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) t) (assoc (.inl (lev (finProdFinEquiv (0,α (.inl i)))))))=_
    rw [show lev (finProdFinEquiv (0,α (.inl i)))=.inl i from eq.1 i]; rfl
  · intro i
    change finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) t) (assoc (.inl (lev (finProdFinEquiv (0,α (.inr i)))))))=_
    rw [show lev (finProdFinEquiv (0,α (.inr i)))=.inr (.inl i) from eq.2.1 i]; rfl
  · intro a i
    change finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) t) (assoc (.inl (lev (finProdFinEquiv (a.succ,i))))))=_
    rw [show lev (finProdFinEquiv (a.succ,i))=.inr (.inr (finProdFinEquiv (i,a))) from eq.2.2 a i]; rfl

#print axioms original_direct_labels
end VolumePaper.MultiEnd
