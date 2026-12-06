import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open VolumePaper.Model

/-- Removing the weak selected heads keeps the first strong heads and
all original tail axes with the same observation budget. -/
theorem original_direct_head_subgame {k m r : ℕ} (rk : r≤k) (room : k≤r+m)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) :
    ∃z : Fin (r+m)→ℝ,(∀i,0<z i) ∧
      (∀i : Fin r,z (i.castAdd m)=v ((i.castLE rk).castAdd m)) ∧
      (∀i : Fin m,z (i.natAdd r)=v (i.natAdd k)) ∧ x z k≤x v k := by
  let l := k-r
  have sz : r+l=k := by dsimp [l];omega
  let kh : (Fin r⊕Fin l)≃Fin k := finSumFinEquiv.trans (finCongr sz)
  let e : (Fin (r+m)⊕Fin l)≃Fin (k+m) :=
    (((((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin l))).trans (Equiv.sumAssoc _ _ _)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))).trans (Equiv.sumAssoc _ _ _).symm).trans
      (Equiv.sumCongr kh (Equiv.refl _))).trans finSumFinEquiv
  let z (i : Fin (r+m)) := v (e (.inl i))
  refine ⟨z,fun _=>vp _,?_,?_,prefix_subgame room (by omega) e v vp⟩
  · intro i
    change v (e (.inl (finSumFinEquiv (.inl i))))=_
    simp [e,kh]
    rfl
  · intro i
    change v (e (.inl (finSumFinEquiv (.inr i))))=_
    simp [e,kh]

#print axioms original_direct_head_subgame
end VolumePaper.MultiEnd
