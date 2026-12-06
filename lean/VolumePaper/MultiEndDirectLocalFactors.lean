import VolumePaper.MultiEndDirectFlattenedPiles
import VolumePaper.MultiEndDirectPhysicalSources

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

/-- Local pile axes in their original spectral coordinates. The Gram vanishes
between distinct cells even when some head loadings have different signs. -/
theorem direct_local_pile_gram {n p y : ℕ} (b : Fin p→ℕ) (w : ∀i,Fin (b i)→ℝ)
    (wp : ∀i j,0≤w i j) (e : (Σi,Fin (b i+1))≃Fin n)
    (f : (Fin p⊕(Σi,Fin (b i)))≃Fin n) (z : Fin y≃(Σi,Fin (b i)))
    (O : Square n) (H : ∀i,Square (b i+1))
    (on : ∀i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=H i a j.succ)
    (off : ∀i j,i≠j → ∀a t,O (e ⟨i,a⟩) (f (.inr ⟨j,t⟩))=0)
    (mass : ∀i a,(∑j,w i j*(H i a j.succ)^2)=(∑j,w i j)*(H i a 0)^2)
    (I : Finset (Fin n)) :
    let Y := directNoiseFactor O I (fun j=>f (.inr (z j))) (fun j=>w (z j).1 (z j).2)
    let cell (x:I) := (e.symm x.val).1
    let row (x:I) := (e.symm x.val).2
    (∀x:I,(Y*Yᵀ) x x=(H (cell x) (row x) 0)^2*∑i,w (cell x) i) ∧
    ∀x t:I,cell x≠cell t → (Y*Yᵀ) x t=0 := by
  classical
  let F (a : Fin n) (j : Σi,Fin (b i)) := O a (f (.inr j))*sqrt (w j.1 j.2)
  have gram (x t : I) :
      ((directNoiseFactor O I (fun j=>f (.inr (z j))) (fun j=>w (z j).1 (z j).2))*
        (directNoiseFactor O I (fun j=>f (.inr (z j))) (fun j=>w (z j).1 (z j).2))ᵀ) x t=
        ∑j : Fin p,∑k : Fin (b j),F x.val ⟨j,k⟩*F t.val ⟨j,k⟩ := by
    rw [←Fintype.sum_sigma']
    exact Fintype.sum_equiv z _ _ (fun _=>rfl)
  have vanish (i j : Fin p) (a : Fin (b i+1)) (k : Fin (b j)) (ne : i≠j) :
      F (e ⟨i,a⟩) ⟨j,k⟩=0 := by simp [F,off i j ne a k]
  have diag (i : Fin p) (a : Fin (b i+1)) : (∑j : Fin p,∑k : Fin (b j),F (e ⟨i,a⟩) ⟨j,k⟩*F (e ⟨i,a⟩) ⟨j,k⟩)=(H i a 0)^2*∑t,w i t := by
    rw [sum_eq_single i]
    · rw [mul_comm,←mass]
      apply sum_congr rfl;intro j _
      change (O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))*sqrt (w i j))*(O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))*sqrt (w i j))=_
      rw [on,←sq,mul_pow,sq_sqrt (wp i j),mul_comm]
    · intro j _ ne;exact sum_eq_zero (fun k _=>by rw [vanish _ _ _ _ ne.symm,zero_mul])
    · simp
  dsimp only
  constructor
  · intro x;rw [gram];simpa only [Sigma.eta,Equiv.apply_symm_apply] using diag (e.symm x.val).1 (e.symm x.val).2
  · intro x t ne
    rw [gram]
    obtain ⟨⟨i,a⟩,ei⟩ := e.surjective x.val
    obtain ⟨⟨j,c⟩,ej⟩ := e.surjective t.val
    simp only [←ei,←ej,Equiv.symm_apply_apply] at ne ⊢
    apply sum_eq_zero;intro k _
    apply sum_eq_zero;intro v _
    by_cases hit:i=k
    · subst k;rw [vanish _ _ _ _ ne.symm,mul_zero]
    · rw [vanish _ _ _ _ hit,zero_mul]

end
end VolumePaper.MultiEnd



