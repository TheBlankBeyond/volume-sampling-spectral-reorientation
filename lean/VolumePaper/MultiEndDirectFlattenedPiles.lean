import VolumePaper.MultiEndDirectSubtypeCore

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- The Schur--Horn pile lift preserves a completely specified physical core,
including the internal orthogonal orientation on the complementary bridge. -/
theorem direct_fixed_pile_lift {p n : ℕ} (d : Fin p→ℕ) (w : ∀i,Fin (d i)→ℝ)
    (wp : ∀i j,0<w i j) (e : (Σi,Fin (d i+1))≃Fin n) (f : (Fin p⊕(Σi,Fin (d i)))≃Fin n)
    (M : Square p) (mo : Orthogonal M) :
    ∃(O : Square n) (P : ∀i,Square (d i+1)), Orthogonal O ∧ (∀i,Orthogonal (P i)) ∧
      (∀i a j,O (e ⟨i,a⟩) (f (.inl j))=P i a 0*M i j) ∧
      (∀i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ) ∧
      (∀i j,i≠j → ∀a z,O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0) ∧
      ∀i a, P i a 0≠0 ∧ (∑j,w i j*(P i a j.succ)^2)=(∑j,w i j)*(P i a 0)^2 := by
  obtain ⟨O,W,P,ort,_,po,fix,sig,on,off,mass⟩ := orient_noise_piles d w wp e f
    (Function.Embedding.refl (Fin p)) M mo
  have Eq : W=M := by ext i j;exact fix i j
  exact ⟨O,P,ort,po,Eq ▸ sig,on,off,mass⟩

/-- The complete subtype basis can serve as the signal core of arbitrary
local piles at the available physical population. -/
theorem direct_flattened_piles {N d p n : ℕ} (labels : DirectCells d N ≃ Fin p)
    (b : Fin p→ℕ) (w : ∀i,Fin (b i)→ℝ) (wp : ∀i j,0<w i j)
    (e : (Σi,Fin (b i+1))≃Fin n) (f : (Fin p⊕(Σi,Fin (b i)))≃Fin n)
    (P : Square (d+1)) (Q : Fin (d+1)→Square N) (po : Orthogonal P) (qo : ∀j,Orthogonal (Q j)) :
    ∃(O : Square n) (H : ∀i,Square (b i+1)), Orthogonal O ∧ (∀i,Orthogonal (H i)) ∧
      (∀(a j : Fin (d+1)) (i t : Fin N) (k : Fin (b (labels (a,i))+1)),
        O (e ⟨labels (a,i),k⟩) (f (.inl (labels (j,t))))=H (labels (a,i)) k 0*(P a j*Q j i t)) ∧
      (∀i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=H i a j.succ) ∧
      (∀i j,i≠j → ∀a z,O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0) ∧
      ∀i a,H i a 0≠0 ∧ (∑j,w i j*(H i a j.succ)^2)=(∑j,w i j)*(H i a 0)^2 := by
  let M := (directSubtypeBasis P Q).submatrix labels.symm labels.symm
  have mo : Orthogonal M := by
    unfold Orthogonal Parseval M
    rw [transpose_submatrix,submatrix_mul_equiv,direct_subtype_basis_orthogonal P Q po qo,submatrix_one_equiv]
  obtain ⟨O,H,ort,ho,sig,on,off,mass⟩ := direct_fixed_pile_lift b w wp e f M mo
  refine ⟨O,H,ort,ho,?_,on,off,mass⟩
  intro a j i t k
  rw [sig]
  simp [M,direct_subtype_basis_entry]

end VolumePaper.MultiEnd

