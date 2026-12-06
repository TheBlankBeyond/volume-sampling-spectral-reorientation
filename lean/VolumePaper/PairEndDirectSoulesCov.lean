import VolumePaper.PairEndDirectPrescribedBasis

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- With equal leading weights in the auxiliary covariance, the common
head rotation preserves the disjoint child blocks exactly. -/
theorem equal_signal_blocks {N n : ℕ} (d : Fin N → ℕ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin N ⊕ (Σ i,Fin (d i))) ≃ Fin n)
    (P : ∀i,Square (d i+1)) (V : Square N) (hV : Orthogonal V) (O : Square n)
    (head : ∀i a j,O (e ⟨i,a⟩) (f (.inl j))=P i a 0*V i j)
    (own : ∀i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ)
    (away : ∀i j,i≠j → ∀a z,O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0)
    (b : ℝ) (u : ∀i,Fin (d i) → ℝ) :
    let val := fun j => (f.symm j).elim (fun _ => b) (fun q => u q.1 q.2)
    let K := orientation val O
    (∀i a z,K (e ⟨i,a⟩) (e ⟨i,z⟩)=orientation (Fin.cons b (u i)) (P i) a z) ∧
    (∀i j,i≠j → ∀a z,K (e ⟨i,a⟩) (e ⟨j,z⟩)=0) := by
  let val := fun j => (f.symm j).elim (fun _ => b) (fun q => u q.1 q.2)
  let K := orientation val O
  have row (i j : Fin N) : (∑k,V i k*V j k)=(1 : Square N) i j := by
    have h := congrFun (congrFun (mul_eq_one_comm.mp hV : V*Vᵀ=1) i) j
    exact h
  have eq (i j) (a : Fin (d i+1)) (z : Fin (d j+1)) :
      K (e ⟨i,a⟩) (e ⟨j,z⟩)=P i a 0*P j z 0*b*(1 : Square N) i j+
        ∑ k : Fin N, ∑l : Fin (d k), O (e ⟨i,a⟩) (f (.inr ⟨k,l⟩))*u k l*O (e ⟨j,z⟩) (f (.inr ⟨k,l⟩)) := by
    rw [show K=orientation val O from rfl,pairtail_orient_entry,←f.sum_comp
      (fun t => O (e ⟨i,a⟩) t*val t*O (e ⟨j,z⟩) t),Fintype.sum_sum_type]
    simp only [val,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,head,Fintype.sum_sigma]
    congr 1
    rw [←row,Finset.mul_sum]
    apply sum_congr rfl
    intro k _;ring
  constructor
  · intro i a z
    change K (e ⟨i,a⟩) (e ⟨i,z⟩)=_
    rw [eq,pairtail_orient_entry,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Matrix.one_apply_eq,mul_one]
    rw [Finset.sum_eq_single i]
    · simp_rw [own]; ring
    · intro k _ h
      simp only [away i k (Ne.symm h),zero_mul,sum_const_zero]
    · simp
  · intro i j h a z
    change K (e ⟨i,a⟩) (e ⟨j,z⟩)=_
    rw [eq,Matrix.one_apply_ne h,mul_zero,zero_add]
    apply sum_eq_zero
    intro k _
    by_cases eq : k=i
    · subst k;simp only [away j i h.symm,mul_zero,sum_const_zero]
    · simp only [away i k (Ne.symm eq),zero_mul,sum_const_zero]

end
end VolumePaper.PairEnd

