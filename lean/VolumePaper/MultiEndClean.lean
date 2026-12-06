import VolumePaper.MultiEndErrors
import VolumePaper.MultiEndEstimation

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

private theorem sum_supported {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ↪ ι) (F : ι → ℝ) (h : ∀ x,x ∉ Set.range e → F x=0) :
    ∑ x,F x = ∑ j,F (e j) := by
  classical
  have eq := sum_subset (subset_univ (univ.map e))
    (fun x _ hx => h x (by rintro ⟨j,rfl⟩; exact hx (mem_map.mpr ⟨j,mem_univ _,rfl⟩)))
  simpa only [sum_map] using eq.symm

/-- Clean-block physical error bound. The hypotheses are row entries and
disjoint eigenmode labels in one actual orthogonal orientation. Other
measurements and eigenmodes may be arbitrarily correlated. -/
theorem physical_clean_block {n t h : ℕ} (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (d : Fin t → ℕ) (axes : Fin t ⊕ (Σ i,Fin (d i)) ↪ Fin n)
    (obs : Fin t ↪ I) (z : Fin t → ℝ) (U : RMat h t) (f : Fin t → Fin h)
    {L η : ℝ} (hL : 0<L) (hη : 0<η)
    (prior : ∀ j,L≤v (axes (.inl j)))
    (sig : ∀ i j,O (obs i) (axes (.inl j))=z i*U (f i) j)
    (outside : ∀ x : I,x ∉ Set.range obs → ∀ j,O x (axes (.inl j))=0)
    (sep : ∀ i a (x : I),x≠obs i → O x (axes (.inr ⟨i,a⟩))=0)
    (variance : ∀ i,η*(z i)^2 ≤ ∑ a,v (axes (.inr ⟨i,a⟩))*(O (obs i) (axes (.inr ⟨i,a⟩)))^2) :
    η*basisCost U/(1+η*basisCost U/L) ≤
      ∑ j : Fin t, ∑ k,v k*((if axes (.inl j)=k then 1 else 0)-
        ∑ x : I,C (axes (.inl j)) x*O x k)^2 := by
  classical
  let head (j : Fin t) := axes (.inl j)
  let noise (i : Fin t) (a : Fin (d i)) := axes (.inr ⟨i,a⟩)
  let B : Square t := fun j i => C (head j) (obs i)*z i
  let X := U.submatrix f id
  let T := (1 : Square t)-B*X
  let cost (j : Fin t) (k : Fin n) := v k*((if head j=k then 1 else 0)-
    ∑ x : I,C (head j) x*O x k)^2
  have headTerm (j k : Fin t) : cost j (head k) = v (head k)*(T j k)^2 := by
    have eq := sum_supported obs (fun x : I => C (head j) x*O x (head k))
      (fun x hx => by simp only [head,outside x hx k,mul_zero])
    simp only [cost,eq,head,axes.injective.eq_iff,Sum.inl.injEq,sig]
    congr 2
    simp [T,B,X,Matrix.sub_apply,Matrix.one_apply,Matrix.mul_apply,Matrix.submatrix_apply,
      head,mul_assoc]
  have noiseTerm (j i : Fin t) (a : Fin (d i)) :
      cost j (noise i a) = (C (head j) (obs i))^2*
        (v (noise i a)*(O (obs i) (noise i a))^2) := by
    have diff : head j ≠ noise i a := by
      intro he
      cases (axes.injective he)
    have s : (∑ x : I,C (head j) x*O x (noise i a))=C (head j) (obs i)*O (obs i) (noise i a) := by
      apply sum_eq_single (obs i)
      · intro x _ hn
        rw [show O x (noise i a)=0 from sep i a x hn,mul_zero]
      · simp
    dsimp only [cost]
    rw [if_neg diff,s]
    ring
  have perRow (j : Fin t) : (L • (T*Tᵀ)+η • (B*Bᵀ)) j j ≤ ∑ k,cost j k := by
    have first := sum_le_sum (s:=univ) (fun k _ =>
      mul_le_mul_of_nonneg_right (prior k) (sq_nonneg (T j k)))
    have second (i) : η*(B j i)^2 ≤ ∑ a,cost j (noise i a) := by
      simp_rw [noiseTerm]
      rw [←mul_sum]
      dsimp only [B]
      calc
        _ = (C (head j) (obs i))^2*(η*z i^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (variance i) (sq_nonneg _)
    have headBound : L*(T*Tᵀ) j j ≤ ∑ k,cost j (head k) := by
      simp_rw [headTerm]
      simpa [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Finset.mul_sum] using first
    have noiseBound : η*(B*Bᵀ) j j ≤ ∑ i,∑ a,cost j (noise i a) := by
      simpa [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Finset.mul_sum] using
        (sum_le_sum (s:=univ) (fun i _ => second i))
    have subset := sum_le_sum_of_subset_of_nonneg (f:=cost j) (subset_univ (univ.map axes))
      (fun k _ _ => mul_nonneg (hv k).le (sq_nonneg _))
    rw [sum_map,Fintype.sum_sum_type,Fintype.sum_sigma] at subset
    exact (add_le_add headBound noiseBound).trans subset
  have est := direct_block_estimator U f B hL hη
  exact est.trans (sum_le_sum (s:=univ) (fun j _ => perRow j))

#print axioms physical_clean_block
end VolumePaper.MultiEnd
