import VolumePaper.MultiEndClean
import VolumePaper.MultiEndHidden

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Exact deficient/square dichotomy for the measured physical rows of a
single active block. Repetition of a pile is allowed and costs a whole
unseen head direction in a square block. Independent noise is used only
after distinctness has been established. -/
theorem observed_direct_block {n h t c : ℕ} (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (d : Fin h → ℕ) (axes : Fin t ⊕ (Σ j,Fin (d j)) ↪ Fin n)
    (obs : Fin c ↪ I) (src : Fin c → Fin h) (z : Fin c → ℝ) (U : RMat h t)
    {L η : ℝ} (hL : 0<L) (hη : 0<η)
    (prior : ∀ j,L≤v (axes (.inl j)))
    (sig : ∀ i j,O (obs i) (axes (.inl j))=z i*U (src i) j)
    (outside : ∀ x : I,x ∉ Set.range obs → ∀ j,O x (axes (.inl j))=0)
    (support : ∀ j a (x : I), O x (axes (.inr ⟨j,a⟩))≠0 →
      ∃ i,obs i=x ∧ src i=j)
    (variance : ∀ i,η*(z i)^2 ≤ ∑ a,v (axes (.inr ⟨src i,a⟩))*
      (O (obs i) (axes (.inr ⟨src i,a⟩)))^2) :
    let cost := ∑ j : Fin t, ∑ k,v k*((if axes (.inl j)=k then 1 else 0)-
      ∑ x : I,C (axes (.inl j)) x*O x k)^2
    (c<t → L≤cost) ∧ (c=t → min L (η*basisCost U/(1+η*basisCost U/L))≤cost) := by
  classical
  let head : Fin t ↪ Fin n := Function.Embedding.inl.trans axes
  let X : RMat c t := fun i j => z i*U (src i) j
  constructor
  · intro hc
    exact physical_hidden_block v hv O I C head obs X hL prior sig outside
      (short_block_kernel X hc)
  · intro hc
    subst c
    by_cases inject : Function.Injective src
    · let rows : Fin t ↪ Fin h := ⟨src,inject⟩
      let noise : (Σ i : Fin t,Fin (d (src i))) ↪ (Σ j : Fin h,Fin (d j)) :=
        rows.sigmaMap (fun _ => Function.Embedding.refl _)
      let modes := ((Function.Embedding.refl (Fin t)).sumMap noise).trans axes
      apply (min_le_right _ _).trans
      apply physical_clean_block v hv O I C (fun i => d (src i)) modes obs z U src
        hL hη prior sig outside _ variance
      intro i a x hx
      by_contra nz
      obtain ⟨y,hy,hs⟩ := support (src i) a x nz
      exact hx (hy.symm.trans (congrArg obs (inject hs)))
    · have existsRep : ∃ i j, i≠j ∧ src i=src j := by
        by_contra! h
        apply inject
        intro i j eq
        by_contra ne
        exact h i j ne eq
      obtain ⟨i,j,ne,eq⟩ := existsRep
      have sing : (U.submatrix src id).det=0 :=
        det_zero_of_row_eq ne (by funext a; simp [Matrix.submatrix_apply,eq])
      have fact : X=diagonal z*U.submatrix src id := by
        ext a b
        simp [X,Matrix.diagonal_mul,Matrix.submatrix_apply]
      have sx : X.det=0 := by rw [fact,det_mul,sing,mul_zero]
      apply (min_le_left _ _).trans
      exact physical_hidden_block v hv O I C head obs X hL prior sig outside
        (Matrix.exists_mulVec_eq_zero_iff.mpr sx)

#print axioms observed_direct_block
end VolumePaper.MultiEnd
