import VolumePaper.FixedEndPileCovariance
import VolumePaper.FixedEndSpectralRows

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Enumerate a given physical subset by the separate local subsets it
selects in each group. The enumeration preserves every original label. -/
def selectedPileEquiv {n N : ℕ} (d : Fin N → ℕ) (e : (Σ i,Fin (d i+1)) ≃ Fin n)
    (I : Finset (Fin n)) :
    (Σ i, (univ.filter (fun a : Fin (d i+1) => e ⟨i,a⟩∈I) : Finset _)) ≃ I where
  toFun a := ⟨e ⟨a.1,a.2.val⟩, (mem_filter.mp a.2.property).2⟩
  invFun a := ⟨(e.symm a.val).1,⟨(e.symm a.val).2,mem_filter.mpr
    ⟨mem_univ _,by simpa only [Sigma.eta,Equiv.apply_symm_apply] using a.property⟩⟩⟩
  left_inv := by
    rintro ⟨i,⟨a,ha⟩⟩
    let lift (s : {z : Σ i, Fin (d i+1) // e z∈I}) :
        (Σ i, (univ.filter (fun a : Fin (d i+1) => e ⟨i,a⟩∈I) : Finset _)) :=
      ⟨s.val.1,⟨s.val.2,mem_filter.mpr ⟨mem_univ _,s.property⟩⟩⟩
    let z : Σ i, Fin (d i+1) := ⟨i,a⟩
    have hz : e z∈I := (mem_filter.mp ha).2
    have hh : (⟨e.symm (e z),by simpa using hz⟩ : {z : Σ i,Fin (d i+1) // e z∈I}) = ⟨z,hz⟩ :=
      Subtype.ext (e.symm_apply_apply z)
    exact congrArg lift hh
  right_inv := by intro j; apply Subtype.ext; simp

/-- Extract all the selected labels from one actual global orbit and one
physical subset, reordering the exact noise floor into the physical order. -/
theorem physical_selected_pile_floor {n N : ℕ} (d : Fin N → ℕ)
    (P : ∀ i, Square (d i+1)) (I : Finset (Fin n)) (ell : Fin N → ℝ)
    (e : (Σ i,Fin (d i+1)) ≃ Fin n) (f : (Fin N ⊕ (Σ i, Fin (d i))) ≃ Fin n)
    (O : Square n) (w : Fin n → ℝ) (hw : ∀ i, 0≤w (f (.inl i)))
    (hrow : ∀ i a j, O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ)
    (hcross : ∀ i j, i≠j → ∀ a l, O (e ⟨i,a⟩) (f (.inr ⟨j,l⟩))=0)
    (hq : ∀ i, let J := univ.filter (fun a : Fin (d i+1) => e ⟨i,a⟩∈I)
      let u := fun j : Fin (d i) => w (f (.inr ⟨i,j⟩))
      let v := fun a : J => P i a.val 0
      (principal (orientation (Fin.cons 0 u) (P i)) J-ell i • vecMulVec v v).PosSemidef) :
    let S : Matrix I (Fin N) ℝ := fun a i =>
      let z := e.symm a.val
      if z.1=i then P z.1 z.2 0 else 0
    (principal (orientation w O) I-S*diagonal ell*Sᵀ).PosSemidef := by
  let J i := univ.filter (fun a : Fin (d i+1) => e ⟨i,a⟩∈I)
  let g := selectedPileEquiv d e I
  let F := fun a : (Σ i,J i) => e ⟨a.1,a.2.val⟩
  let S : Matrix (Σ i,J i) (Fin N) ℝ := fun a i => if a.1=i then P a.1 a.2.val 0 else 0
  let R : Matrix I (Fin N) ℝ := S.submatrix g.symm id
  have low := physical_pile_covariance_floor d P J ell e f O w hw hrow hcross hq
  have low' := low.submatrix g.symm
  have same : (S*diagonal ell*Sᵀ).submatrix g.symm g.symm=R*diagonal ell*Rᵀ := by
    ext a b
    change (S*diagonal ell*Sᵀ) (g.symm a) (g.symm b)=(R*diagonal ell*Rᵀ) a b
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,transpose_apply,R,submatrix_apply,id_eq]
  change (((orientation w O).submatrix F F-S*diagonal ell*Sᵀ).submatrix g.symm g.symm).PosSemidef at low'
  change (((orientation w O).submatrix F F).submatrix g.symm g.symm-
    (S*diagonal ell*Sᵀ).submatrix g.symm g.symm).PosSemidef at low'
  rw [same] at low'
  have row (a : I) : F (g.symm a)=a.val := by
    change e (e.symm a.val)=a.val
    exact e.apply_symm_apply _
  have eq : ((orientation w O).submatrix F F).submatrix g.symm g.symm=principal (orientation w O) I := by
    ext a b
    change orientation w O (F (g.symm a)) (F (g.symm b))=_
    rw [row,row]
    rfl
  rw [eq] at low'
  exact low'

end
end VolumePaper.FixedEnd
