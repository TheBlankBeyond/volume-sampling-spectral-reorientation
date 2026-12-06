import VolumePaper.MultiEndBlockTrace

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- The rows of any selected tuple of the block frame may be input in
arbitrary physical order. Different physical rows may use the same group.
Only the total number of selected rows enters the estimate. -/
theorem selected_copies_floor {ι : Type*} [Fintype ι] [DecidableEq ι] {g h t l : ℕ}
    (U : RMat h t) (f : ι → Fin (h*g))
    (hcount : g*t ≤ Fintype.card ι + l) {D w : ℝ} (hD : 0<D) (hw : 0<w) :
    let R := (copies g U).submatrix f id
    min D⁻¹ ((g-l:ℕ)*basisCost U/(w+D*basisCost U)) ≤
      (D • (1 : Matrix ι ι ℝ) + w • (R*Rᵀ))⁻¹.trace := by
  classical
  let e := @finProdFinEquiv h g
  let u (i : ι) := (e.symm (f i)).1
  let b (i : ι) := (e.symm (f i)).2
  let R := (copies g U).submatrix f id
  let A := D • (1 : Matrix ι ι ℝ) + w • (R*Rᵀ)
  have gramEntry (i j : ι) :
      (R*Rᵀ) i j = if b i=b j then ∑ a,U (u i) a*U (u j) a else 0 := by
    let cols := @finProdFinEquiv t g
    change (∑ a, R i a * R j a) = _
    rw [←cols.sum_comp,Fintype.sum_prod_type]
    have row (i : ι) (a : Fin t) (z : Fin g) :
        R i (cols (a,z)) = if b i=z then U (u i) a else 0 := by
      simp only [R,copies,Matrix.submatrix_apply,id_eq,cols,Equiv.symm_apply_apply,
        blockDiagonal_apply,b,e,u]
    simp_rw [row]
    by_cases eq : b i=b j
    · simp [eq,ite_mul,mul_ite,eq_comm]
    · simp [eq,ite_mul,mul_ite,eq_comm,Ne.symm eq]
  let fiber (z : Fin g) := {i : ι // b i=z}
  let c (z : Fin g) := Fintype.card (fiber z)
  let enum (z : Fin g) : Fin (c z) ≃ fiber z := (Fintype.equivFin _).symm
  let E : (Σ z : Fin g, Fin (c z)) ≃ ι :=
    (Equiv.sigmaCongrRight enum).trans (Equiv.sigmaFiberEquiv b)
  let f' (z : Fin g) (a : Fin (c z)) := u (enum z a).val
  let X (z) := U.submatrix (f' z) id
  let F (z) := D • (1 : Square (c z)) + w • (X z*(X z)ᵀ)
  have hcnt : g*t ≤ (∑ i,c i)+l := by
    have eq := Fintype.card_congr E
    simp only [Fintype.card_sigma,Fintype.card_fin] at eq
    rwa [eq]
  have inside (z : Fin g) (a : Fin (c z)) : b (E ⟨z,a⟩)=z := (enum z a).property
  have hA : A.submatrix E E = blockDiagonal' F := by
    ext ⟨z,a⟩ ⟨y,d⟩
    simp only [A,Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      gramEntry,inside,Matrix.one_apply,blockDiagonal'_apply]
    by_cases eq : z=y
    · subst y
      simp [E.injective.eq_iff,F,X,f',Matrix.mul_apply,Matrix.one_apply,
        Matrix.transpose_apply,Matrix.submatrix_apply,E,Equiv.sigmaFiberEquiv,enum]
      have inj : Function.Injective (fun j : Fin (c z) => ((Fintype.equivFin (fiber z)).symm j).val) :=
        Subtype.val_injective.comp (Fintype.equivFin (fiber z)).symm.injective
      by_cases hd : a=d
      · subst d; simp
      · have hn := fun h => hd (inj h)
        simp [hd,show ((Fintype.equivFin (fiber z)).symm a).val ≠
          ((Fintype.equivFin (fiber z)).symm d).val from hn]
    · have neq : E ⟨z,a⟩ ≠ E ⟨y,d⟩ := fun h => eq (congrArg Sigma.fst (E.injective h))
      simp [eq,neq]
  have floor := inverse_blocks_trace_floor U c f' hcnt hD hw
  change min _ _ ≤ (blockDiagonal' F)⁻¹.trace at floor
  rw [←hA,inv_submatrix_equiv] at floor
  exact floor.trans_eq (E.sum_comp (fun j => A⁻¹ j j))

#print axioms selected_copies_floor
end VolumePaper.MultiEnd
