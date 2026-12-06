import VolumePaper.PairEndDirectSupport
import VolumePaper.FixedEndSpectralRows

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped BigOperators Classical
noncomputable section

/-- An arbitrary ordering of the r selected physical coordinates may be used
to compute the correction. The ambient spectrum is positive and unmodified. -/
theorem actual_cross_support_floor {n r : ℕ} (v : Fin n → ℝ) (vp : ∀i,0<v i) (O : Square n)
    (ho : Orthogonal O) (head : Fin r ↪ Fin n) (I : Finset (Fin n)) (e : Fin r ≃ I)
    (b a : ℝ) (bp : 0<b) (ap : 0≤a) (hhead : ∀j,b≤v (head j))
    (tail : ∀j,j∉matchedPositions head → v j≤a)
    (unit : (O.submatrix (fun j => (e j).val) head).det≠0) :
    let w := fun j => if j∈matchedPositions head then 0 else v j
    let z := fun j => (e j).val
    let X := O.submatrix z head
    let T := orientation w O
    let Q := X⁻¹*T.submatrix z z*X⁻¹ᵀ
    (∑j,w j)+Q.trace-((Q*Q).trace+a*Q.trace)/b≤residual (orientation v O) I := by
  let w := fun j => if j∈matchedPositions head then 0 else v j
  let T := orientation w O
  let U := O.submatrix id head
  let W := O.submatrix id (fun j : I => head (e.symm j))
  let D := diagonal (fun j : I => v (head (e.symm j)))
  let z := fun j => (e j).val
  let X := O.submatrix z head
  let P := W.submatrix (Subtype.val : I → Fin n) id
  let Q := X⁻¹*T.submatrix z z*X⁻¹ᵀ
  obtain ⟨dec,pu,_,tu,tr,_⟩ := physical_head_tail_split head v vp O ho
  have wn (j) : 0≤w j := by dsimp only [w]; split <;> first | exact le_rfl | exact (vp _).le
  have wc (j) : w j≤a := by dsimp only [w]; split <;> first | exact ap | exact tail _ ‹_›
  have tp : T.PosSemidef := (posSemidef_diagonal_iff.mpr wn).mul_mul_conjTranspose_same O
  have dp : D.PosDef := posDef_diagonal_iff.mpr (fun _ => vp _)
  have scaled : (D-b • 1).PosSemidef := by
    have eq : D-b • 1=diagonal (fun j : I => v (head (e.symm j))-b) := by
      ext i j
      by_cases h : i=j <;> simp [D,diagonal_apply,Matrix.one_apply,h]
    rw [eq]
    exact posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (hhead _))
  have orth : Wᵀ*W=1 := by
    ext i j
    change (Uᵀ*U) (e.symm i) (e.symm j)=_
    rw [show Uᵀ*U=1 from pu]
    simp [Matrix.one_apply,e.symm.injective.eq_iff]
  have WT : T*W=0 := by
    ext i j
    change (T*U) i (e.symm j)=0
    rw [show T*U=0 from tu]
    rfl
  have split : orientation v O=W*D*Wᵀ+T := by
    rw [dec]
    congr 1
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [D,Matrix.mul_diagonal,Matrix.transpose_apply,submatrix_apply,W,id_eq,Function.comp_apply]
    exact (e.symm.sum_comp (fun y => O i (head y)*v (head y)*O j (head y))).symm
  have pre : P=X.submatrix e.symm e.symm := by ext i j; simp [P,W,X,z]
  have tcomp : principal T I=(T.submatrix z z).submatrix e.symm e.symm := by ext i j; simp [principal,z]
  have qunit : P.det≠0 := by rw [pre,det_submatrix_equiv_self]; exact unit
  have qeq : P⁻¹*principal T I*P⁻¹ᵀ=Q.submatrix e.symm e.symm := by
    rw [pre,tcomp,inv_submatrix_equiv,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  have floor := spectral_support_floor I _ T (orientation_posDef v vp O ho) W D dp tp orth WT split qunit a b bp
    scaled (physical_squared_tail_cap w a wn wc O ho)
  change T.trace+(P⁻¹*principal T I*P⁻¹ᵀ).trace-_≤_ at floor
  rw [qeq,submatrix_mul_equiv,show (Q.submatrix e.symm e.symm).trace=Q.trace from e.symm.sum_comp (fun j => Q j j),
    show ((Q*Q).submatrix e.symm e.symm).trace=(Q*Q).trace from e.symm.sum_comp (fun j => (Q*Q) j j),
    show T.trace=∑j,w j from tr] at floor
  exact floor

end
end VolumePaper.PairEnd
