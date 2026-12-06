import VolumePaper.PairEndDirectPhysicalFloor
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped BigOperators Classical MatrixOrder
noncomputable section

theorem nonneg_product_trace {ι : Type*} [Fintype ι] (P Q : Matrix ι ι ℝ) (hp : P.PosSemidef)
    (hq : Q.PosSemidef) : 0≤(P*Q).trace := by
  obtain ⟨Z,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq.nonneg
  have H := (hp.mul_mul_conjTranspose_same Z).trace_nonneg
  rw [trace_mul_cycle,Matrix.mul_assoc] at H
  rw [trace_mul_comm,Matrix.mul_assoc]
  exact H

/-- The original physical cross-pair correction after using just the sharp
tail moment cap, before applying any inverse-head or determinant inequality. -/
theorem actual_interpolation_correction {n r : ℕ} (v : Fin n → ℝ) (vp : ∀i,0<v i) (O : Square n)
    (ho : Orthogonal O) (head : Fin r ↪ Fin n) (I : Finset (Fin n)) (e : Fin r ≃ I)
    (a : ℝ) (ap : 0≤a) (tail : ∀j,j∉matchedPositions head → v j≤a)
    (unit : (O.submatrix (fun j => (e j).val) head).det≠0) :
    let w := fun j => if j∈matchedPositions head then 0 else v j
    let z := fun j => (e j).val
    let X := O.submatrix z head
    let T := orientation w O
    let Q := X⁻¹*T.submatrix z z*X⁻¹ᵀ
    let D := diagonal (fun j => v (head j))
    (∑j,w j)+Q.trace-((D+Q)⁻¹*(Q*Q+a • Q)).trace≤residual (orientation v O) I := by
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
  obtain ⟨qpos,_,eq⟩ := spectral_cross_correction I _ T (orientation_posDef v vp O ho) W D dp tp orth WT split qunit
  let C := P⁻¹*principal T I*P⁻¹ᵀ
  let E := P⁻¹*principal (T*T) I*P⁻¹ᵀ
  have Cap := correction_tail_cap I T a (physical_squared_tail_cap w a wn wc O ho) P⁻¹
  change (a • C-E).PosSemidef at Cap
  change C.PosSemidef at qpos
  have H := nonneg_product_trace _ _ (dp.add_posSemidef qpos).inv.posSemidef Cap
  rw [Matrix.mul_sub,trace_sub] at H
  change residual (orientation v O) I=T.trace+C.trace-((D+C)⁻¹*(C*C+E)).trace at eq
  have lower : T.trace+C.trace-((D+C)⁻¹*(C*C+a • C)).trace≤residual (orientation v O) I := by
    rw [eq,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add];linarith only [H]
  let D₀ := diagonal (fun j => v (head j))
  have deq : D=D₀.submatrix e.symm e.symm := by
    ext i j
    by_cases ij : i=j <;> simp [D,D₀,diagonal_apply,ij,e.symm.injective.eq_iff]
  change C=Q.submatrix e.symm e.symm at qeq
  rw [deq,qeq] at lower
  change T.trace+(Q.submatrix e.symm e.symm).trace-
    (((D₀+Q).submatrix e.symm e.symm)⁻¹ *
      ((Q.submatrix e.symm e.symm)*(Q.submatrix e.symm e.symm)+(a • Q).submatrix e.symm e.symm)).trace≤_ at lower
  rw [inv_submatrix_equiv,submatrix_mul_equiv] at lower
  change T.trace+(Q.submatrix e.symm e.symm).trace-
    ((((D₀+Q)⁻¹).submatrix e.symm e.symm)*((Q*Q+a • Q).submatrix e.symm e.symm)).trace≤_ at lower
  rw [submatrix_mul_equiv] at lower
  rw [show (Q.submatrix e.symm e.symm).trace=Q.trace from e.symm.sum_comp (fun j => Q j j),
    show (((D₀+Q)⁻¹*(Q*Q+a • Q)).submatrix e.symm e.symm).trace=((D₀+Q)⁻¹*(Q*Q+a • Q)).trace from
      e.symm.sum_comp (fun j => ((D₀+Q)⁻¹*(Q*Q+a • Q)) j j),show T.trace=∑j,w j from tr] at lower
  exact lower

end
end VolumePaper.PairEnd

