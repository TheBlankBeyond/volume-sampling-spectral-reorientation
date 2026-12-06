import VolumePaper.MultiEndOrder
import VolumePaper.DesignRounding
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- An isotropic finite law has a nonsingular basis of its actual (unscaled)
support rows, independent of their probabilities. -/
theorem isotropic_has_basis {m d : ℕ} {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) : VolumePaper.ProjectorLimit.hasBasis V := by
  classical
  let s (i : Fin m) := Real.sqrt (p i)
  let D := diagonal s
  let U := D*V
  have ss i : s i*s i=p i := by rw [←sq]; exact Real.sq_sqrt (h.positive i).le
  have DD : Dᵀ*D=diagonal p := by
    rw [show D=diagonal s from rfl,diagonal_transpose,diagonal_mul_diagonal]
    exact congrArg diagonal (funext ss)
  have frame : Parseval U := by
    change (D*V)ᵀ*(D*V)=1
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Dᵀ,DD,←Matrix.mul_assoc,←moment_gram,h.moment]
  obtain ⟨J,cj,hj⟩ := VolumePaper.ProjectorLimit.parseval_hasBasis U frame
  let E := diagonal (fun i : J => s i.val)
  have rowsEq : rows U J=E*rows V J := by
    ext i j
    change (diagonal s*V) i.val j=(diagonal (fun i : J => s i.val)*rows V J) i j
    simp [Matrix.diagonal_mul,rows]
  have gg : gram U J=E*gram V J*Eᵀ := by
    simp only [gram,rowsEq,transpose_mul,Matrix.mul_assoc]
  rw [gg,Matrix.det_mul,Matrix.det_mul] at hj
  exact ⟨J,cj,right_ne_zero_of_mul (left_ne_zero_of_mul hj)⟩

/-- Pad a rectangular matrix by a disjoint additional unit-rank row and
column. Independent rescaling of both signal spaces is allowed. -/
noncomputable def designPad {m d : ℕ} (A : RMat m d) (q : ℝ) : RMat (m+1) (d+1) :=
  (fromBlocks A 0 0 (q • (1 : Square 1))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem pad_basis_cost {m d : ℕ} (A : RMat m d) (q : ℝ)
    (nonempty : VolumePaper.ProjectorLimit.hasBasis (designPad A q)) :
    basisCost A ≤ basisCost (designPad A q) := by
  classical
  let W := designPad A q
  let e := @finSumFinEquiv m 1
  let f := @finSumFinEquiv d 1
  obtain ⟨J,card,det,attained⟩ := exists_min_basis W nonempty
  let L := universal_left e J
  let R := universal_right e J
  let emb : L ↪ J := ⟨fun i => ⟨e (.inl i.val),(mem_filter.mp i.property).2⟩,
    fun i j eq => Subtype.ext (Sum.inl.inj (e.injective (congrArg Subtype.val eq)))⟩
  let G := gram W J
  have nG : G.PosSemidef := VolumePaper.ProjectorLimit.gram_posSemidef W J
  have hG : G.PosDef := nG.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
  have glob : W*Wᵀ=(fromBlocks (A*Aᵀ) 0 0 ((q • (1 : Square 1))*(q • (1 : Square 1))ᵀ)).submatrix e.symm e.symm := by
    simp [W,designPad,transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,
      fromBlocks_multiply,e]
  have allGram {a b : ℕ} (X : RMat a b) (S : Finset (Fin a)) :
      gram X S=(X*Xᵀ).submatrix Subtype.val Subtype.val := by
    ext i j
    rfl
  have sel : G.submatrix emb emb=gram A L := by
    ext i j
    change gram W J (emb i) (emb j) = gram A L i j
    rw [allGram,allGram,glob]
    change (fromBlocks (A*Aᵀ) 0 0 _)
      (e.symm (e (.inl i.val))) (e.symm (e (.inl j.val))) = (A*Aᵀ) i.val j.val
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rfl
  have hL := hG.submatrix emb.injective
  change (G.submatrix emb emb).PosDef at hL
  rw [sel] at hL
  have size := universal_card_parts e J
  change L.card+R.card=J.card at size
  have rmax : R.card≤1 := (card_le_univ _).trans_eq (Fintype.card_fin 1)
  have rank := (rank_mul_le_left (rows A L) (rows A L)ᵀ).trans (rank_le_card_width (rows A L))
  change (gram A L).rank ≤ _ at rank
  rw [rank_of_isUnit _ hL.isUnit,Fintype.card_coe,Fintype.card_fin] at rank
  have cnt : L.card=d := by omega
  have tr := inverse_trace_on_subset G hG emb
  rw [sel] at tr
  exact (basisCost_le_of_basis A L cnt (ne_of_gt hL.det_pos)).trans
    (tr.trans_eq attained.symm)

#print axioms isotropic_has_basis
#print axioms pad_basis_cost
end VolumePaper.MultiEnd
