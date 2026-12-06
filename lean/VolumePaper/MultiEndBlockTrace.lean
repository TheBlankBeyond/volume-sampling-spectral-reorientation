import VolumePaper.MultiEndRidge
import VolumePaper.MultiEndBlocks
import Mathlib.LinearAlgebra.Matrix.Rank

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- Exact inverse trace of the physical block diagonal, allowing empty blocks. -/
theorem block_inverse_trace {g : ℕ} (c : Fin g → ℕ) (F : ∀ i,Square (c i))
    (hF : ∀ i,(F i).PosDef) :
    (blockDiagonal' F)⁻¹.trace = ∑ i,(F i)⁻¹.trace := by
  have inv : (blockDiagonal' F)⁻¹ = blockDiagonal' (fun i => (F i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [←blockDiagonal'_mul]
    have e : (fun i => F i*(F i)⁻¹) = (1 : ∀ i,Square (c i)) :=
      funext fun i => Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hF i).isUnit)
    rw [e,blockDiagonal'_one]
  rw [inv,trace_blockDiagonal']

/-- The full inverse comparison on the disjoint regularized blocks. All
selected row tuples are allowed, including repeated group labels, deficient
squares, and blocks with more rows than columns. -/
theorem inverse_blocks_trace_floor {g h t l : ℕ} (U : RMat h t)
    (c : Fin g → ℕ) (f : ∀ i, Fin (c i) → Fin h)
    (hcount : g*t ≤ (∑ i,c i)+l) {D w : ℝ} (hD : 0<D) (hw : 0<w) :
    let X (i) := U.submatrix (f i) id
    let F (i) := D • (1 : Square (c i)) + w • (X i*(X i)ᵀ)
    min D⁻¹ ((g-l:ℕ)*basisCost U/(w+D*basisCost U)) ≤ (blockDiagonal' F)⁻¹.trace := by
  classical
  let X (i) := U.submatrix (f i) id
  let G (i) := X i*(X i)ᵀ
  let F (i) := D • (1 : Square (c i)) + w • G i
  let b := basisCost U
  have hg (i) : (G i).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hF (i) : (F i).PosDef := (Matrix.PosDef.one.smul hD).add_posSemidef ((hg i).smul hw.le)
  have nonneg (i) : 0≤(F i)⁻¹.trace := (hF i).inv.posSemidef.trace_nonneg
  change min D⁻¹ ((g-l:ℕ)*b/(w+D*b)) ≤ (blockDiagonal' F)⁻¹.trace
  rw [block_inverse_trace c F hF]
  by_cases cap : ∀ i,c i≤t
  · let J := univ.filter fun i => c i=t
    have budget : g-l≤J.card := full_blocks_of_deficit c cap hcount
    have each (i : Fin g) (hi : i ∈ J) : b/(w+D*b) ≤ (F i)⁻¹.trace := by
      have eq := (mem_filter.mp hi).2
      let e : Fin (c i) ≃ Fin t := finCongr eq
      let f' : Fin t → Fin h := f i ∘ e.symm
      have lower := tuple_regularized_trace U f' hD hw
      let A := (F i).submatrix e.symm e.symm
      have same : (D • (1 : Square t) + w •
          (U.submatrix f' id*(U.submatrix f' id)ᵀ)) = A := by
        ext j k
        simp [A,F,G,X,f',Matrix.submatrix_apply,Matrix.mul_apply,Matrix.one_apply,
          Matrix.transpose_apply,e.symm.injective.eq_iff]
      dsimp only at lower
      rw [same] at lower
      have invTrace : A⁻¹.trace = (F i)⁻¹.trace := by
        rw [show A=(F i).submatrix e.symm e.symm from rfl,inv_submatrix_equiv]
        exact e.symm.sum_comp (fun j => (F i)⁻¹ j j)
      exact lower.trans_eq invTrace
    have h := sum_le_sum each
    simp only [sum_const,nsmul_eq_mul] at h
    have hb : 0≤b := VolumePaper.Ridge.basisCost_nonneg U
    have nonnegCost : 0≤b/(w+D*b) := div_nonneg hb (by positivity)
    apply (min_le_right _ _).trans
    rw [mul_div_assoc]
    have castBudget : ((g-l:ℕ):ℝ) ≤ J.card := by exact_mod_cast budget
    refine (mul_le_mul_of_nonneg_right castBudget nonnegCost).trans ?_
    exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun i _ _ => nonneg i))
  · push Not at cap
    obtain ⟨i,hi⟩ := cap
    have hsing : (G i).det=0 := by
      by_contra hd
      have hunit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
      have rk := (rank_mul_le_left (X i) (X i)ᵀ).trans (rank_le_card_width (X i))
      change (G i).rank ≤ _ at rk
      rw [rank_of_isUnit _ hunit] at rk
      simp only [Fintype.card_fin] at rk
      omega
    have hs : (w • G i).det=0 := by rw [det_smul,hsing,mul_zero]
    exact (min_le_left _ _).trans ((singular_resolvent ((hg i).smul hw.le) hs hD).trans
      (single_le_sum (s:=univ) (fun j _ => nonneg j) (mem_univ i)))

#print axioms block_inverse_trace
#print axioms inverse_blocks_trace_floor
end VolumePaper.MultiEnd
