import VolumePaper.MultiEndRidge
import Mathlib.LinearAlgebra.Matrix.Rank

namespace VolumePaper.MultiEnd
open Matrix Finset Module VolumePaper.Model VolumePaper.ProjectorLimit
open scoped BigOperators

/-- Every zero spectral direction costs the full reciprocal ridge. -/
theorem nullity_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (pg : G.PosSemidef) {D : ℝ} (dp : 0<D) :
    ((Fintype.card ι:ℝ)-G.rank)/D≤(D • 1+G)⁻¹.trace := by
  classical
  let Z := univ.filter (fun i => pg.1.eigenvalues i=0)
  have card : Z.card+G.rank=Fintype.card ι := by
    have neg := pg.1.rank_eq_card_non_zero_eigs
    have nz : G.rank=Zᶜ.card := by
      rw [neg]
      simp [Z,Fintype.card_subtype]
    have n := Z.card_le_univ
    rw [nz,card_compl]
    omega
  have rc : (Fintype.card ι:ℝ)-G.rank=Z.card := by
    have cc : (Z.card:ℝ)+G.rank=Fintype.card ι := by exact_mod_cast card
    linarith
  have pp (i) : 0<D+pg.1.eigenvalues i := add_pos_of_pos_of_nonneg dp (pg.eigenvalues_nonneg i)
  rw [rc,trace_resolvent pg.1 D (fun i => (pp i).ne')]
  have low := sum_le_sum_of_subset_of_nonneg (f:=fun i => (D+pg.1.eigenvalues i)⁻¹) (subset_univ Z)
    (fun i _ _ => (inv_pos.mpr (pp i)).le)
  have eq : (∑i∈Z,(D+pg.1.eigenvalues i)⁻¹)=(Z.card:ℝ)/D := by
    rw [show (∑i∈Z,(D+pg.1.eigenvalues i)⁻¹)=∑i∈Z,D⁻¹ from
      sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2,add_zero])]
    simp [div_eq_mul_inv]
  exact eq.symm.le.trans low

/-- The rank of a selected row Gram is at most the number of distinct
row labels, even if the rows are repeated. -/
theorem repeated_row_gram_rank {ι : Type*} [Fintype ι] [DecidableEq ι] {N t : ℕ}
    (f : ι → Fin N) (U : RMat N t) (w : ℝ) :
    let R := U.submatrix f id
    (w • (R*Rᵀ)).rank ≤ (univ.image f).card := by
  classical
  let J := univ.image f
  let a (i : ι) : J := ⟨f i,mem_image_of_mem f (mem_univ i)⟩
  let P := (1 : Matrix J J ℝ).submatrix a id
  let B := U.submatrix (fun i : J => i.val) id
  let R := U.submatrix f id
  have part : P*B=R := by
    change (1 : Matrix J J ℝ).submatrix a (Equiv.refl _)*B=R
    rw [one_submatrix_mul]
    rfl
  change (w • (R*Rᵀ)).rank≤J.card
  rw [←Matrix.smul_mul,←part,←Matrix.smul_mul,Matrix.mul_assoc]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_coe _))

#print axioms nullity_resolvent
#print axioms repeated_row_gram_rank
end VolumePaper.MultiEnd
