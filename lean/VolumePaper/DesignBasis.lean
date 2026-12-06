import VolumePaper.ProjectorLimit
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace VolumePaper.Design
open VolumePaper.Model Matrix Finset Set
open scoped BigOperators
noncomputable section

def physicalCosts {n d : ℕ} (U : RMat n d) : Set ℝ :=
  {x | ∃ J : Finset (Fin n), J.card=d ∧ (gram U J).det≠0 ∧ x=(gram U J)⁻¹.trace}

theorem physicalCosts_finite {n d : ℕ} (U : RMat n d) : (physicalCosts U).Finite :=
  (Set.finite_range (fun J => (gram U J)⁻¹.trace)).subset
    (by rintro _ ⟨J,_,_,rfl⟩; exact ⟨J,rfl⟩)

theorem basisCost_le_of_basis {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card=d) (hdet : (gram U J).det≠0) :
    basisCost U ≤ (gram U J)⁻¹.trace :=
  csInf_le (physicalCosts_finite U).bddBelow ⟨J,hJ,hdet,rfl⟩

theorem exists_min_basis {n d : ℕ} (U : RMat n d) (h : ProjectorLimit.hasBasis U) :
    ∃ J : Finset (Fin n), J.card=d ∧ (gram U J).det≠0 ∧ basisCost U=(gram U J)⁻¹.trace := by
  obtain ⟨J,hJ,hdet⟩ := h
  have he : (physicalCosts U).Nonempty := ⟨_,J,hJ,hdet,rfl⟩
  exact he.csInf_mem (physicalCosts_finite U)

theorem inv_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : c≠0) (hA : A.det≠0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
    smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem basisCost_scale {n d : ℕ} (U : RMat n d) {a : ℝ} (ha : a ≠ 0) :
    basisCost (a • U) = (a^2)⁻¹ * basisCost U := by
  have hgram (J : Finset (Fin n)) : gram (a • U) J = a^2 • gram U J := by
    have hrow : rows (a • U) J = a • rows U J := rfl
    rw [gram, hrow, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ←pow_two, ←gram]
  let c := (a^2)⁻¹
  have hc : 0<c := inv_pos.mpr (sq_pos_of_ne_zero ha)
  let T := OrderIso.mulLeft₀ c hc
  have hset : physicalCosts (a • U) = T '' physicalCosts U := by
    ext x
    constructor
    · rintro ⟨J,hJ,hdet,rfl⟩
      rw [hgram,Matrix.det_smul] at hdet
      have hJdet := right_ne_zero_of_mul hdet
      refine ⟨_,⟨J,hJ,hJdet,rfl⟩,?_⟩
      change c * (gram U J)⁻¹.trace = (gram (a • U) J)⁻¹.trace
      rw [hgram, inv_smul_real _ (pow_ne_zero _ ha) hJdet, Matrix.trace_smul]
      rfl
    · rintro ⟨_,⟨J,hJ,hdet,rfl⟩,rfl⟩
      refine ⟨J,hJ,?_,?_⟩
      · rw [hgram,Matrix.det_smul]
        exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ha)) hdet
      · change c * (gram U J)⁻¹.trace = (gram (a • U) J)⁻¹.trace
        rw [hgram, inv_smul_real _ (pow_ne_zero _ ha) hdet, Matrix.trace_smul]
        rfl
  change sInf (physicalCosts (a • U)) = c * sInf (physicalCosts U)
  rw [hset]
  by_cases he : (physicalCosts U).Nonempty
  · exact (T.map_csInf' he (physicalCosts_finite U).bddBelow).symm
  · have hz := Set.not_nonempty_iff_eq_empty.mp he
    rw [hz,Set.image_empty,Real.sInf_empty,mul_zero]

private theorem reindex_gram {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (e : Fin d ≃ J) :
    let X := U.submatrix (Subtype.val ∘ e) id
    X * Xᵀ = reindexAlgEquiv ℝ ℝ e.symm (gram U J) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply,reindexAlgEquiv_apply,gram,rows]

private theorem reindex_trace_inv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) (hA : A.det≠0) :
    ((reindexAlgEquiv ℝ ℝ e A)⁻¹).trace = (A⁻¹).trace := by
  let E := reindexAlgEquiv ℝ ℝ e
  have he : (E A)⁻¹ = E (A⁻¹) := by
    apply Matrix.inv_eq_right_inv
    calc
      E A * E A⁻¹ = E (A * A⁻¹) := (map_mul E _ _).symm
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), map_one]
  rw [he]
  simp only [E,reindexAlgEquiv_apply,reindex_apply,Matrix.trace,Matrix.diag,Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun i => A⁻¹ i i)

def tupleCosts {n d : ℕ} (U : RMat n d) : Set ℝ :=
  {x | ∃ f : Fin d → Fin n, let X := U.submatrix f id
    X.det≠0 ∧ x=(X * Xᵀ)⁻¹.trace}

theorem tupleCosts_eq_physicalCosts {n d : ℕ} (U : RMat n d) :
    tupleCosts U = physicalCosts U := by
  classical
  ext x
  constructor
  · rintro ⟨f,hdet,rfl⟩
    let X := U.submatrix f id
    change X.det ≠ 0 at hdet
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      apply hdet
      apply Matrix.det_zero_of_row_eq hne
      funext k
      exact congrArg (fun s => U s k) hij
    let J : Finset (Fin n) := univ.image f
    let g (i : Fin d) : J := ⟨f i, mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    have hbij : Function.Bijective g := by
      refine ⟨fun _ _ h => hf (congrArg Subtype.val h),?_⟩
      intro j
      obtain ⟨i,_,hi⟩ := mem_image.mp j.property
      exact ⟨i,Subtype.ext hi⟩
    let e := Equiv.ofBijective g hbij
    have hcard : J.card=d := by simpa only [Fintype.card_coe,Fintype.card_fin] using
      (Fintype.card_congr e).symm
    have hg : X*Xᵀ=reindexAlgEquiv ℝ ℝ e.symm (gram U J) := reindex_gram U J e
    have hdetg : (gram U J).det≠0 := by
      rw [← Matrix.det_reindexAlgEquiv ℝ ℝ e.symm,← hg,Matrix.det_mul,Matrix.det_transpose]
      exact mul_ne_zero hdet hdet
    exact ⟨J,hcard,hdetg,by rw [hg,reindex_trace_inv _ _ hdetg]⟩
  · rintro ⟨J,hJ,hdet,rfl⟩
    let e : Fin d ≃ J := (Fintype.equivFinOfCardEq (by simpa : Fintype.card J = d)).symm
    let X := U.submatrix (Subtype.val ∘ e) id
    have hg := reindex_gram U J e
    change X*Xᵀ=reindexAlgEquiv ℝ ℝ e.symm (gram U J) at hg
    have hh : (X*Xᵀ).det≠0 := by
      rw [hg,Matrix.det_reindexAlgEquiv]
      exact hdet
    rw [Matrix.det_mul,Matrix.det_transpose] at hh
    exact ⟨_,left_ne_zero_of_mul hh,(reindex_trace_inv _ _ hdet).symm.trans (by rw [hg])⟩

end
end VolumePaper.Design
