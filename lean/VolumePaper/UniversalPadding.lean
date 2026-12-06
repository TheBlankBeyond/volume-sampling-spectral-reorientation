import VolumePaper.UniversalSingleton
import VolumePaper.UniversalHarmonic

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

private theorem trace_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (e : κ ≃ ι) : (P.submatrix e e).trace = P.trace :=
  e.sum_comp (fun i => P i i)

private theorem inverse_trace_relabel {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (P : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (P.submatrix e e)⁻¹.trace = P⁻¹.trace := by
  rw [Matrix.inv_submatrix_equiv,trace_relabel]

/-- A uniform spectral lower bound on an inverse Gram block controls the cost
of removing one selected coordinate. -/
theorem inverse_pivot_saving_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hp : P.PosDef) (L : ℝ) (hL : 0<L)
    (hcap : (P-L⁻¹ • 1).PosSemidef) (i : ι) :
    (P⁻¹*P⁻¹) i i / P⁻¹ i i ≤ L := by
  have hh := (hcap.mul_mul_conjTranspose_same P⁻¹).diag_nonneg (i:=i)
  rw [hp.inv.isHermitian.eq, Matrix.mul_sub,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),
    Matrix.mul_smul,Matrix.mul_one, Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul] at hh
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hh
  apply (div_le_iff₀ hp.inv.diag_pos).mpr
  have := mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) hL.le
  rwa [←mul_assoc,mul_inv_cancel₀ hL.ne',one_mul] at this

/-- Adding one omitted index to a principal inverse trace costs at most L
if the ambient inverse Gram matrix is bounded below by L⁻¹. -/
theorem inverse_trace_erase_bound {n : ℕ} (A : Square n) (hA : A.PosDef) (L : ℝ)
    (hL : 0<L) (hcap : (A-L⁻¹ • 1).PosSemidef) (S : Finset (Fin n))
    (i : Fin n) (hi : i ∈ S) :
    (principal A S)⁻¹.trace ≤ (principal A (S.erase i))⁻¹.trace + L := by
  classical
  let e : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin S.card ↪ Fin n := ⟨fun z => (e z).val,Subtype.val_injective.comp e.injective⟩
  let j := e.symm ⟨i,hi⟩
  let P := A.submatrix f f
  have hP : P.PosDef := hA.submatrix f.injective
  have hPcap : (P-L⁻¹ • 1).PosSemidef := by
    have hh := hcap.submatrix f
    have eq : (A-L⁻¹ • 1).submatrix f f = P-L⁻¹ • 1 := by
      ext z w
      simp [P,Matrix.submatrix_apply,Matrix.one_apply,f.injective.eq_iff]
    rwa [eq] at hh
  have hfj : f j = i := by simp [f,j]
  let J := ({j} : Finset (Fin S.card))ᶜ
  have hmem {z : Fin S.card} : z ∈ J ↔ f z ≠ i := by
    simp [J,←hfj,f.injective.eq_iff]
  let g : J ≃ S.erase i := {
    toFun := fun z => ⟨f z,mem_erase.mpr ⟨hmem.mp z.property,(e z).property⟩⟩
    invFun := fun u => ⟨e.symm ⟨u.val,(mem_erase.mp u.property).2⟩,by
      apply hmem.mpr
      simpa [f] using (mem_erase.mp u.property).1⟩
    left_inv := fun z => by apply Subtype.ext; exact e.symm_apply_apply _
    right_inv := fun u => by apply Subtype.ext; simp [f] }
  have hh := universal_residual_singleton P⁻¹ hP.inv j
  have hres : residual P⁻¹ {j} = (principal A (S.erase i))⁻¹.trace := by
    unfold residual
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)]
    change ((principal A (S.erase i)).submatrix g g)⁻¹.trace = _
    exact inverse_trace_relabel _ g
  have htrace : P⁻¹.trace=(principal A S)⁻¹.trace :=
    inverse_trace_relabel (principal A S) e
  rw [←hres,←htrace,hh]
  linarith only [inverse_pivot_saving_le P hP L hL hPcap j]

theorem inverse_trace_subset_bound {n : ℕ} (A : Square n) (hA : A.PosDef) (L : ℝ)
    (hL : 0<L) (hcap : (A-L⁻¹ • 1).PosSemidef) {S T : Finset (Fin n)} (hst : S ⊆ T) :
    (principal A T)⁻¹.trace ≤ (principal A S)⁻¹.trace + (T.card-S.card : ℝ)*L := by
  classical
  generalize hct : T.card = N
  induction N using Nat.strong_induction_on generalizing T with
  | h N ih =>
    by_cases heq : S=T
    · subst T
      simp [←hct]
    obtain ⟨i,hi,his⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst,heq⟩)
    have her : S ⊆ T.erase i := fun j hj => mem_erase.mpr ⟨fun e => his (e ▸ hj),hst hj⟩
    have hct' := Finset.card_erase_add_one hi
    have hl := ih (T.erase i).card (by omega) her rfl
    have hp := inverse_trace_erase_bound A hA L hL hcap T i hi
    have hh : ((T.erase i).card : ℝ)+1 = N := by exact_mod_cast hct'.trans hct
    nlinarith only [hl,hp,congrArg (· * L) hh]

end VolumePaper.Model
