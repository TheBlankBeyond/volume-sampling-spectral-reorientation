import VolumePaper.DetFourTensor
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

/-- Coordinate products, indexed once for each unordered column pair. -/
def feature {n d : ℕ} (X : RMat n d) : Sym2 (Fin d) → (Fin n → ℝ) :=
  Sym2.lift ⟨fun j k i => X i j * X i k, fun _ _ => funext (fun _ => mul_comm _ _)⟩

def quadratics {n d : ℕ} (X : RMat n d) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range (feature X))

theorem quadratic_dim {n d : ℕ} (X : RMat n d) :
    Module.finrank ℝ (quadratics X) ≤ min n ((d+1).choose 2) := by
  classical
  apply le_min
  · simpa using (quadratics X).finrank_le
  · unfold quadratics
    apply (finrank_span_le_card _).trans
    rw [Set.toFinset_card]
    have ht := Fintype.card_range_le (feature X)
    simpa [Sym2.card] using ht

theorem square_form_mem {n d : ℕ} (X : RMat n d) (c : Fin d → ℝ) :
    (fun i => (∑ j, X i j * c j)^2) ∈ quadratics X := by
  let v (j k : Fin d) : Fin n → ℝ := fun i => X i j * X i k
  have hm (j k : Fin d) : v j k ∈ quadratics X :=
    Submodule.subset_span ⟨Sym2.mk j k,rfl⟩
  have hsum : (∑ j, ∑ k, (c j*c k) • v j k) ∈ quadratics X :=
    (quadratics X).sum_mem (fun j _ => (quadratics X).sum_mem
      (fun k _ => (quadratics X).smul_mem _ (hm j k)))
  convert hsum using 1
  ext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,pow_two,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

theorem mass_enum {n d : ℕ} (X : RMat n d) (J : Labels n) (e : Fin d ≃ J) :
    mass X J = ((rows X J).submatrix e id).det ^ 2 := by
  rw [mass,← det_submatrix_equiv_self e (gram X J),gram]
  have he : ((rows X J * (rows X J).transpose).submatrix e e) =
      (rows X J).submatrix e id * ((rows X J).submatrix e id).transpose := by
    ext i j
    rfl
  rw [he,det_mul,det_transpose,pow_two]

/-- The cofactor normal of a tail represents its entire flattening column,
including repeated labels and tails of deficient rank. -/
theorem flatten_cofactor {n d : ℕ} (X : RMat n (d+1)) (H : Labels n) (hH : H.card=d) :
    ∃ c : Fin (d+1) → ℝ, ∀ i, flatten (mass X) i H = (∑ j, X i j * c j)^2 := by
  let e : Fin d ≃ H := Fintype.equivOfCardEq (by simp [hH])
  let A (i : Fin n) : Square (d+1) := Fin.cons (X i) (fun j => X (e j))
  let minorAt (j : Fin (d+1)) : Square d := fun k l => X (e k) (j.succAbove l)
  let c (j : Fin (d+1)) := (-1:ℝ)^j.val * (minorAt j).det
  refine ⟨c,fun i => ?_⟩
  have ha : (A i).det = ∑ j, X i j * c j := by
    rw [det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    change (-1:ℝ)^j.val * X i j * (minorAt j).det = X i j * ((-1:ℝ)^j.val * (minorAt j).det)
    ring
  rw [← ha]
  by_cases hi : i ∈ H
  · let j := e.symm ⟨i,hi⟩
    have hr : A i 0 = A i j.succ := by simp [A,j]
    rw [flatten,if_pos hi,det_zero_of_row_eq (Fin.succ_ne_zero j).symm hr]
    norm_num
  · let v : Fin (d+1) ≃ (insert i H : Labels n) :=
      (finSuccEquiv d).trans ((Equiv.optionCongr e).trans (subtypeInsertEquivOption hi).symm)
    have he : (rows X (insert i H)).submatrix v id = A i := by
      ext j l
      cases j using Fin.cases with
      | zero => simp [rows,v,subtypeInsertEquivOption,A]
      | succ j => simp [rows,v,subtypeInsertEquivOption,A]
    rw [flatten,if_neg hi,mass_enum X _ v,he]

/-- Every tensor column lies in the same evaluated quadratic space. -/
theorem flatten_mem_quadratics {n d : ℕ} (X : RMat n (d+1)) (H : Labels n)
    (hH : H.card=d) : (fun i => flatten (mass X) i H) ∈ quadratics X := by
  obtain ⟨c,hc⟩ := flatten_cofactor X H hH
  simp_rw [hc]
  exact square_form_mem X c

/-- Tensor columns corresponding to tails containing a given label vanish
there, so they belong to the indicated hyperplane in the evaluated space. -/
theorem conditional_column {n d : ℕ} (X : RMat n (d+1)) (i : Fin n) (H : Labels n)
    (hH : H.card=d) (hi : i ∈ H) :
    (fun j => flatten (mass X) j H) ∈ quadratics X ⊓
      LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ) := by
  exact ⟨flatten_mem_quadratics X H hH,by simp [flatten,hi]⟩

end
end VolumePaper.DetFour

