import VolumePaper.FixedEndChartIndependentCompletion
import VolumePaper.FixedEndChartJointFit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

set_option maxHeartbeats 600000

def chartActive {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) : Finset (Fin n) :=
  H ∪ univ.filter (fun j => 0<w j)

theorem chart_hard_active {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) :
    chartHard H w⊆chartActive H w := (filter_subset _ _).trans subset_union_left

theorem chart_padded_active_fit {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (O : Square n) (hO : Orthogonal O) (fit : k≤(chartActive H w).card)
    (I : Fin k↪Fin n) (D : RMat k n) :
    let A := chartActive H w
    ∃ (J : Fin k↪Fin n) (C : RMat k n),
      LinearIndependent ℝ (fun j : Fin k => fun i : A => O (J j) i.val) ∧
      ∀ i∈A,∀ j,chartError O J C i j=chartError O I D i j := by
  classical
  let A := chartActive H w
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let e : Fin A.card↪Fin n := eA.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let X := Oᵀ.submatrix e id
  let v (j : Fin n) := X.col j
  have R : X.rank=A.card := by
    have p := compressed_orthogonal_parseval e O hO
    have j : X*Xᵀ=1 := p
    have eq := congrArg Matrix.rank j
    simpa only [Matrix.rank_self_mul_transpose,Matrix.rank_one,Fintype.card_fin] using eq
  have sp : k≤Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    change k≤Module.finrank ℝ (Submodule.span ℝ (Set.range X.col))
    rw [←Matrix.rank_eq_finrank_span_cols,R]
    exact fit
  let S := matchedPositions I
  have sc : S.card=k := by simp [S,matchedPositions]
  obtain ⟨T,tcard,tind,tspan⟩ := chart_active_span_completion v sp S sc.le
  let eT : Fin k ≃ T := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans tcard)).symm
  let J : Fin k↪Fin n := eT.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have sj : Set.range (v ∘ J)=v '' (↑T : Set (Fin n)) := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨J i,(eT i).property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,h⟩ := eT.surjective ⟨i,hi⟩
      exact ⟨j,congrArg (fun q : T => v q.val) h⟩
  have old (i : Fin k) : v (I i)∈Submodule.span ℝ (Set.range (v ∘ J)) := by
    rw [sj]
    exact tspan (Submodule.subset_span ⟨I i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩)
  let supp (j : Fin n) : Fin A.card→ℝ := ∑ a, D a j • v (I a)
  have spanned (j : Fin n) : supp j∈Submodule.span ℝ (Set.range (v ∘ J)) :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (old i))
  choose coeff coeffS using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (spanned j)
  let C : RMat k n := fun i j => coeff j i
  refine ⟨J,C,?_,?_⟩
  · have ind : LinearIndependent ℝ (v ∘ J) := tind.comp eT eT.injective
    let P : (A→ℝ) →ₗ[ℝ] (Fin A.card→ℝ) :=
      { toFun := fun y => y ∘ eA, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    apply LinearIndependent.of_comp P
    exact ind
  · intro i hi j
    obtain ⟨a,ha⟩ := eA.surjective ⟨i,hi⟩
    have vEq : e a=i := congrArg Subtype.val ha
    subst i
    have ee := congrFun (coeffS j) a
    simp only [supp,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,v,X,col_apply,
      submatrix_apply,id_eq,transpose_apply] at ee
    simp only [chartError,Matrix.sub_apply,Matrix.mul_apply,Matrix.submatrix_apply,C,Matrix.transpose_apply,id_eq]
    congr 1
    convert ee using 1 <;> (apply sum_congr rfl; intro t _; ring)

#print axioms chart_padded_active_fit
end
end VolumePaper.FixedEnd
