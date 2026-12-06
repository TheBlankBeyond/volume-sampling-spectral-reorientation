import VolumePaper.MultiEndGaussianRawWitness
import VolumePaper.MultiEndGaussianTranspose

namespace VolumePaper.MultiEnd
open Module Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

private abbrev FullTest (u v h : ℕ) := {p : GaussianDistanceTest v u h // p.val.1.card+h=v}

private theorem full_test_count (u v h : ℕ) : Fintype.card (FullTest u v h)≤2^v := by
  classical
  have complement (p : FullTest u v h) : p.val.val.1=p.val.val.2ᶜ := by
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_compl.mpr (Finset.disjoint_left.mp p.val.property.1 hi)
    · rw [card_compl,p.val.property.2.1,Fintype.card_fin]
      have hh := p.property
      omega
  let key (p : FullTest u v h) := p.val.val.2
  have inj : Function.Injective key := by
    intro p q eq
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rw [complement,complement]
      exact congrArg (fun S : Finset (Fin v) => Sᶜ) eq
    · exact eq
  simpa using Fintype.card_le_of_injective key inj

/-- For a single near-square Gaussian matrix, all its column-distance
tests cost at most 2^v times the precise chi-square exponent. The
exceptional set is measurable and every matrix outside it has full rank. -/
theorem gaussian_near_square_columns {u v h : ℕ} (fit : v≤u) (hp : 0<h) :
    let E := EuclideanSpace ℝ (Fin u)
    let μ := Measure.pi (fun _ : Fin v => stdGaussian E)
    let d := u-v+h
    ∃ W : Set (Fin v → E),MeasurableSet W ∧
      μ.real W≤(2:ℝ)^v*Real.exp (-((h:ℝ)*d*((7:ℝ)/2-1-Real.log (7/2))/2)) ∧
      ∀x∉W,let M := rawColumns x
        (Mᵀ*M).PosDef ∧ (v-h:ℕ)/((7/2:ℝ)*d)≤(Mᵀ*M)⁻¹.trace := by
  classical
  let E := EuclideanSpace ℝ (Fin u)
  let μ := Measure.pi (fun _ : Fin v => stdGaussian E)
  let d := u-v+h
  let r := Real.exp (-((h:ℝ)*d*((7:ℝ)/2-1-Real.log (7/2))/2))
  let F (p : FullTest u v h) := {x : Fin v → E |
    (fun i => x (gaussianTestLabels p.val (.inr i))) ∈ simultaneousDistanceEvent
      (fun j => x (gaussianTestLabels p.val (.inl j))) ((7/2:ℝ)*(u-p.val.val.1.card:ℕ))}
  have ms (p : FullTest u v h) : MeasurableSet (F p) := by
    let z (x : Fin v → E) := (fun j => x (gaussianTestLabels p.val (.inl j)),fun i => x (gaussianTestLabels p.val (.inr i)))
    apply (show Measurable z by dsimp [z]; fun_prop) ((distance_batch_closed _ _ _).measurableSet)
  have dim : finrank ℝ E=u := by simp [E]
  have each (p : FullTest u v h) : μ.real (F p)≤r := by
    have counts := p.property
    have codim : u-p.val.val.1.card=d := by dsimp [d]; omega
    have bound := gaussian_selected_distance_batch (E:=E) (gaussianTestLabels p.val)
      (by rw [dim]; omega) (7/2) (by norm_num)
    dsimp only [F,r]
    simp only [dim,codim] at bound ⊢
    exact bound
  let G := {x : Fin v → E | LinearIndependent ℝ x}
  have mg : MeasurableSet G := isOpen_setOf_linearIndependent.measurableSet
  have rank := gaussian_columns_general_position (E:=E) v (by rw [dim]; exact fit)
  have nul : μ.real Gᶜ=0 := by
    change μ.real {x | ¬LinearIndependent ℝ x}=0
    rw [measureReal_def,ae_iff.mp rank]
    rfl
  refine ⟨(⋃p,F p) ∪ Gᶜ,(MeasurableSet.iUnion ms).union mg.compl,?_,?_⟩
  · have upper := measureReal_union_le (μ:=μ) (⋃p,F p) Gᶜ
    rw [nul,add_zero] at upper
    have summ := sum_le_sum (s:=univ) (fun i _ => each i)
    rw [sum_const,card_univ,nsmul_eq_mul] at summ
    have cnt : (Fintype.card (FullTest u v h):ℝ)≤(2:ℝ)^v := by exact_mod_cast full_test_count u v h
    exact upper.trans ((measureReal_iUnion_fintype_le (μ:=μ) F).trans
      (summ.trans (mul_le_mul_of_nonneg_right cnt (Real.exp_pos _).le)))
  · intro x hx
    have good : (∀p,x∉F p) ∧ LinearIndependent ℝ x := by simpa [G,not_or] using hx
    have eq : (rawColumns x)ᵀ*rawColumns x=Matrix.gram ℝ x := by
      ext i j
      simp only [Matrix.gram_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply,
        Matrix.transpose_apply,rawColumns,dotProduct]
      exact sum_congr rfl (fun _ _ => by simp [mul_comm])
    have pd := eq ▸ Matrix.posDef_gram_of_linearIndependent good.2
    refine ⟨pd,?_⟩
    exact raw_gram_of_row_tests hp fit x (Function.Embedding.refl _) (fun p hf => good.1 ⟨p,hf⟩) pd

#print axioms gaussian_near_square_columns
end VolumePaper.MultiEnd
