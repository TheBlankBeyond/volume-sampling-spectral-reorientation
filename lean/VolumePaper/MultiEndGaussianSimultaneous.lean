import VolumePaper.MultiEndGaussianLabels
import VolumePaper.MultiEndGaussianUnion

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Every labeled test is determined by two disjoint sets: the frozen
columns in one candidate Gram and the specified large-distance columns. -/
abbrev GaussianDistanceTest (N t h : ℕ) :=
  {p : Finset (Fin N) × Finset (Fin N) // Disjoint p.1 p.2 ∧ p.2.card=h ∧ p.1.card+h≤t}

private theorem test_count (N t h : ℕ) : Fintype.card (GaussianDistanceTest N t h)≤3^N := by
  classical
  let tag (p : GaussianDistanceTest N t h) (i : Fin N) : Fin 3 :=
    if i∈p.val.1 then 1 else if i∈p.val.2 then 2 else 0
  have first (p : GaussianDistanceTest N t h) (i : Fin N) : tag p i=1 ↔ i∈p.val.1 := by
    by_cases a : i∈p.val.1 <;> by_cases b : i∈p.val.2 <;> simp [tag,a,b]
  have second (p : GaussianDistanceTest N t h) (i : Fin N) : tag p i=2 ↔ i∈p.val.2 := by
    by_cases a : i∈p.val.1
    · have b := Finset.disjoint_left.mp p.property.1 a
      simp [tag,a,b]
    · by_cases b : i∈p.val.2 <;> simp [tag,a,b]
  have inj : Function.Injective tag := by
    intro p q eq
    apply Subtype.ext
    apply Prod.ext
    · ext i
      rw [←first,←first,eq]
    · ext i
      rw [←second,←second,eq]
  simpa using Fintype.card_le_of_injective _ inj

noncomputable def gaussianTestLabels {N t h : ℕ} (p : GaussianDistanceTest N t h) :
    Fin p.val.1.card ⊕ Fin h ↪ Fin N := by
  classical
  let a := p.val.1.equivFin.symm
  let c := (finCongr p.property.2.1.symm).trans p.val.2.equivFin.symm
  refine ⟨Sum.elim (fun i => (a i).val) (fun j => (c j).val),?_⟩
  rintro (i|j) (i'|j') eq
  · exact congrArg Sum.inl (a.injective (Subtype.ext eq))
  · change (a i).val=(c j').val at eq
    exact (Finset.disjoint_left.mp p.property.1 (a i).property (eq.symm ▸ (c j').property)).elim
  · change (c j).val=(a i').val at eq
    exact (Finset.disjoint_left.mp p.property.1 (a i').property (eq ▸ (c j).property)).elim
  · exact congrArg Sum.inr (c.injective (Subtype.ext eq))

theorem gaussianTestLabels_left {N t h : ℕ} (p : GaussianDistanceTest N t h) (i : Fin p.val.1.card) :
    gaussianTestLabels p (.inl i)∈p.val.1 := (p.val.1.equivFin.symm i).property

theorem gaussianTestLabels_right {N t h : ℕ} (p : GaussianDistanceTest N t h) (i : Fin h) :
    gaussianTestLabels p (.inr i)∈p.val.2 :=
  (p.val.2.equivFin.symm (Fin.cast p.property.2.1.symm i)).property

/-- The simultaneous raw Gaussian row-distance event in the first
alternative of the companion. All disjoint physical label sets are
quantified and counted inside the theorem. -/
theorem gaussian_simultaneous_raw_distances (t h : ℕ) (size : 3*Real.sqrt t≤h) :
    let E := EuclideanSpace ℝ (Fin t)
    let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
    let bad (p : GaussianDistanceTest (4*t) t h) :=
      {x : Fin (4*t) → E |
        (fun i => x (gaussianTestLabels p (.inr i))) ∈ simultaneousDistanceEvent
          (fun j => x (gaussianTestLabels p (.inl j))) ((7/2:ℝ)*(t-p.val.1.card:ℕ))}
    μ.real (⋃p,bad p) ≤ Real.exp (-(t:ℝ)/2) := by
  classical
  let E := EuclideanSpace ℝ (Fin t)
  let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
  let d (p : GaussianDistanceTest (4*t) t h) := t-p.val.1.card
  have dim : finrank ℝ E=t := by simp [E]
  apply gaussian_many_tests μ t h d (fun i => by have := i.property.2.2; dsimp [d]; omega) size
  · exact (test_count _ _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · intro i
    have fit := i.property.2.2
    have bound := gaussian_selected_distance_batch (E:=E) (gaussianTestLabels i)
      (by rw [dim]; omega) (7/2) (by norm_num)
    simpa only [dim] using bound

#print axioms gaussian_simultaneous_raw_distances
end VolumePaper.MultiEnd
