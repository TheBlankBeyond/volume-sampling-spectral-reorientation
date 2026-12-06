import VolumePaper.MultiEndGaussianProjection

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The specified columns have squared distance at least T from the span
of all the other columns. The unconstrained coefficients range over every
physical predictor on the other columns, including the other tested ones. -/
def simultaneousDistanceEvent {r h : ℕ} (a : Fin r → E) (T : ℝ) : Set (Fin h → E) :=
  {x | ∀i : Fin h,∀c : Fin r ⊕ Fin h → ℝ,c (.inr i)=1 →
    T≤‖∑j,c j • Sum.elim a x j‖^2}

/-- The actual leave-one-out distance test under the remaining independent
Gaussian columns, after freezing every untested column. The dimension in
the exponential is the orthogonal complement's true dimension, so the
result also applies when the frozen columns are dependent. -/
theorem gaussian_conditioned_distance_batch {r h : ℕ} (a : Fin r → E) (b : ℝ) (hb : 1<b) :
    let K := Submodule.span ℝ (Set.range a)
    let d := finrank ℝ Kᗮ
    (Measure.pi (fun _ : Fin h => stdGaussian E)).real (simultaneousDistanceEvent a (b*d)) ≤
      Real.exp (-((h:ℝ)*d*(b-1-Real.log b)/2)) := by
  classical
  let K := Submodule.span ℝ (Set.range a)
  let d := finrank ℝ Kᗮ
  have sub : simultaneousDistanceEvent a (b*d) ⊆
      {x : Fin h → E | ∀i,b*(d:ℝ)≤‖Kᗮ.orthogonalProjection (x i)‖^2} := by
    intro x hx i
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (K.orthogonalProjection (x i)).property
    let z := Sum.elim (fun j : Fin r => -c j) (Pi.single i (1:ℝ))
    have hz := hx i z (by simp [z])
    have clear : ∑ j,z j • Sum.elim a x j = Kᗮ.starProjection (x i) := by
      rw [Fintype.sum_sum_type]
      simp only [z,Sum.elim_inl,Sum.elim_inr,neg_smul,sum_neg_distrib,hc]
      have single : ∑ j : Fin h,(Pi.single i 1 : Fin h → ℝ) j • x j = x i := by
        rw [sum_eq_single i]
        · simp
        · intro j _ ne
          simp [Pi.single_eq_of_ne ne]
        · simp
      rw [single]
      change -(K.starProjection (x i))+x i=_
      have e := K.starProjection_add_starProjection_orthogonal (x i)
      calc
        _ = -(K.starProjection (x i))+(K.starProjection (x i)+Kᗮ.starProjection (x i)) :=
          congrArg (fun y : E => -(K.starProjection (x i))+y) e.symm
        _ = _ := by abel
    rw [clear] at hz
    exact hz
  exact (measureReal_mono (μ:=Measure.pi (fun _ : Fin h => stdGaussian E)) sub).trans
    (gaussian_projected_column_batch Kᗮ b hb h)

#print axioms gaussian_conditioned_distance_batch
end VolumePaper.MultiEnd
