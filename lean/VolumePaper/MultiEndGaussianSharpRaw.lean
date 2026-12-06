import VolumePaper.MultiEndGaussianSharpDistances
import VolumePaper.MultiEndGaussianRawGrams
import Mathlib.Analysis.InnerProductSpace.GramMatrix

namespace VolumePaper.MultiEnd
open Module Matrix MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators RealInnerProductSpace

private theorem raw_gram_positive {s t : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin t))
    (li : LinearIndependent ℝ a) : ((rawColumns a)ᵀ*rawColumns a).PosDef := by
  have eq : (rawColumns a)ᵀ*rawColumns a=Matrix.gram ℝ a := by
    ext i j
    simp only [Matrix.gram_apply,EuclideanSpace.inner_eq_star_dotProduct,Matrix.mul_apply,
      Matrix.transpose_apply,rawColumns,dotProduct]
    exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
  rw [eq]
  exact Matrix.posDef_gram_of_linearIndependent li

/-- The first raw Gaussian minor lemma with actual simultaneous positive
definiteness and inverse traces on every physical row subset, in arbitrary
order. A further exceptional event may be excluded using any remaining
probability budget. Taking it empty yields an unconditional witness. -/
theorem gaussian_sharp_raw_gram {t h : ℕ} (hp : 0<h) (size : 3*Real.sqrt t≤h)
    (W : Set (Fin (4*t) → EuclideanSpace ℝ (Fin t)))
    (budget : (Measure.pi (fun _ : Fin (4*t) => stdGaussian (EuclideanSpace ℝ (Fin t)))).real W+
      Real.exp (-2*(t:ℝ))<1) :
    ∃ x : Fin (4*t) → EuclideanSpace ℝ (Fin t),x∉W ∧
      ∀{s : ℕ},s≤t → ∀f : Fin s ↪ Fin (4*t),
        let M := rawColumns (x ∘ f)
        (Mᵀ*M).PosDef ∧ (s-h:ℕ)/((7/2:ℝ)*(t-s+h:ℕ))≤(Mᵀ*M)⁻¹.trace := by
  classical
  let E := EuclideanSpace ℝ (Fin t)
  let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
  let F (p : GaussianDistanceTest (4*t) t h) :=
    {x : Fin (4*t) → E | (fun i => x (gaussianTestLabels p (.inr i))) ∈
      simultaneousDistanceEvent (fun j => x (gaussianTestLabels p (.inl j))) ((7/2:ℝ)*(t-p.val.1.card:ℕ))}
  let G (x : Fin (4*t) → E) := ∀s : ℕ,∀f : Fin s ↪ Fin (4*t),s≤t → LinearIndependent ℝ (x ∘ f)
  have rank : ∀ᵐ x ∂μ,G x := by
    apply ae_all_iff.mpr
    intro s
    apply ae_all_iff.mpr
    intro f
    by_cases st : s≤t
    · have me : MeasurableSet {a : Fin s → E | LinearIndependent ℝ a} :=
        isOpen_setOf_linearIndependent.measurableSet
      have law := iid_restrict_labels (stdGaussian E) f
      have act := gaussian_columns_general_position (E:=E) s (by simpa [E] using st)
      rw [←law.map_eq,ae_map_iff law.aemeasurable me] at act
      exact act.mono (fun _ ho _ => ho)
    · exact Filter.Eventually.of_forall (fun _ hs => (st hs).elim)
  let A := (W ∪ (⋃p,F p)) ∪ {x | ¬G x}
  have rank0 : μ.real {x | ¬G x}=0 := by rw [measureReal_def,ae_iff.mp rank]; rfl
  have low : μ.real A<1 := by
    have h1 := measureReal_union_le (μ:=μ) (W ∪ ⋃p,F p) {x | ¬G x}
    have h2 := measureReal_union_le (μ:=μ) W (⋃p,F p)
    have h3 : μ.real (⋃p,F p)≤Real.exp (-2*(t:ℝ)) := sharp_distance_union t h size
    change μ.real W+Real.exp (-2*(t:ℝ))<1 at budget
    change μ.real A≤_ at h1
    linarith
  have ex : ∃x,x∉A := by
    by_contra! no
    have all : A=Set.univ := Set.eq_univ_of_forall no
    rw [all,measureReal_univ_eq_one] at low
    exact (lt_irrefl _ low)
  obtain ⟨x,hx⟩ := ex
  have good : x∉W ∧ (∀p,x∉F p) ∧ G x := by simpa [A,not_or,and_assoc] using hx
  refine ⟨x,good.1,?_⟩
  intro s st f
  have pd := raw_gram_positive (x ∘ f) (good.2.2 s f st)
  exact ⟨pd,gaussian_raw_gram_from_distances hp x good.2.1 st f pd⟩

#print axioms gaussian_sharp_raw_gram
end VolumePaper.MultiEnd
