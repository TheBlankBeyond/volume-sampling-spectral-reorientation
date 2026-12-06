import VolumePaper.MultiEndHaarProjectedInverse
import Mathlib.MeasureTheory.Integral.Prod

namespace VolumePaper.MultiEnd
open Matrix Module Finset Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

private theorem bounded_conditional_mean {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    {F : A×B→ℝ} (mf : Measurable F) (pos : ∀p,0≤F p) {t : ℝ}
    (fiber : ∀ᵐ a ∂μ,Integrable (fun b=>F (a,b)) ν ∧ (∫ b,F (a,b) ∂ν)≤t) :
    Integrable F (μ.prod ν) ∧ (∫ p,F p ∂(μ.prod ν))≤t := by
  have nn (a : A) : 0≤∫ b,F (a,b) ∂ν := integral_nonneg (fun _=>pos _)
  have ig : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
    refine ⟨fiber.mono (fun _ h=>h.1),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (pos _)]
    apply (integrable_const (μ:=μ) t).mono' mf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [fiber] with a bound
    simpa only [Real.norm_eq_abs,abs_of_nonneg (nn a)] using bound.2
  refine ⟨ig,?_⟩
  rw [integral_prod F ig]
  apply (integral_mono_of_nonneg (Filter.Eventually.of_forall nn) (integrable_const t)
    (fiber.mono (fun _ h=>h.2))).trans_eq
  simp

noncomputable def physicalInverseDiagonal {n q : ℕ} (i : Fin q)
    (a : Fin q→EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((rawColumns a)ᵀ*rawColumns a)⁻¹ i i

theorem measurable_physical_inverse_diagonal {n q : ℕ} (i : Fin q) :
    Measurable (physicalInverseDiagonal (n:=n) i) := by
  let F (a : Fin q→EuclideanSpace ℝ (Fin n)) := (rawColumns a)ᵀ*rawColumns a
  have c : Continuous F := by
    apply continuous_pi; intro j
    apply continuous_pi; intro k
    change Continuous (fun a : Fin q→EuclideanSpace ℝ (Fin n)=>∑p,a j p*a k p)
    fun_prop
  have adj : Continuous (fun a=>(F a).adjugate i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp c.matrix_adjugate)
  change Measurable (fun a=>(F a)⁻¹ i i)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact c.matrix_det.measurable.inv.mul adj.measurable

/-- One diagonal of an actual inverse Gaussian feature Gram, with the exact
N-(q+1)-1 denominator. No inverse-moment or conditional-law premise. -/
theorem gaussian_inverse_wishart_first {n q : ℕ} (room : q+2<n) :
    let E := EuclideanSpace ℝ (Fin n)
    let μ := Measure.pi (fun _ : Fin (q+1)=>stdGaussian E)
    Integrable (physicalInverseDiagonal (n:=n) (0 : Fin (q+1))) μ ∧
      (∫ a,physicalInverseDiagonal (n:=n) (0 : Fin (q+1)) a ∂μ)≤1/((n:ℝ)-q-2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ := Measure.pi (fun _ : Fin q=>stdGaussian E)
  let ν := stdGaussian E
  let P := physicalInverseDiagonal (n:=n) (0 : Fin (q+1))
  let combine := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1)=>E) 0).symm
  have law := (measurePreserving_piFinSuccAbove (fun _ : Fin (q+1)=>ν) 0).symm
  let F (p : (Fin q→E)×E) := P (combine (p.2,p.1))
  have mP := measurable_physical_inverse_diagonal (n:=n) (0 : Fin (q+1))
  have mf : Measurable F := mP.comp (combine.measurable.comp measurable_swap)
  have pos (p) : 0≤F p := (Matrix.posSemidef_conjTranspose_mul_self _).inv.diag_nonneg
  have eq (a : Fin q→E) (x : E) : combine (x,a)=Fin.cons x a := by
    ext i
    simp [combine,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero]
  have full : finrank ℝ E=n := by simp [E]
  have fiber : ∀ᵐ a ∂μ,Integrable (fun x=>F (a,x)) ν ∧ (∫ x,F (a,x) ∂ν)≤1/((n:ℝ)-q-2) := by
    filter_upwards [gaussian_columns_general_position (E:=E) q (by omega)] with a li
    let K := Submodule.span ℝ (Set.range a)
    have dim : finrank ℝ K=q := by simpa only [Fintype.card_fin] using finrank_span_eq_card li
    have split := K.finrank_add_finrank_orthogonal
    have roomK : 2<finrank ℝ Kᗮ := by omega
    have projected := gaussian_inverse_projected_energy Kᗮ roomK
    have ip : Integrable (fun x : E=>(‖Kᗮ.orthogonalProjection x‖^2)⁻¹) ν := by
      by_contra fail
      rw [integral_undef fail] at projected
      exact (one_div_pos.mpr (sub_pos.mpr (show (2:ℝ)<finrank ℝ Kᗮ by exact_mod_cast roomK))).ne' projected.symm
    have avoid : ∀ᵐ x ∂ν,x∉K := ae_iff.mpr (by simpa only [not_not] using gaussian_subspace_null K (by omega))
    refine ⟨ip.mono' (mf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_,?_⟩
    · filter_upwards [avoid] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (pos (a,x))]
      change P (combine (x,a))≤_
      rw [eq]
      exact inverse_gram_diagonal_le_projected a x hx
    · simpa only [F,eq,P,physicalInverseDiagonal] using conditional_inverse_wishart_diagonal room a li
  obtain ⟨fi,bound⟩ := bounded_conditional_mean μ ν mf pos fiber
  have joint := law.comp (Measure.measurePreserving_swap (μ:=μ) (ν:=ν))
  refine ⟨(joint.integrable_comp mP.aestronglyMeasurable).mp fi,?_⟩
  rwa [←joint.map_eq,integral_map joint.aemeasurable mP.aestronglyMeasurable]

#print axioms gaussian_inverse_wishart_first
end VolumePaper.MultiEnd
