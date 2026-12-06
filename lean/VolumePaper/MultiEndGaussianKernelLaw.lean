import VolumePaper.MultiEndGaussianTranspose
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

namespace VolumePaper.MultiEnd
open Module Finset MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

abbrev GaussianSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem gram_schmidt_measurable {t : ℕ} (j : Fin t) :
    Measurable (fun a : Fin t → GaussianSpace t => gramSchmidt ℝ a j) := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    simp_rw [gramSchmidt_def ℝ _ j,Submodule.starProjection_singleton]
    apply Measurable.sub (measurable_pi_apply j)
    apply Finset.measurable_fun_sum
    intro i hi
    have meas := ih i (Finset.mem_Iio.mp hi)
    exact (((meas.inner (measurable_pi_apply j)).div (meas.norm.pow_const 2)).smul meas)

theorem normalized_gram_schmidt_measurable {t : ℕ} (j : Fin t) :
    Measurable (fun a : Fin t → GaussianSpace t => gramSchmidtNormed ℝ a j) := by
  have ms := gram_schmidt_measurable j
  exact ms.norm.inv.smul ms

/-- A genuinely measurable choice of the tested Gaussian columns as a
function of both a completed random frame and the remaining actual rows. -/
noncomputable def testedKernelColumns {t u v : ℕ} (f : Fin v ↪ Fin t)
    (a : Fin t → GaussianSpace t) (b : Fin u → GaussianSpace t) : Fin v → GaussianSpace u :=
  fun j => WithLp.toLp 2 (fun i => ⟪gramSchmidtNormed ℝ a (f j),b i⟫_ℝ)

theorem tested_kernel_columns_measurable {t u v : ℕ} (f : Fin v ↪ Fin t) :
    Measurable (fun z : (Fin t → GaussianSpace t) × (Fin u → GaussianSpace t) =>
      testedKernelColumns f z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro j
  apply (MeasurableEquiv.toLp 2 (Fin u→ℝ)).measurable.comp
  apply measurable_pi_iff.mpr
  intro i
  exact ((normalized_gram_schmidt_measurable _).comp measurable_fst).inner
    ((measurable_pi_apply i).comp measurable_snd)

/-- In any completed full-rank frame the selected orthonormal coordinates
of the remaining rows, transposed, have the standard product Gaussian law. -/
theorem tested_kernel_columns_fixed {t u v : ℕ} (f : Fin v ↪ Fin t)
    (a : Fin t → GaussianSpace t) (ha : LinearIndependent ℝ a) :
    MeasurePreserving (testedKernelColumns (u:=u) f a)
      (Measure.pi (fun _ => stdGaussian (GaussianSpace t)))
      (Measure.pi (fun _ => stdGaussian (GaussianSpace u))) := by
  classical
  let B := gramSchmidtOrthonormalBasis (𝕜:=ℝ) (E:=GaussianSpace t) (by simp) a
  let μ := gaussianReal 0 1
  have coords (k : ℕ) : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin k→ℝ))
      (Measure.pi (fun _ : Fin k => μ)) (stdGaussian (GaussianSpace k)) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have rotate : MeasurePreserving B.repr (stdGaussian (GaussianSpace t)) (stdGaussian (GaussianSpace t)) :=
    ⟨B.repr.continuous.measurable,stdGaussian_map B.repr⟩
  let D (x : GaussianSpace t) := WithLp.toLp 2 (fun j : Fin v => B.repr x (f j))
  have restrict : MeasurePreserving D (stdGaussian (GaussianSpace t)) (stdGaussian (GaussianSpace v)) :=
    (coords v).comp ((iid_restrict_labels μ f).comp ((coords t).symm.comp rotate))
  have law := (gaussian_matrix_transpose u v).comp (measurePreserving_pi _ _ (fun _ => restrict))
  have same (j : Fin t) : B j=gramSchmidtNormed ℝ a j := by
    apply gramSchmidtOrthonormalBasis_apply
    intro eq
    have one := gramSchmidtNormed_unit_length j ha
    rw [eq,norm_zero] at one
    norm_num at one
  convert law using 1
  funext b j
  ext i
  exact (show ⟪gramSchmidtNormed ℝ a (f j),b i⟫_ℝ=B.repr (b i) (f j) by
    rw [OrthonormalBasis.repr_apply_apply,same])

/-- Fubini integrates out the random completion. The auxiliary rows can
consequently be reused in all label tests. -/
theorem tested_kernel_columns_joint {t u v : ℕ} (f : Fin v ↪ Fin t) :
    MeasurePreserving (fun z : (Fin t → GaussianSpace t) × (Fin u → GaussianSpace t) =>
      testedKernelColumns f z.1 z.2)
      ((Measure.pi (fun _ : Fin t => stdGaussian (GaussianSpace t))).prod
        (Measure.pi (fun _ : Fin u => stdGaussian (GaussianSpace t))))
      (Measure.pi (fun _ : Fin v => stdGaussian (GaussianSpace u))) := by
  let μ := Measure.pi (fun _ : Fin t => stdGaussian (GaussianSpace t))
  let ν := Measure.pi (fun _ : Fin u => stdGaussian (GaussianSpace t))
  let θ := Measure.pi (fun _ : Fin v => stdGaussian (GaussianSpace u))
  let F (z : (Fin t → GaussianSpace t) × (Fin u → GaussianSpace t)) := testedKernelColumns f z.1 z.2
  have meas : Measurable F := tested_kernel_columns_measurable f
  refine ⟨meas,Measure.ext (fun S ms => ?_)⟩
  rw [Measure.map_apply meas ms,Measure.prod_apply (meas ms)]
  have gp := gaussian_columns_general_position (E:=GaussianSpace t) t (by simp)
  have same : ∀ᵐ a ∂μ,ν (testedKernelColumns f a ⁻¹' S)=θ S := by
    filter_upwards [gp] with a ha
    have law := tested_kernel_columns_fixed (u:=u) f a ha
    exact law.measure_preimage ms.nullMeasurableSet
  change (∫⁻ a,ν (testedKernelColumns f a ⁻¹' S) ∂μ)=θ S
  rw [lintegral_congr_ae same]
  simp

#print axioms tested_kernel_columns_joint
end VolumePaper.MultiEnd
