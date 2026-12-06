import VolumePaper.MultiEndGaussianTranspose
import VolumePaper.FrameModel
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

scoped instance arrayMeasurableSpace {n r : ℕ} : MeasurableSpace (RMat n r) :=
  inferInstanceAs (MeasurableSpace (Fin n → Fin r → ℝ))

noncomputable def standardCoordinates (n : ℕ) : Measure (Fin n→ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 1)

noncomputable def standardArray (n r : ℕ) : Measure (RMat n r) :=
  Measure.pi (fun _ => standardCoordinates r)

instance standardCoordinates_probability (n : ℕ) : IsProbabilityMeasure (standardCoordinates n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => gaussianReal 0 1)))

instance standardArray_probability (n r : ℕ) : IsProbabilityMeasure (standardArray n r) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => standardCoordinates r)))

theorem transpose_standard_array (n r : ℕ) : MeasurePreserving Matrix.transpose (standardArray n r) (standardArray r n) := by
  let μ := gaussianReal 0 1
  let f := iid_restrict_labels μ ((Equiv.prodComm (Fin r) (Fin n)).toEmbedding)
  exact ((iid_grid_uncurry μ (Fin r) (Fin n)).symm).comp (f.comp (iid_grid_uncurry μ (Fin n) (Fin r)))

def prependArrayRow {n r : ℕ} (a : Fin r→ℝ) (M : RMat n r) : RMat (n+1) r := Fin.cons a M

def prependArrayColumn {n r : ℕ} (a : Fin n→ℝ) (M : RMat n r) : RMat n (r+1) :=
  (prependArrayRow a Mᵀ)ᵀ

theorem prepend_row_standard (n r : ℕ) : MeasurePreserving
    (fun z : (Fin r→ℝ)×RMat n r => prependArrayRow z.1 z.2)
    ((standardCoordinates r).prod (standardArray n r)) (standardArray (n+1) r) := by
  let μ := standardCoordinates r
  have law := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  convert law using 1
  funext z i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [prependArrayRow,MeasurableEquiv.piFinSuccAbove]
  · simp [prependArrayRow,MeasurableEquiv.piFinSuccAbove]

theorem prepend_column_standard (n r : ℕ) : MeasurePreserving
    (fun z : (Fin n→ℝ)×RMat n r => prependArrayColumn z.1 z.2)
    ((standardCoordinates n).prod (standardArray n r)) (standardArray n (r+1)) := by
  exact (transpose_standard_array (r+1) n).comp ((prepend_row_standard r n).comp
    ((MeasurePreserving.id (standardCoordinates n)).prod (transpose_standard_array n r)))

noncomputable def basisRadius {n : ℕ} (a : Fin n→ℝ) := Real.sqrt (∑i,a i^2)

theorem coordinate_rotation {n : ℕ} (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun v : Fin n→ℝ => WithLp.ofLp (e (WithLp.toLp 2 v)))
      (standardCoordinates n) (standardCoordinates n) := by
  let law : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n→ℝ)) (standardCoordinates n)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have preserve : MeasurePreserving e (stdGaussian _) (stdGaussian _) := ⟨e.continuous.measurable,stdGaussian_map e⟩
  exact law.symm.comp (preserve.comp law)

/-- There is an orthogonal change of coordinates taking a frozen real
vector to its radius times the first coordinate vector. -/
theorem rotate_to_axis {n : ℕ} (x : Fin (n+1)→ℝ) :
    ∃ e : EuclideanSpace ℝ (Fin (n+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n+1)),
      WithLp.ofLp (e (WithLp.toLp 2 x))=Fin.cons (α := fun _ => ℝ) (basisRadius x) (fun _ => 0) := by
  let v := WithLp.toLp 2 x
  let w := WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (basisRadius x) (fun _ : Fin n => (0:ℝ)))
  have equal : ‖v‖=‖w‖ := by
    have a := EuclideanSpace.real_norm_sq_eq v
    have b := EuclideanSpace.real_norm_sq_eq w
    rw [Fin.sum_univ_succ] at b
    change ‖w‖^2=(basisRadius x)^2+∑_i : Fin n,(0:ℝ)^2 at b
    simp only [zero_pow (by decide : 2≠0),sum_const_zero,add_zero] at b
    have q : (basisRadius x)^2=∑i,x i^2 := Real.sq_sqrt (sum_nonneg (fun j _ => sq_nonneg _))
    change ‖v‖^2=∑i,x i^2 at a
    nlinarith only [a,b,q,norm_nonneg v,norm_nonneg w]
  let e := Submodule.reflection (ℝ ∙ (v-w))ᗮ
  exact ⟨e,congrArg WithLp.ofLp (Submodule.reflection_sub equal)⟩

#print axioms prepend_column_standard
#print axioms rotate_to_axis
end VolumePaper.MultiEnd

