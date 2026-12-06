import VolumePaper.MultiEndGaussianLabels
import VolumePaper.MultiEndGaussianRotations
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model
open scoped BigOperators

abbrev RealOrthogonal (n : ℕ) := Matrix.unitaryGroup (Fin n) ℝ

instance orthogonal_borel (n : ℕ) : BorelSpace (RealOrthogonal n) := by
  change BorelSpace {U : Fin n→Fin n→ℝ // _}
  infer_instance

theorem orthogonal_compact_space (n : ℕ) : CompactSpace (RealOrthogonal n) := by
  classical
  let C : Set (Square n) := Set.univ.pi (fun _=>Set.univ.pi (fun _=>Set.Icc (-1:ℝ) 1))
  have cc : IsCompact C := isCompact_univ_pi (fun _=>isCompact_univ_pi (fun _=>isCompact_Icc))
  apply isCompact_iff_compactSpace.mp
  apply cc.of_isClosed_subset (isClosed_unitary (R:=Square n))
  intro U hu i _ j _
  have ort : Uᵀ*U=1 := hu.1
  have diag := congrFun (congrFun ort j) j
  change (∑a,U a j*U a j)=(1 : Square n) j j at diag
  rw [Matrix.one_apply_eq] at diag
  have term := Finset.single_le_sum (f:=fun a=>U a j*U a j) (fun a _=>mul_self_nonneg _) (Finset.mem_univ i)
  rw [diag] at term
  constructor <;> nlinarith only [term,sq_nonneg (U i j+1),sq_nonneg (U i j-1)]

noncomputable def wholeOrthogonal (n : ℕ) : TopologicalSpace.PositiveCompacts (RealOrthogonal n) := by
  letI := orthogonal_compact_space n
  exact ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

noncomputable def orthogonalHaar (n : ℕ) : Measure (RealOrthogonal n) :=
  Measure.haarMeasure (wholeOrthogonal n)

instance orthogonal_haar_probability (n : ℕ) : IsProbabilityMeasure (orthogonalHaar n) := by
  constructor
  exact Measure.haarMeasure_self (K₀:=wholeOrthogonal n)

instance orthogonal_haar_left (n : ℕ) : (orthogonalHaar n).IsMulLeftInvariant := by
  unfold orthogonalHaar
  infer_instance

instance orthogonal_haar_right (n : ℕ) : (orthogonalHaar n).IsMulRightInvariant := by
  letI := orthogonal_compact_space n
  constructor
  intro U
  haveI : IsProbabilityMeasure (Measure.map (·*U) (orthogonalHaar n)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  haveI : (orthogonalHaar n).IsHaarMeasure := by unfold orthogonalHaar; infer_instance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

#print axioms orthogonal_haar_probability
#print axioms orthogonal_haar_right
end VolumePaper.MultiEnd
