import VolumePaper.MultiEndGaussianBidiagonalBlock
import VolumePaper.MultiEndChiRadius

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

def fixesAxis {r : ℕ} (Q : Square r) := ∀a : ℝ,Q*ᵥaxisColumn r a=axisColumn r a

theorem lift_fixes_axis {r : ℕ} (Q : Square r) : fixesAxis (liftRotation Q) := by
  intro a
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [liftRotation,guardedBlock,mulVec,dotProduct,Fin.sum_univ_succ]

def leftInvariant {n r : ℕ} (S : Set (RMat n r)) :=
  ∀ P : Square n, Orthogonal P → ∀ A : RMat n r, P*A∈S ↔ A∈S

def axisInvariant {n r : ℕ} (S : Set (RMat n r)) :=
  ∀ Q : Square r, Orthogonal Q → fixesAxis Q → ∀ A : RMat n r, A*Qᵀ∈S ↔ A∈S

private theorem product_section_floor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {S : Set (X×Y)} (ms : MeasurableSet S)
    {U : Set X} (mu : MeasurableSet U) {p q : ℝ≥0∞} (mass : p≤μ U)
    (slice : ∀x∈U,q≤ν (Prod.mk x ⁻¹' S)) : p*q≤(μ.prod ν) S := by
  classical
  rw [Measure.prod_apply ms]
  calc
    p*q≤μ U*q := mul_le_mul_right' mass q
    _ = ∫⁻ x,U.indicator (fun _=>q) x ∂μ := by rw [lintegral_indicator mu]; simp [mul_comm]
    _ ≤ _ := by
      apply lintegral_mono
      intro x
      by_cases member : x∈U
      · simpa [member] using slice x member
      · simp [member]

/-- Freeze and rotate the first column and then the remaining first row.
Their independent radii can be tested separately without making an
arbitrary orthogonal completion depend measurably on a Gaussian sample. -/
theorem bidiagonal_step_law {n r : ℕ} {S : Set (RMat (n+1) (r+1))} (ms : MeasurableSet S)
    (left : leftInvariant S) (right : axisInvariant S) (D U : Set ℝ)
    (md : MeasurableSet D) (mu : MeasurableSet U) {p q z : ℝ≥0∞}
    (diag : p≤standardCoordinates (n+1) (basisRadius ⁻¹' D))
    (off : q≤standardCoordinates r (basisRadius ⁻¹' U))
    (core : ∀d∈D,∀u∈U,z≤standardArray n r ((guardedBlock d (axisColumn r u)) ⁻¹' S)) :
    p*(q*z)≤standardArray (n+1) (r+1) S := by
  have mr (k : ℕ) : Measurable (@basisRadius k) := by
    change Measurable (fun x : Fin k→ℝ => Real.sqrt (∑i,x i^2))
    fun_prop
  have ml := prepend_column_standard (n+1) r
  rw [←ml.measure_preimage ms.nullMeasurableSet]
  apply product_section_floor (ml.measurable ms) ((mr _) md) diag
  intro v hv
  let d := basisRadius v
  obtain ⟨P,hP,axis⟩ := gaussian_axis_matrix_all v
  let pc := prependArrayColumn (r:=r) (axisColumn (n+1) d)
  have mp : Measurable pc := measurable_prepend_column _
  have transport : (Prod.mk v ⁻¹' ((fun t : (Fin (n+1)→ℝ)×RMat (n+1) r => prependArrayColumn t.1 t.2) ⁻¹' S))=
      (fun A : RMat (n+1) r => P*A) ⁻¹' (pc ⁻¹' S) := by
    ext A
    change prependArrayColumn v A∈S ↔ prependArrayColumn (axisColumn (n+1) d) (P*A)∈S
    rw [←axis,←left_prepend_column]
    exact (left P hP _).symm
  rw [transport,(gaussian_array_left hP).measure_preimage (mp ms).nullMeasurableSet]
  have mlr := prepend_row_standard n r
  rw [←mlr.measure_preimage (mp ms).nullMeasurableSet]
  apply product_section_floor (mlr.measurable (mp ms)) ((mr _) mu) off
  intro b hb
  let u := basisRadius b
  obtain ⟨Q,hQ,axisQ⟩ := gaussian_axis_matrix_all b
  let g := guardedBlock (n:=n) d (axisColumn r u)
  have mg : Measurable g := measurable_guarded _ _
  have transrow : (Prod.mk b ⁻¹' ((fun t : (Fin r→ℝ)×RMat n r => prependArrayRow t.1 t.2) ⁻¹' (pc ⁻¹' S)))=
      (fun A : RMat n r => A*Qᵀ) ⁻¹' (g ⁻¹' S) := by
    ext A
    change guardedBlock d b A∈S ↔ guardedBlock d (axisColumn r u) (A*Qᵀ)∈S
    rw [←axisQ,←guarded_right]
    exact (right _ (lift_orthogonal hQ) (lift_fixes_axis Q) _).symm
  rw [transrow,(gaussian_array_right hQ).measure_preimage (mg ms).nullMeasurableSet]
  exact core d hv u hb

#print axioms bidiagonal_step_law
end VolumePaper.MultiEnd
