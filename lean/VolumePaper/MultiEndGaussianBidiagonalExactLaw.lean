import VolumePaper.MultiEndGaussianBidiagonalLaw

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- Exact one-step disintegration of the Gaussian array on arbitrary
orthogonally invariant tests, without a measurable Householder choice. -/
theorem bidiagonal_exact_step {n r : ℕ} {S : Set (RMat (n+1) (r+1))} (ms : MeasurableSet S)
    (left : leftInvariant S) (right : axisInvariant S) :
    standardArray (n+1) (r+1) S =
      ∫⁻v,∫⁻b,standardArray n r (guardedBlock (basisRadius v) (axisColumn r (basisRadius b)) ⁻¹' S)
        ∂(standardCoordinates r) ∂(standardCoordinates (n+1)) := by
  have ml := prepend_column_standard (n+1) r
  rw [←ml.measure_preimage ms.nullMeasurableSet,Measure.prod_apply (ml.measurable ms)]
  apply lintegral_congr
  intro v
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
  have row := prepend_row_standard n r
  rw [←row.measure_preimage (mp ms).nullMeasurableSet,Measure.prod_apply (row.measurable (mp ms))]
  apply lintegral_congr
  intro b
  let u := basisRadius b
  obtain ⟨Q,hQ,al⟩ := gaussian_axis_matrix_all b
  let g := guardedBlock (n:=n) d (axisColumn r u)
  have mg : Measurable g := measurable_guarded _ _
  have transrow : (Prod.mk b ⁻¹' ((fun t : (Fin r→ℝ)×RMat n r => prependArrayRow t.1 t.2) ⁻¹' (pc ⁻¹' S)))=
      (fun A : RMat n r => A*Qᵀ) ⁻¹' (g ⁻¹' S) := by
    ext A
    change guardedBlock d b A∈S ↔ guardedBlock d (axisColumn r u) (A*Qᵀ)∈S
    rw [←al,←guarded_right]
    exact (right _ (lift_orthogonal hQ) (lift_fixes_axis Q) _).symm
  rw [transrow,(gaussian_array_right hQ).measure_preimage (mg ms).nullMeasurableSet]

/-- Evaluation functional for the independent chi diagonal and
superdiagonal radii of a rectangular Gaussian bidiagonalization. -/
noncomputable def chiBidiagonalProbability (s : ℕ) : (r : ℕ) → Set (RMat (s+r) r) → ℝ≥0∞
  | 0,S => (Measure.dirac (0 : RMat (s+0) 0)) S
  | r+1,S => ∫⁻v,∫⁻b,chiBidiagonalProbability s r (guardedBlock (basisRadius v) (axisColumn r (basisRadius b)) ⁻¹' S)
        ∂(standardCoordinates r) ∂(standardCoordinates (s+r+1))

/-- The complete Gaussian bidiagonal law, on all invariant measurable
events and in every rectangular excess. It supplies upper and lower tails. -/
theorem gaussian_bidiagonal_exact_law (s r : ℕ) (S : Set (RMat (s+r) r)) (ms : MeasurableSet S)
    (left : leftInvariant S) (right : axisInvariant S) :
    standardArray (s+r) r S=chiBidiagonalProbability s r S := by
  classical
  induction r with
  | zero =>
    by_cases inside : (0 : RMat (s+0) 0)∈S
    · have all : S=Set.univ := Set.eq_univ_of_forall (fun A=>by
        have eq : A=0 := by ext i j; exact j.elim0
        simpa [eq] using inside)
      simp [all,chiBidiagonalProbability]
    · have out : S=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun A => by
        have eq : A=0 := by ext i j; exact j.elim0
        simpa [eq] using inside)
      simp [out,chiBidiagonalProbability]
  | succ r ih =>
    change standardArray ((s+r)+1) (r+1) S=chiBidiagonalProbability s (r+1) S
    rw [bidiagonal_exact_step (n:=s+r) ms left right]
    refine lintegral_congr (fun v => lintegral_congr (fun b => ?_))
    let d := basisRadius v
    let u := basisRadius b
    let e := guardedBlock (n:=s+r) d (axisColumn r u)
    apply ih (e ⁻¹' S) ((measurable_guarded _ _) ms)
    · intro P hp A
      change guardedBlock d (axisColumn r u) (P*A)∈S ↔ guardedBlock d (axisColumn r u) A∈S
      rw [←guarded_left]
      exact left _ (lift_orthogonal hp) _
    · intro Q hq fix A
      change guardedBlock d (axisColumn r u) (A*Qᵀ)∈S ↔ guardedBlock d (axisColumn r u) A∈S
      nth_rw 1 [←fix u]
      rw [←guarded_right]
      exact right _ (lift_orthogonal hq) (lift_fixes_axis Q) _

#print axioms gaussian_bidiagonal_exact_law
end VolumePaper.MultiEnd
