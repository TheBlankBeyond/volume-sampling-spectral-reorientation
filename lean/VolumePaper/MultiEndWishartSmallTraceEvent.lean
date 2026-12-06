import VolumePaper.MultiEndWishartIndependentRadii

namespace VolumePaper.MultiEnd
open Finset Matrix Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

def smallRawTrace (n r : ℕ) (h : ℝ) : Set (RMat n r) := {A | (Aᵀ*A)⁻¹.trace≤h}

theorem small_raw_trace_measurable (n r : ℕ) (h : ℝ) : MeasurableSet (smallRawTrace n r h) := by
  let gram (A : Fin n→Fin r→ℝ) : Square r := (Matrix.of A)ᵀ*(Matrix.of A)
  have cg : Continuous gram := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun A : Fin n→Fin r→ℝ=>∑k,A k i*A k j)
    fun_prop
  have x : Measurable (fun A=>(gram A).det⁻¹*(gram A).adjugate.trace) :=
    cg.matrix_det.measurable.inv.mul cg.matrix_adjugate.matrix_trace.measurable
  have m := measurableSet_le x (measurable_const (a:=h))
  change MeasurableSet {A : Fin n→Fin r→ℝ | (gram A)⁻¹.trace≤h}
  simpa only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.trace_smul,smul_eq_mul] using m

theorem small_raw_trace_left (n r : ℕ) (h : ℝ) : leftInvariant (smallRawTrace n r h) := by
  intro P hp A
  change (((P*A)ᵀ*(P*A))⁻¹.trace≤h)↔_
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Pᵀ P A,show Pᵀ*P=1 from hp,Matrix.one_mul]
  rfl

theorem small_raw_trace_right (n r : ℕ) (h : ℝ) : axisInvariant (smallRawTrace n r h) := by
  intro Q hq _ A
  have eq : Q⁻¹=Qᵀ := Matrix.inv_eq_left_inv hq
  have teq : (Qᵀ)⁻¹=Q := by rw [←transpose_nonsing_inv,eq,transpose_transpose]
  change (((A*Qᵀ)ᵀ*(A*Qᵀ))⁻¹.trace≤h)↔_
  rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ A Qᵀ,
    Matrix.mul_inv_rev,Matrix.mul_inv_rev,teq,eq,Matrix.trace_mul_comm,←Matrix.mul_assoc,
    show Qᵀ*Q=1 from hq,Matrix.one_mul]
  rfl

theorem gaussian_small_trace_law (s r : ℕ) (h : ℝ) :
    standardArray (s+r) r (smallRawTrace (s+r) r h)=independentChiIntegral s r
      (fun d u => (smallRawTrace (s+r) r h).indicator (fun _=>1) (rectangularChiStair s r d u)) := by
  rw [gaussian_bidiagonal_exact_law _ _ _ (small_raw_trace_measurable _ _ _) (small_raw_trace_left _ _ _)
    (small_raw_trace_right _ _ _),chi_event_as_independent_integral]

#print axioms gaussian_small_trace_law
end VolumePaper.MultiEnd

