import VolumePaper.MultiEndHaarMinorRank
import VolumePaper.MultiEndHaarConditionalProbability

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

noncomputable def haarRowFailure {N r q : ℕ} (f : Fin q ↪ Fin N) (c z h : ℝ) : Set (RMat N r) :=
  {U | (c • ((U.submatrix f id)*(U.submatrix f id)ᵀ)+z • (1 : Square q))⁻¹.trace≤h}

/-- One fixed observed Haar minor, compared at its exact whitening
scale to one actual rectangular Gaussian minor, for every positive
ridge and every Markov slack. -/
theorem haar_physical_minor_ridge_comparison (s a q : ℕ)
    (e : Fin (a+(q+1)) ↪ Fin (s+(a+(q+1)))) (f : Fin (q+1) ↪ Fin (s+(a+(q+1))))
    (room : q+2<s+(a+(q+1))) {z h H : ℝ} (zp : 0<z) (hp : 0<H) :
    let r := a+(q+1)
    let N := s+r
    let c := (N:ℝ)-q-2
    ENNReal.ofReal (1-h/H)*haarFrame N r e (haarRowFailure (r:=r) f c z h) ≤
      standardArray r (q+1) (smallRidgeTrace r (q+1) z H) := by
  let r := a+(q+1)
  let N := s+r
  let μ := standardArray N r
  let ν := haarFrame N r e
  let c := (N:ℝ)-q-2
  let p := ENNReal.ofReal (1-h/H)
  let row (U : RMat N r) := U.submatrix f id
  let K := haarRowFailure (r:=r) f c z h
  let S := {B : Square N | (B.submatrix f f+z • (1 : Square (q+1)))⁻¹.trace≤H}
  letI : BorelSpace (Square N) := inferInstanceAs (BorelSpace (Fin N→Fin N→ℝ))
  letI : BorelSpace (RMat N r) := inferInstanceAs (BorelSpace (Fin N→Fin r→ℝ))
  have ms : MeasurableSet S := by
    let T (B : Square N) := B.submatrix f f+z • (1 : Square (q+1))
    apply measurableSet_le (continuous_inverse_trace_measurable T ?_) measurable_const
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun B : Fin N→Fin N→ℝ=>B (f i) (f j)+z*(1 : Square (q+1)) i j)
    fun_prop
  have mk : MeasurableSet K := by
    let T (U : RMat N r) := c • (row U*(row U)ᵀ)+z • (1 : Square (q+1))
    apply measurableSet_le (continuous_inverse_trace_measurable T ?_) measurable_const
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun U : Fin N→Fin r→ℝ=>c*(∑k,U (f i) k*U (f j) k)+z*(1 : Square (q+1)) i j)
    fun_prop
  have average := gaussian_gram_section_average s r e S ms
  let C (A : RMat N r) := (row A)ᵀ
  have law : MeasurePreserving C μ (standardArray r (q+1)) :=
    (transpose_standard_array (q+1) r).comp (iid_restrict_labels (standardCoordinates r) f)
  have raw : μ {A | A*Aᵀ∈S}=standardArray r (q+1) (smallRidgeTrace r (q+1) z H) := by
    rw [←law.measure_preimage (small_ridge_trace_measurable r (q+1) z H).nullMeasurableSet]
    congr 1
  change p*ν K≤_
  rw [←raw,←average]
  rw [show p*ν K=∫⁻ U,K.indicator (fun _=>p) U ∂ν by rw [lintegral_indicator mk]; simp]
  apply lintegral_mono_ae
  filter_upwards [haar_minor_full_rank s a (q+1) e f] with U pd
  by_cases fail : U∈K
  · rw [Set.indicator_of_mem fail]
    let embed : Fin (q+1) ↪ Fin r := Fin.castLEEmb (by dsimp [r]; omega)
    have cond := observed_mixed_score_markov room embed (row U) pd zp hp fail
    exact cond
  · rw [Set.indicator_of_notMem fail]; exact zero_le

#print axioms haar_physical_minor_ridge_comparison
end VolumePaper.MultiEnd
