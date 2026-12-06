import VolumePaper.MultiEndHaarConditionalWhitening

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem ridge_markov_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω→ℝ) (m : Measurable F) (ig : Integrable F μ) (nn : ∀x,0≤F x) {h H : ℝ}
    (pos : 0<H) (bound : (∫x,F x ∂μ)≤h) : ENNReal.ofReal (1-h/H) ≤ μ {x | F x≤H} := by
  let T := {x | F x≤H}
  have mt : MeasurableSet T := measurableSet_le m measurable_const
  have mark := (mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ nn) ig H).trans bound
  have incl : Tᶜ ⊆ {x | H≤F x} := by
    intro x hx
    change ¬F x≤H at hx
    exact le_of_lt (not_le.mp hx)
  have frac : μ.real Tᶜ≤h/H := (le_div_iff₀ pos).mpr
    (by simpa only [mul_comm] using (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) incl) pos.le).trans mark)
  have total := measureReal_compl (μ:=μ) mt
  simp only [probReal_univ] at total
  have good : 1-h/H≤μ.real T := by linarith only [frac,total]
  exact (ENNReal.ofReal_le_ofReal good).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))

noncomputable def observedMixedScore {N r q : ℕ} (X : RMat q r) (z : ℝ) (A : RMat N r) :=
  (X*(Aᵀ*A)*Xᵀ+z • (1 : Square q))⁻¹.trace

theorem observed_mixed_score_markov {N r q : ℕ} (room : q+2<N) (e : Fin (q+1) ↪ Fin r)
    (X : RMat (q+1) r) (pd : (X*Xᵀ).PosDef) {z h H : ℝ} (zp : 0<z) (hp : 0<H)
    (cap : (((N:ℝ)-q-2) • (X*Xᵀ)+z • (1 : Square (q+1)))⁻¹.trace≤h) :
    ENNReal.ofReal (1-h/H)≤standardArray N r {A | observedMixedScore X z A≤H} := by
  let μ := standardArray N r
  let F (A : RMat N r) := X*(Aᵀ*A)*Xᵀ+z • (1 : Square (q+1))
  letI : BorelSpace (RMat N r) := inferInstanceAs (BorelSpace (Fin N→Fin r→ℝ))
  let S := observedMixedScore (N:=N) X z
  have mf : Continuous F := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun A : Fin N→Fin r→ℝ=>(∑k,(∑l,X i l*(∑b,A b l*A b k))*X j k)+z*(1 : Square (q+1)) i j)
    fun_prop
  have ms : Measurable S := continuous_inverse_trace_measurable _ mf
  have base (A : RMat N r) : (X*(Aᵀ*A)*Xᵀ).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self A).mul_mul_conjTranspose_same X
  have ridge : (z • (1 : Square (q+1))).PosDef := Matrix.PosDef.one.smul zp
  have top (A) : (F A).PosDef := by
    dsimp only [F]
    rw [add_comm (X*(Aᵀ*A)*Xᵀ)]
    exact ridge.add_posSemidef (base A)
  have nn (A) : 0≤S A := (top A).inv.posSemidef.trace_nonneg
  have ig : Integrable S μ := by
    apply (integrable_const (μ:=μ) (z • (1 : Square (q+1)))⁻¹.trace).mono' ms.aestronglyMeasurable
    apply Filter.Eventually.of_forall; intro A
    rw [Real.norm_eq_abs,abs_of_nonneg (nn A)]
    have diff : (F A-z • (1 : Square (q+1))).PosSemidef := by simpa [F] using base A
    have tr := (inverse_difference_psd ridge (top A) diff).trace_nonneg
    rw [trace_sub] at tr
    exact sub_nonneg.mp tr
  exact ridge_markov_lower μ S ms ig nn hp ((conditional_observed_whitening room e X pd zp).trans cap)

#print axioms observed_mixed_score_markov
end VolumePaper.MultiEnd
