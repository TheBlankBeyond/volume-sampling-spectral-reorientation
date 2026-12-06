import VolumePaper.FixedEndGame

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Below the finite-law supremum there is a single finite isotropic law for
which every positive-definite k-word has cost strictly above the threshold. -/
theorem extended_design_lower_witness {r k : ℕ} (D : Square r) (B : ℝ)
    (hB : (B:EReal)<extendedDesign k D) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (W : RMat m r), Isotropic p W ∧
      ∀ f : Fin k → Fin m, let X := W.submatrix f id
        (D+Xᵀ*X).PosDef → B<(D+Xᵀ*X)⁻¹.trace := by
  obtain ⟨z,⟨m,p,W,hi,rfl⟩,h⟩ := lt_sSup_iff.mp hB
  refine ⟨m,p,W,hi,?_⟩
  intro f
  let X := W.submatrix f id
  change (D+Xᵀ*X).PosDef → B<(D+Xᵀ*X)⁻¹.trace
  intro hp
  have H := h.trans_le (iInf_le _ f)
  simpa only [show W.submatrix f id=X from rfl,if_pos hp,EReal.coe_lt_coe_iff] using H

/-- Uniform lower passage over a finite family of selected count patterns,
including singular limiting information matrices with divergent costs. -/
theorem finite_pattern_lower {ι γ : Type*} [Fintype γ] {l : Filter ι} {r : ℕ}
    (M : ι → γ → Square r) (Z : γ → Square r)
    (hp : ∀ f, ∀ᶠ i in l, (M i f).PosDef)
    (hz : ∀ f, Tendsto (fun i => M i f) l (𝓝 (Z f)))
    (hZ : ∀ f, (Z f).PosSemidef) (C : ℝ)
    (hc : ∀ f, (Z f).PosDef → C<(Z f)⁻¹.trace) :
    ∀ᶠ i in l, ∀ f, C<(M i f)⁻¹.trace := by
  apply Filter.eventually_all.mpr
  intro f
  by_cases hs : (Z f).det=0
  · exact (singular_information_diverges _ (hp f) (hz f) hs).eventually (eventually_gt_atTop C)
  · have hd : (Z f).PosDef := (hZ f).posDef_iff_det_ne_zero.mpr hs
    have hinv : ContinuousAt (fun K : Square r => K⁻¹) (Z f) := by
      apply continuousAt_matrix_inv
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hs
    have hh : Tendsto (fun i => (M i f)⁻¹.trace) l (𝓝 ((Z f)⁻¹.trace)) :=
      (continuous_id.matrix_trace.continuousAt.comp hinv).tendsto.comp (hz f)
    exact hh.eventually_const_lt (hc f hd)

/-- The mass-normalized coefficient of a used group converges to its exact
integer multiplicity. This includes unused groups and arbitrary finite
multiplicities without dividing by the multiplicity itself. -/
theorem pile_information_weight {ι : Type*} {l : Filter ι} (t A : ι → ℝ) {p : ℝ}
    (hp : 0<p) (ht : Tendsto t l (𝓝 p)) (ha : Tendsto A l (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => p*j/(t i-((j:ℝ)-1)*A i)) l (𝓝 (j:ℝ)) := by
  have den : Tendsto (fun i => t i-((j:ℝ)-1)*A i) l (𝓝 p) := by
    simpa using ht.sub ((tendsto_const_nhds (x := (j:ℝ)-1)).mul ha)
  simpa [hp.ne'] using (tendsto_const_nhds (x := p*(j:ℝ))).div den hp.ne'

end
end VolumePaper.FixedEnd
