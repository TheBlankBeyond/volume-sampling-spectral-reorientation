import VolumePaper.FixedEndEffectiveDirect

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Physical replication of a near-optimal positive-prior direct law, uniformly
over all distinct k-row selections. -/
theorem direct_virtual_lower {r k : ℕ} (n : ℕ → ℕ) (hgrows : Tendsto n atTop atTop)
    (D : Square r) (pd : D.PosDef) (C : ℝ) (hC : C<(extendedDesign k D).toReal) :
    ∀ᶠ i in atTop, ∃ U : RMat (n i) r,Parseval U ∧ ∀ e : Fin k ↪ Fin (n i),
      C<directRidge D ((Real.sqrt (n i:ℝ) • U).submatrix e id) := by
  have strict := EReal.coe_lt_coe_iff.mpr hC
  rw [direct_positive_game_real D pd] at strict
  obtain ⟨z,⟨m,p,W,iso,rfl⟩,hz⟩ := lt_sSup_iff.mp strict
  have hword (f : Fin k → Fin m) : C<directRidge D (W.submatrix f id) := by
    let X := W.submatrix f id
    have qp : (D+Xᵀ*X).PosDef := pd.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)
    have H := hz.trans_le (iInf_le _ f)
    change (C:EReal)<(if (D+Xᵀ*X).PosDef then ((D+Xᵀ*X)⁻¹.trace:EReal) else ⊤) at H
    rw [if_pos qp,EReal.coe_lt_coe_iff] at H
    exact H
  have pos : 0<m := by
    by_contra h
    have eq : m=0 := by omega
    subst m
    have q := iso.mass
    simp at q
  obtain ⟨b,bs,frac,bpos⟩ := PairEnd.asymptotic_replication_counts pos p iso.positive iso.mass n hgrows
  let d (i : ℕ) (j : Fin m) := Real.sqrt (p j/((b i j:ℝ)/(n i:ℝ)))
  have dlim j : Tendsto (fun i => d i j) atTop (𝓝 1) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div (frac j) (iso.positive j).ne' :
        Tendsto (fun i => p j/((b i j:ℝ)/n i)) atTop (𝓝 (p j/p j)))
    simpa only [Function.comp_def,div_self (iso.positive j).ne',Real.sqrt_one,d] using h
  let V (i : ℕ) : RMat m r := fun j a => d i j*W j a
  have varying (f : Fin k → Fin m) : Tendsto (fun i => (V i).submatrix f id) atTop (𝓝 (W.submatrix f id)) := by
    apply tendsto_pi_nhds.mpr
    intro a
    apply tendsto_pi_nhds.mpr
    intro j
    simpa [V] using (dlim (f a)).mul (tendsto_const_nhds (x:=W (f a) j))
  have scores : ∀ᶠ i in atTop,∀ f : Fin k → Fin m,C< directRidge D ((V i).submatrix f id) := by
    rw [Filter.eventually_all]
    intro f
    exact ((direct_ridge_continuous D pd).continuousAt.tendsto.comp (varying f)).eventually_const_lt (hword f)
  have Npos := hgrows.eventually_gt_atTop 0
  filter_upwards [scores,bpos,Npos] with i hi hb hn
  let E : (Σ j : Fin m,Fin (b i j)) ≃ Fin (n i) := Fintype.equivFinOfCardEq (by simp [bs i])
  let P : RMat m r := fun j a => Real.sqrt (p j)*W j a
  let U := PairEnd.repeatedRows P (b i) E
  refine ⟨U,PairEnd.repeated_rows_parseval P (law_signal_parseval W p iso) (b i) hb E,?_⟩
  intro e
  let f := fun j : Fin k => (E.symm (e j)).1
  have X : (Real.sqrt (n i:ℝ) • U).submatrix e id=(V i).submatrix f id := by
    ext j a
    let l := f j
    have bh : 0<(b i l:ℝ) := by exact_mod_cast hb l
    have nh : 0<(n i:ℝ) := by exact_mod_cast hn
    change Real.sqrt (n i:ℝ)*(Real.sqrt (p l)*W l a/Real.sqrt (b i l:ℝ))=
      Real.sqrt (p l/((b i l:ℝ)/(n i:ℝ)))*W l a
    rw [Real.sqrt_div (iso.positive l).le,Real.sqrt_div bh.le]
    field_simp [(Real.sqrt_pos.mpr bh).ne',(Real.sqrt_pos.mpr nh).ne']
    <;> ring
  rw [X]
  exact hi f

end
end VolumePaper.FixedEnd

