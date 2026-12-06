import VolumePaper.FixedEndInverseGame
import VolumePaper.PairEndCounts
import VolumePaper.FixedEndSelectedDesign

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Every strict lower threshold for the repeated finite-law inverse game
is exceeded by all distinct selections of a single physical Parseval frame
in each sufficiently large dimension. -/
theorem inverse_virtual_lower {r k : ℕ} (n : ℕ → ℕ) (hgrows : Tendsto n atTop atTop)
    (s : ℝ) (hs : 0<s) (B : Square r) (C : ℝ) (hC : C< inverseGame k s B) :
    ∀ᶠ i in atTop, ∃ U : RMat (n i) r,Parseval U ∧ ∀ e : Fin k ↪ Fin (n i),
      C< inverseRidge s B ((Real.sqrt (n i:ℝ) • U).submatrix e id) := by
  have strict := EReal.coe_lt_coe_iff.mpr hC
  rw [inverse_game_real s hs] at strict
  obtain ⟨z,⟨m,p,W,_,iso,rfl⟩,hz⟩ := lt_sSup_iff.mp strict
  have hword (f : Fin k → Fin m) : C< inverseRidge s B (W.submatrix f id) :=
    EReal.coe_lt_coe_iff.mp (hz.trans_le (iInf_le _ f))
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
  have scores : ∀ᶠ i in atTop,∀ f : Fin k → Fin m,C< inverseRidge s B ((V i).submatrix f id) := by
    rw [Filter.eventually_all]
    intro f
    exact ((inverse_ridge_continuous s hs B).continuousAt.tendsto.comp (varying f)).eventually_const_lt (hword f)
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

