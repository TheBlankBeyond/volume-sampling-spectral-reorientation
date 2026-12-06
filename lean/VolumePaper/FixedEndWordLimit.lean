import VolumePaper.FixedEndPhysicalLaw
import VolumePaper.FixedEndEvent

namespace VolumePaper.FixedEnd
open Matrix Finset Set Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Arbitrary fixed r,k. A nonsingular word strictly below a design threshold
for each finite isotropic law yields, eventually, a physical word below that
threshold with simultaneously small noise on all distinct pairs of positions.
Neither the row count nor the individual row masses are fixed. -/
theorem limiting_quiet_design_word {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {r k : ℕ} (V : Ω → Fin r → ℝ) (hv : Continuous V)
    (n : ℕ → ℕ) (p : ∀ i, Fin (n i) → ℝ) (Z : ∀ i, Fin (n i) → Ω)
    (hiso : ∀ i, Isotropic (p i) (V ∘ Z i))
    (g : ∀ i, Fin (n i) → Fin (n i) → ℝ) (hg : ∀ i a b, 0≤g i a b)
    (hg0 : Tendsto (fun i => ∑ a, ∑ b, p i a*p i b*g i a b) atTop (𝓝 0))
    (D : Square r) (Dn : ℕ → Square r) (hd : Tendsto Dn atTop (𝓝 D))
    (s C η : ℝ) (hη : 0<η)
    (hdesign : ∀ (m : ℕ) (w : Fin m → ℝ) (W : RMat m r), Isotropic w W →
      ∃ f : Fin k → Fin m, let X := W.submatrix f id
        (D+s • (Xᵀ*X)).det≠0 ∧ (D+s • (Xᵀ*X))⁻¹.trace<C) :
    ∀ᶠ i in atTop, ∃ f : Fin k → Fin (n i), (∀ a b, a≠b → g i (f a) (f b)<η) ∧
      let X : RMat k r := fun j => V (Z i (f j))
      (Dn i+s • (Xᵀ*X))⁻¹.trace<C := by
  by_contra hbad
  obtain ⟨σ,hσ,hfail⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hbad)
  obtain ⟨φ,hφ,m,w,a,hi,anchor⟩ := physical_isotropic_anchor V hv
    (n ∘ σ) (fun i => p (σ i)) (fun i => Z (σ i)) (fun i => hiso (σ i))
  obtain ⟨f,hinv,hscore⟩ := hdesign m w (V ∘ a) hi
  let y := fun j => a (f j)
  let X : (Fin k → Ω) → RMat k r := fun z j => V (z j)
  let B := fun z : Square r × (Fin k → Ω) => z.1+s • ((X z.2)ᵀ*(X z.2))
  let cost := fun z : Square r × (Fin k → Ω) => (B z)⁻¹.trace
  have hcX : Continuous X := by unfold X; fun_prop
  have hcB : Continuous B := by unfold B; fun_prop
  have hn : (B (D,y)).det ≠ 0 := hinv
  have hc : ContinuousAt cost (D,y) := by
    unfold cost
    apply continuous_id.matrix_trace.continuousAt.comp
    apply ContinuousAt.comp (g := fun M : Square r => M⁻¹) _ hcB.continuousAt
    apply continuousAt_matrix_inv
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hn
  have hnb : {z | cost z<C} ∈ 𝓝 (D,y) :=
    hc.tendsto.eventually_lt_const (show cost (D,y)<C from hscore)
  obtain ⟨U,hU,W,hW,hsub⟩ := mem_nhds_prod_iff.mp hnb
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hW
  let G := fun j => Metric.ball (y j) e
  let P := univ.filter (fun z : Fin k × Fin k => z.1≠z.2)
  obtain ⟨c,hcpos,hmass⟩ := anchor k f G (fun _ => Metric.isOpen_ball) (fun _ => Metric.mem_ball_self he)
  let τ := σ ∘ φ
  have hτ : Tendsto τ atTop atTop := hσ.tendsto_atTop.comp hφ.tendsto_atTop
  have low : ∀ᶠ i in atTop, (P.card:ℝ)*(∑ a, ∑ b, p (τ i) a * p (τ i) b * g (τ i) a b) < c*η := by
    apply (show Tendsto (fun i => (P.card:ℝ)*(∑ a, ∑ b,
      p (τ i) a*p (τ i) b*g (τ i) a b)) atTop (𝓝 0) from
      by simpa using (tendsto_const_nhds (x := (P.card:ℝ))).mul (hg0.comp hτ)).eventually_lt_const
    exact mul_pos hcpos hη
  obtain ⟨i,hiD,hiM,hiL⟩ := (((hd.comp hτ).eventually hU).and (hmass.and low)).exists
  let E := wordRectangle (Z (τ i)) G
  have hprob : (P.card:ℝ)*(∑ a, ∑ b, p (τ i) a*p (τ i) b*g (τ i) a b) <
      (∑ f ∈ E, ∏ l, p (τ i) (f l))*η :=
    hiL.trans_le (mul_le_mul_of_nonneg_right hiM hη.le)
  obtain ⟨t,ht,hnoise⟩ := select_word_in_event (p (τ i)) (fun j => ((hiso _).positive j).le)
    (hiso _).mass (g (τ i)) (hg _) E P (fun z hz => (mem_filter.mp hz).2) η hprob
  apply hfail (φ i)
  refine ⟨t,fun j l h => hnoise (j,l) (mem_filter.mpr ⟨Finset.mem_univ _,h⟩),?_⟩
  apply hsub (show (Dn (τ i), fun j => Z (τ i) (t j))∈U ×ˢ W from ⟨hiD,hball ?_⟩)
  exact (dist_pi_lt_iff he).mpr (mem_filter.mp ht).2

end
end VolumePaper.FixedEnd
