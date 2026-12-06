import VolumePaper.FixedEndWordLimit
import VolumePaper.FixedEndDraws

namespace VolumePaper.FixedEnd
open Matrix Finset Set Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Compact isotropic anchoring for a continuous word score. A pairwise
bad event of vanishing two-draw probability can be excluded simultaneously. -/
theorem limiting_continuous_word {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {r k : ℕ} (V : Ω → Fin r → ℝ) (hv : Continuous V)
    (n : ℕ → ℕ) (p : ∀ i, Fin (n i) → ℝ) (Z : ∀ i, Fin (n i) → Ω)
    (hiso : ∀ i, Isotropic (p i) (V ∘ Z i))
    (g : ∀ i, Fin (n i) → Fin (n i) → ℝ) (hg : ∀ i a b, 0≤g i a b)
    (hg0 : Tendsto (fun i => ∑ a, ∑ b, p i a*p i b*g i a b) atTop (𝓝 0))
    (F : RMat k r → ℝ) (hF : Continuous F) (C : ℝ)
    (hdesign : ∀ (m : ℕ) (w : Fin m → ℝ) (W : RMat m r), Isotropic w W →
      ∃ f : Fin k → Fin m, F (W.submatrix f id)<C) :
    ∀ᶠ i in atTop, ∃ f : Fin k → Fin (n i), (∀ a b, a≠b → g i (f a) (f b)<1) ∧
      F (fun j => V (Z i (f j)))<C := by
  by_contra hbad
  obtain ⟨σ,hσ,hfail⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp hbad)
  obtain ⟨φ,hφ,m,w,a,hi,anchor⟩ := physical_isotropic_anchor V hv
    (n ∘ σ) (fun i => p (σ i)) (fun i => Z (σ i)) (fun i => hiso (σ i))
  obtain ⟨f,hscore⟩ := hdesign m w (V ∘ a) hi
  let y := fun j => a (f j)
  let X : (Fin k → Ω) → RMat k r := fun z j => V (z j)
  have hcX : Continuous X := by unfold X; fun_prop
  have hc : Continuous (F ∘ X) := hF.comp hcX
  have hnb : {z | F (X z)<C} ∈ 𝓝 y :=
    hc.continuousAt.tendsto.eventually_lt_const (show (F ∘ X) y<C from hscore)
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hnb
  let G := fun j => Metric.ball (y j) e
  let P := univ.filter (fun z : Fin k × Fin k => z.1≠z.2)
  obtain ⟨c,hcpos,hmass⟩ := anchor k f G (fun _ => Metric.isOpen_ball) (fun _ => Metric.mem_ball_self he)
  let τ := σ ∘ φ
  have hτ : Tendsto τ atTop atTop := hσ.tendsto_atTop.comp hφ.tendsto_atTop
  have low : ∀ᶠ i in atTop, (P.card:ℝ)*(∑ a, ∑ b, p (τ i) a * p (τ i) b * g (τ i) a b) < c*1 := by
    apply (show Tendsto (fun i => (P.card:ℝ)*(∑ a, ∑ b,
      p (τ i) a*p (τ i) b*g (τ i) a b)) atTop (𝓝 0) from
      by simpa using (tendsto_const_nhds (x := (P.card:ℝ))).mul (hg0.comp hτ)).eventually_lt_const
    exact by simpa using hcpos
  obtain ⟨i,hiM,hiL⟩ := (hmass.and low).exists
  let E := wordRectangle (Z (τ i)) G
  have hprob : (P.card:ℝ)*(∑ a, ∑ b, p (τ i) a*p (τ i) b*g (τ i) a b) <
      (∑ f ∈ E, ∏ l, p (τ i) (f l))*1 :=
    hiL.trans_le (mul_le_mul_of_nonneg_right hiM (by norm_num : (0:ℝ)≤1))
  obtain ⟨t,ht,hnoise⟩ := select_word_in_event (p (τ i)) (fun j => ((hiso _).positive j).le)
    (hiso _).mass (g (τ i)) (hg _) E P (fun z hz => (mem_filter.mp hz).2) 1 hprob
  apply hfail (φ i)
  refine ⟨t,fun j l h => hnoise (j,l) (mem_filter.mpr ⟨Finset.mem_univ _,h⟩),?_⟩
  apply hball
  exact (dist_pi_lt_iff he).mpr (mem_filter.mp ht).2

end
end VolumePaper.FixedEnd

