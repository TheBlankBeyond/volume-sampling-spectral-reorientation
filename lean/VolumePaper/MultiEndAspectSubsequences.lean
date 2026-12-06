import VolumePaper.MultiEndFiniteAspectCoefficient
import VolumePaper.MultiEndWeighted
import Mathlib.Topology.Instances.EReal.Lemmas

namespace VolumePaper.MultiEnd
open Filter
open scoped Topology

/-- Every eventually legal aspect sequence has a finite limiting or
diverging subsequence. It suffices to study the two actual regimes. -/
theorem aspect_subsequence (X : ℕ→ℝ) (lo : ∀ᶠ i in atTop,2≤X i) :
    ∃ u : ℕ→ℕ,StrictMono u ∧
      (Tendsto (X ∘ u) atTop atTop ∨
        ∃ a : ℝ,2≤a ∧ Tendsto (X ∘ u) atTop (𝓝 a)) := by
  let E : ℕ→EReal := fun i=>(X i:EReal)
  obtain ⟨a,u,mono,t⟩ := CompactSpace.tendsto_subseq E
  have hi : ((2:ℝ):EReal)≤a := ge_of_tendsto t
    ((mono.tendsto_atTop.eventually lo).mono (fun i h => by
      exact EReal.coe_le_coe_iff.mpr h))
  refine ⟨u,mono,?_⟩
  cases a using EReal.rec with
  | bot => exact (not_le_of_gt (EReal.bot_lt_coe (2:ℝ)) hi).elim
  | top => exact Or.inl (EReal.tendsto_coe_nhds_top_iff.mp t)
  | coe a =>
    exact Or.inr ⟨a,EReal.coe_le_coe_iff.mp hi,EReal.tendsto_coe.mp t⟩

/-- Two physical orientations of the asymptotic regime, with no
assumption that either has eventual dominance in the original sequence. -/
theorem liminf_aspect_assembly (R X : ℕ→ℝ) (side : ℕ→Prop)
    (lo : ∀ᶠ i in atTop,0≤R i) (boundedAbove : IsBoundedUnder (·≤·) atTop R)
    (aspect : ∀ᶠ i in atTop,2≤X i) {c : ℝ}
    (finite : ∀ u : ℕ→ℕ,StrictMono u →
      ((∀i,side (u i)) ∨ (∀i,¬side (u i))) →
      ∀ a : ℝ,2≤a → Tendsto (X ∘ u) atTop (𝓝 a) → c≤liminf (R ∘ u) atTop)
    (infinite : ∀ u : ℕ→ℕ,StrictMono u →
      ((∀i,side (u i)) ∨ (∀i,¬side (u i))) →
      Tendsto (X ∘ u) atTop atTop → c≤liminf (R ∘ u) atTop) :
    c≤liminf R atTop := by
  classical
  by_contra! bad
  obtain ⟨q,lq,qc⟩ := exists_between bad
  have frequent : ∃ᶠ i in atTop,R i<q :=
    frequently_lt_of_liminf_lt boundedAbove.isCoboundedUnder_ge lq
  have separate : ∃ᶠ i in atTop,(R i<q ∧ side i)∨(R i<q ∧ ¬side i) :=
    frequent.mono (fun i hi=>if h : side i then Or.inl ⟨hi,h⟩ else Or.inr ⟨hi,h⟩)
  have choose_side :
      ∃u : ℕ→ℕ,StrictMono u ∧ (∀i,R (u i)<q) ∧
        ((∀i,side (u i)) ∨ (∀i,¬side (u i))) := by
    rcases frequently_or_distrib.mp separate with h|h
    · obtain ⟨u,mon,s⟩ := extraction_of_frequently_atTop h
      exact ⟨u,mon,fun i=>(s i).1,Or.inl (fun i=>(s i).2)⟩
    · obtain ⟨u,mon,s⟩ := extraction_of_frequently_atTop h
      exact ⟨u,mon,fun i=>(s i).1,Or.inr (fun i=>(s i).2)⟩
  obtain ⟨u,mon,bounded,P⟩ := choose_side
  obtain ⟨v,mv,qv⟩ := aspect_subsequence (X ∘ u) (mon.tendsto_atTop.eventually aspect)
  let w := u ∘ v
  have mw : StrictMono w := mon.comp mv
  have Pw : (∀i,side (w i)) ∨ (∀i,¬side (w i)) :=
    P.elim (fun h=>Or.inl (fun i=>h (v i))) (fun h=>Or.inr (fun i=>h (v i)))
  have lower : c≤liminf (R ∘ w) atTop := by
    rcases qv with t|⟨a,a2,t⟩
    · exact infinite w mw Pw t
    · exact finite w mw Pw a a2 t
  have up := liminf_le_of_frequently_le
    (Eventually.of_forall (fun i=>(bounded (v i)).le)).frequently
    ⟨0,eventually_map.mpr (mw.tendsto_atTop.eventually lo)⟩
  exact (not_le_of_gt qc) (lower.trans up)

#print axioms aspect_subsequence
#print axioms liminf_aspect_assembly
end VolumePaper.MultiEnd
