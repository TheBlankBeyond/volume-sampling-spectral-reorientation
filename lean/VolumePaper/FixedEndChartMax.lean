import VolumePaper.FixedEndChartFit

namespace VolumePaper.FixedEnd
open Set Filter
open scoped Topology

/-- Continuity after maximizing over a compact orientation space. The
upper estimate is joint, and the lower estimate only freezes one maximizing
orientation, as needed for the singular chart. -/
theorem chart_compact_maximum_continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] [Nonempty Y] (F : X×Y → ℝ) (up : UpperSemicontinuous F)
    (low : ∀ y,LowerSemicontinuous (fun x => F (x,y))) :
    (∀ x,∃ y, sSup (Set.range (fun z => F (x,z)))=F (x,y)) ∧
    Continuous (fun x => sSup (Set.range (fun y => F (x,y)))) := by
  let opt (x : X) := sSup (Set.range (fun y => F (x,y)))
  have attained (x) : ∃ y : Y, opt x=F (x,y) ∧ ∀ z, F (x,z)≤opt x := by
    have semic : UpperSemicontinuous (fun y => F (x,y)) := up.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y,_,hy⟩ := (semic.upperSemicontinuousOn Set.univ).exists_isMaxOn Set.univ_nonempty isCompact_univ
    have maximum : ∀ z, F (x,z)≤F (x,y) := fun z => hy (Set.mem_univ z)
    have e : opt x=F (x,y) := by
      apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
      · exact ⟨_,y,rfl⟩
      · rintro _ ⟨z,rfl⟩
        exact maximum z
      · exact fun t ht => ⟨_,⟨y,rfl⟩,ht⟩
    exact ⟨y,e,fun z => (maximum z).trans_eq e.symm⟩
  refine ⟨fun x => ⟨_,(attained x).choose_spec.1⟩,?_⟩
  apply continuous_iff_lower_upperSemicontinuous.mpr
  constructor
  · intro x b hb
    obtain ⟨y,eq,_⟩ := attained x
    have q : b<F (x,y) := eq ▸ (show b<opt x from hb)
    have g := low y x b q
    exact g.mono (fun z h => h.trans_le ((attained z).choose_spec.2 y))
  · intro x b hb
    let s := F ⁻¹' Iio b
    have sub : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ s := by
      rintro ⟨x',y⟩ ⟨p,_⟩
      have e : x'=x := p
      subst x'
      exact ((attained x).choose_spec.2 y).trans_lt hb
    obtain ⟨U,V,op,_,u,v,inside⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
      (up.isOpen_preimage b) sub
    filter_upwards [op.mem_nhds (u (Set.mem_singleton x))] with w hw
    obtain ⟨z,eq,_⟩ := attained w
    change opt w<b
    rw [eq]
    exact inside ⟨hw,v (Set.mem_univ z)⟩

#print axioms chart_compact_maximum_continuous

end VolumePaper.FixedEnd
