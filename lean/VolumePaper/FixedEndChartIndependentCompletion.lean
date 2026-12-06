import VolumePaper.FixedEndChartFeasible
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

/-- A basis of the active selected-column span extends to k independent
physical columns. Thus replacing a rank-deficient selection preserves
every former interpolation on the active spectral rows. -/
theorem chart_active_span_completion {p n k : ℕ} (v : Fin n→Fin p→ℝ)
    (full : k≤Module.finrank ℝ (Submodule.span ℝ (Set.range v)))
    (I : Finset (Fin n)) (hI : I.card≤k) :
    ∃ J : Finset (Fin n),J.card=k ∧ LinearIndepOn ℝ v (↑J : Set (Fin n)) ∧
      Submodule.span ℝ (v '' (↑I : Set (Fin n)))≤Submodule.span ℝ (v '' (↑J : Set (Fin n))) := by
  classical
  obtain ⟨A,As,_,Aspan,Aind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ v) (Set.empty_subset (↑I : Set (Fin n)))
  obtain ⟨S,_,AS,Sspan,Sind⟩ := exists_linearIndepOn_extension Aind (Set.subset_univ (s:=A))
  let Af := A.toFinset
  let Sf := S.toFinset
  have av : (↑Af : Set (Fin n))=A := Set.coe_toFinset A
  have sv : (↑Sf : Set (Fin n))=S := Set.coe_toFinset S
  have ASl : Af⊆Sf := by
    intro j hj
    exact Set.mem_toFinset.mpr (AS (Set.mem_toFinset.mp hj))
  have AIl : Af⊆I := by
    intro j hj
    exact As (Set.mem_toFinset.mp hj)
  have sc : k≤Sf.card := by
    have eS : Submodule.span ℝ (v '' S)=Submodule.span ℝ (Set.range v) := by
      apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      apply Submodule.span_le.mpr
      simpa only [Set.image_univ] using Sspan
    rw [←eS] at full
    have e : Set.range (fun i : Sf => v i.val)=v '' S := by
      ext w
      rw [←sv]
      constructor
      · rintro ⟨i,rfl⟩; exact ⟨i,i.property,rfl⟩
      · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
    have si : LinearIndependent ℝ (fun i : Sf => v i.val) := by
      change LinearIndepOn ℝ v (↑Sf : Set (Fin n))
      rw [sv]
      exact Sind
    rw [←e,finrank_span_eq_card si] at full
    simpa using full
  have Acard : Af.card≤k := (card_le_card AIl).trans hI
  have d : k-Af.card≤(Sf\Af).card := by
    rw [card_sdiff_of_subset ASl]
    omega
  obtain ⟨T,Tsub,Tcard⟩ := exists_subset_card_eq d
  let J := Af∪T
  have dis : Disjoint Af T := disjoint_left.mpr (fun j h₁ h₂ => (mem_sdiff.mp (Tsub h₂)).2 h₁)
  have jsub : J⊆Sf := union_subset ASl ((subset_sdiff.mp Tsub).1)
  have jAv : A⊆(↑J : Set (Fin n)) := by
    rw [←av]
    exact subset_union_left
  refine ⟨J,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,Tcard]
    omega
  · apply Sind.mono
    rw [←sv]
    exact jsub
  · apply le_trans (Submodule.span_le.mpr Aspan)
    exact Submodule.span_mono (Set.image_mono jAv)

#print axioms chart_active_span_completion

end
end VolumePaper.FixedEnd
