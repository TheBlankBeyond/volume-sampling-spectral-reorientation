import VolumePaper.MultiEndReplication

namespace VolumePaper.MultiEnd
open Finset
noncomputable section

def admissibleReplications (X : ℝ) : Finset ℕ :=
  (range ⌈X⌉₊).filter (fun h => 1≤h)

theorem mem_admissible_replications (X : ℝ) (h : ℕ) :
    h∈admissibleReplications X ↔ 1≤h ∧ (h:ℝ)<X := by
  rw [admissibleReplications,mem_filter,mem_range,Nat.lt_ceil,and_comm]

/-- The finite integer maximum in equation (M4), with the exact strict
cutoff on admissible replication counts. -/
def finiteAspectCoefficient (X : ℝ) : ℝ :=
  X/(X-1)*sSup (aspectCoefficient ∘ (fun h : ℕ => X/(h:ℝ)) '' (admissibleReplications X : Set ℕ))

theorem finite_aspect_coefficient_attained {X : ℝ} (hx : 2≤X) :
    ∃ h : ℕ,1≤h ∧ (h:ℝ)<X ∧
      finiteAspectCoefficient X = X/(X-1)*aspectCoefficient (X/h) ∧
      ∀ j : ℕ,1≤j → (j:ℝ)<X → X/(X-1)*aspectCoefficient (X/j)≤finiteAspectCoefficient X := by
  let H := admissibleReplications X
  let q (h : ℕ) := aspectCoefficient (X/(h:ℝ))
  have one : 1∈H := (mem_admissible_replications X 1).mpr
    ⟨le_rfl,by norm_num; linarith only [hx]⟩
  obtain ⟨h,hh,greatest⟩ := Finset.exists_max_image H q ⟨1,one⟩
  have ok := (mem_admissible_replications X h).mp hh
  have image : Set.Finite (q '' (H:Set ℕ)) := H.finite_toSet.image _
  have mem : q h∈q '' (H:Set ℕ) := ⟨h,hh,rfl⟩
  have sup : sSup (q '' (H:Set ℕ))=q h := by
    apply le_antisymm _ (le_csSup image.bddAbove mem)
    apply csSup_le ⟨q h,mem⟩
    rintro _ ⟨j,hj,rfl⟩
    exact greatest j hj
  have fix : finiteAspectCoefficient X=X/(X-1)*q h := by
    change X/(X-1)*sSup (q '' (H:Set ℕ))=X/(X-1)*q h
    rw [sup]
  refine ⟨h,ok.1,ok.2,fix,?_⟩
  intro j j1 jX
  rw [fix]
  exact mul_le_mul_of_nonneg_left (greatest j ((mem_admissible_replications X _).mpr ⟨j1,jX⟩))
    (div_nonneg (by linarith only [hx]) (by linarith only [hx]))

theorem finite_aspect_coefficient_lower {X L : ℝ} (hx : 2≤X)
    (comparison : ∀ h : ℕ,1≤h → (h:ℝ)<X → X/(X-1)*aspectCoefficient (X/h)≤L) :
    finiteAspectCoefficient X≤L := by
  obtain ⟨h,h1,hX,eq,_⟩ := finite_aspect_coefficient_attained hx
  exact eq.trans_le (comparison h h1 hX)

theorem finite_aspect_coefficient_improvement {X : ℝ} (hx : 2≤X) :
    universalCoefficient<finiteAspectCoefficient X := by
  obtain ⟨h,h1,hX,low⟩ := finite_aspect_strictly_improves hx
  obtain ⟨_,_,_,_,up⟩ := finite_aspect_coefficient_attained hx
  exact low.trans_le (up h h1 hX)

theorem finite_aspect_coefficient_balance :
    finiteAspectCoefficient 2=3*Real.sqrt 3/(8*Real.sqrt (2*Real.log 2)) := by
  obtain ⟨h,h1,hX,eq,_⟩ := finite_aspect_coefficient_attained (le_rfl : (2:ℝ)≤2)
  have h2 : h<2 := by exact_mod_cast hX
  have h' : h=1 := by omega
  rw [eq,h']
  norm_num only [Nat.cast_one,div_one,show (2:ℝ)-1=1 by norm_num]
  exact balanced_coefficient

#print axioms finite_aspect_coefficient_attained
#print axioms finite_aspect_coefficient_lower
#print axioms finite_aspect_coefficient_improvement
#print axioms finite_aspect_coefficient_balance
end
end VolumePaper.MultiEnd
