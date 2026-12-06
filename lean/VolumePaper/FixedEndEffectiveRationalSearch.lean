import VolumePaper.FixedEndEffectiveAlgorithm
import Mathlib.Logic.Equiv.Nat

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model

/-- Test for an adjacent signed grid interval containing a target. -/
def rationalGridTest (q : ℕ) (cut : ℚ→Bool) (i : ℕ) : Bool :=
  let z := Equiv.intEquivNat.symm i
  !(cut ((z:ℚ)/q)) && cut (((z:ℚ)+1)/q)

theorem grid_contains_target {q : ℕ} (hq : 0<q) (x : ℝ)
    (cut : ℚ→Bool) (correct : ∀ t,cut t=true ↔ x<(t:ℝ)) :
    ∃ i,rationalGridTest q cut i=true := by
  let z : ℤ := ⌊x*q⌋
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have below : (z:ℝ)/q≤x := (div_le_iff₀ qp).mpr (Int.floor_le _)
  have above : x<((z:ℝ)+1)/q := (lt_div_iff₀ qp).mpr (Int.lt_floor_add_one _)
  have c1 : ¬cut ((z:ℚ)/q)=true := fun h => below.not_gt (by simpa using (correct _).mp h)
  have c2 : cut (((z:ℚ)+1)/q)=true := (correct _).mpr (by simpa using above)
  exact ⟨Equiv.intEquivNat z,by simp [rationalGridTest,c1,c2]⟩

def rationalFromCertifiedGrid (q : ℕ) (cut : ℚ→Bool) (hit : ∃ i,rationalGridTest q cut i=true) : ℚ :=
  (Equiv.intEquivNat.symm (firstAcceptedDimension (rationalGridTest q cut) hit) : ℤ)/(q:ℚ)

/-- The returned rational is built by an executable integer-grid search.
The target real appears only in the correctness and termination proof. -/
def rationalFromCuts {q : ℕ} (hq : 0<q) {x : ℝ} (cut : ℚ→Bool)
    (correct : ∀ t,cut t=true ↔ x<(t:ℝ)) : ℚ :=
  rationalFromCertifiedGrid q cut (grid_contains_target hq x cut correct)

theorem rational_from_cuts_spec {q : ℕ} (hq : 0<q) {x : ℝ} (cut : ℚ→Bool)
    (correct : ∀ t,cut t=true ↔ x<(t:ℝ)) :
    |x-(rationalFromCuts hq cut correct:ℝ)|<1/(q:ℝ) := by
  let h := grid_contains_target hq x cut correct
  let i := firstAcceptedDimension (rationalGridTest q cut) h
  let z := Equiv.intEquivNat.symm i
  have g : rationalGridTest q cut i=true := first_accepted_dimension_spec _ _
  change (!(cut ((z:ℚ)/q)) && cut (((z:ℚ)+1)/q))=true at g
  have sg := Bool.and_eq_true_iff.mp g
  have l : ¬x<((z:ℚ)/q:ℚ) := fun a => by simpa [(correct _).mpr a] using sg.1
  have b : x<(((z:ℚ)+1)/q:ℚ) := (correct _).mp sg.2
  change |x-((z:ℚ)/q:ℚ)|<1/(q:ℝ)
  push_cast at l b ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt l))]
  rw [add_div] at b
  linarith only [b]

/-- The strict upper cut of a finite minimum is a finite disjunction. -/
theorem finite_prefix_cut {k n : ℕ} (F : ℕ→ℝ) (nn : ∀ j,k<j → 0≤F j) (c : ℝ) :
    finitePrefix k n F<c ↔ 1<c ∨ ∃ j : Fin n,k<j.val ∧ F j.val<c := by
  let P := insert (1:ℝ) (F '' (Set.Ioo k n))
  have ne : P.Nonempty := ⟨1,Set.mem_insert _ _⟩
  have bd : BddBelow P := by
    refine ⟨0,?_⟩
    rintro y (rfl|⟨j,hj,rfl⟩)
    · exact zero_le_one
    · exact nn j hj.1
  change sInf P<c ↔ _
  constructor
  · intro lt
    obtain ⟨y,mem,yc⟩ := exists_lt_of_csInf_lt ne lt
    rcases mem with e|⟨j,hj,rfl⟩
    · exact Or.inl (by simpa [e] using yc)
    · exact Or.inr ⟨⟨j,hj.2⟩,hj.1,yc⟩
  · rintro (lt|⟨j,kj,lt⟩)
    · exact (csInf_le bd (show (1:ℝ)∈P from Set.mem_insert _ _)).trans_lt lt
    · exact (csInf_le bd (show F j.val∈P from Set.mem_insert_of_mem _ ⟨j,⟨kj,j.isLt⟩,rfl⟩)).trans_lt lt

def prefixCutDecision (k n : ℕ) (query : ℕ→ℚ→Bool) (t : ℚ) : Bool :=
  decide ((1:ℚ)<t ∨ ∃ j : Fin n,k<j.val ∧ query j.val t=true)

theorem prefix_cut_decision_spec {k n : ℕ} (F : ℕ→ℝ) (nn : ∀ j,k<j → 0≤F j)
    (query : ℕ→ℚ→Bool) (correct : ∀ j,k<j → ∀ t,query j t=true ↔ F j<(t:ℝ)) (t : ℚ) :
    prefixCutDecision k n query t=true ↔ finitePrefix k n F<(t:ℝ) := by
  rw [prefixCutDecision,decide_eq_true_eq,finite_prefix_cut _ nn]
  constructor
  · rintro (lt|⟨j,kj,yes⟩)
    · exact Or.inl (by exact_mod_cast lt)
    · exact Or.inr ⟨j,kj,(correct j kj _).mp yes⟩
  · rintro (lt|⟨j,kj,yes⟩)
    · exact Or.inl (by exact_mod_cast lt)
    · exact Or.inr ⟨j,kj,(correct j kj _).mpr yes⟩

end VolumePaper.FixedEnd

