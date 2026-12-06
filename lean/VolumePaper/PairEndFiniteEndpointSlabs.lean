import VolumePaper.PairEndFiniteEndpointCover
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace VolumePaper.PairEnd.FiniteEndpoint

def inside (b : Box) (A J : ℝ) : Prop :=
  (b.a0:ℝ)≤A ∧ A≤b.a1 ∧ (b.j0:ℝ)≤J ∧ J≤b.j1

theorem clip_contains {m : ℕ} (hm : 3≤m) {B : Box} {A J : ℝ} (box : inside B A J)
    (sum : A+J≤1) (ord : J≤A) (cap : 1-A≤((m:ℝ)-1)*J) :
    inside (clip m B) A J := by
  have pos : 0<(m:ℝ)-1 := by
    have t : (3:ℝ)≤m := by exact_mod_cast hm
    linarith
  have lower : (1-(B.a1:ℝ))/((m:ℝ)-1)≤J :=
    (div_le_iff₀ pos).mpr (by nlinarith only [box.2.1,cap])
  dsimp [inside,clip]
  push_cast
  exact ⟨box.1,box.2.1,max_le box.2.2.1 lower,
    le_min (le_min box.2.2.2 (ord.trans box.2.1)) (by linarith only [sum,box.1])⟩

theorem checked_endpoint_leaf {m : ℕ} (hm : 3≤m) (R : ℚ)
    (tree : Tree) (B : Box) (ok : check m R tree B=true)
    {A J : ℝ} (box : inside B A J) (sum : A+J≤1) (ord : J≤A)
    (cap : 1-A≤((m:ℝ)-1)*J) :
    ∃b k,inside b A J ∧ pass m R b k=true := by
  induction tree generalizing B with
  | empty =>
    have h := clip_contains hm box sum ord cap
    obtain e|e := of_decide_eq_true ok
    · have bad : ((clip m B).j1:ℝ)<(clip m B).j0 := by exact_mod_cast e
      linarith only [bad,h.2.2.1,h.2.2.2]
    · have bad : ((clip m B).a1:ℝ)<(clip m B).a0 := by exact_mod_cast e
      linarith only [bad,h.1,h.2.1]
  | leaf k => exact ⟨clip m B,k,clip_contains hm box sum ord cap,ok⟩
  | splitA mid l r il ir =>
    obtain ⟨pl,pr⟩ := Bool.and_eq_true_iff.mp ok
    have h := clip_contains hm box sum ord cap
    rcases le_total A (mid:ℝ) with hl|hr
    · exact il _ pl ⟨h.1,hl,h.2.2⟩
    · exact ir _ pr ⟨hr,h.2⟩
  | splitJ mid l r il ir =>
    obtain ⟨pl,pr⟩ := Bool.and_eq_true_iff.mp ok
    have h := clip_contains hm box sum ord cap
    rcases le_total J (mid:ℝ) with hl|hr
    · exact il _ pl ⟨h.1,h.2.1,h.2.2.1,hl⟩
    · exact ir _ pr ⟨h.1,h.2.1,hr,h.2.2.2⟩

end VolumePaper.PairEnd.FiniteEndpoint
