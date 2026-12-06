import VolumePaper.PairEndDirectCover
import Mathlib.Tactic.Tauto

namespace VolumePaper.PairEnd.DirectCover

structure Point where
  b : ℝ
  h : ℝ
  a : ℝ
  j : ℝ

def encl (l u : ℤ) (x : ℝ) := (l:ℝ)≤(S:ℝ)*x ∧ (S:ℝ)*x≤(u:ℝ)
def inside (B : Box) (x : Point) := encl B.b0 B.b1 x.b ∧ encl B.h0 B.h1 x.h ∧
  encl B.a0 B.a1 x.a ∧ encl B.j0 B.j1 x.j
def feasible (x : Point) := x.a≤x.b ∧ x.j≤x.a ∧ x.a+x.j≤1

theorem clip_contains {B : Box} {x : Point} (H : inside B x) (hf : feasible x) : inside (clip B) x := by
  obtain ⟨hb,hh,ha,hj⟩ := H
  obtain ⟨h₁,h₂,h₃⟩ := hf
  refine ⟨hb,hh,⟨ha.1,?_⟩,⟨hj.1,?_⟩⟩
  all_goals
    simp only [clip,Int.cast_min,Int.cast_sub,le_min_iff]
    dsimp only [encl] at hb hh ha hj
    norm_num [S] at *
    repeat' apply And.intro
    all_goals linarith [hb.1,hb.2,hh.1,hh.2,ha.1,ha.2,hj.1,hj.2]

theorem child_contains (B : Box) (axis : Axis) (x : Point) (H : inside B x) :
    inside (child B axis true) x ∨ inside (child B axis false) x := by
  obtain ⟨hb,hh,ha,hj⟩ := H
  cases axis <;> simp only [child,inside,encl] at *
  all_goals first
    | rcases le_total ((S:ℝ)*x.b) (↑((B.b0+B.b1)/2):ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*x.h) (↑((B.h0+B.h1)/2):ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*x.a) (↑((B.a0+B.a1)/2):ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*x.j) (↑((B.j0+B.j1)/2):ℝ) with h|h <;> tauto

theorem checked_slab (tree : Tree) (B : Box) (x : Point) (hc : check tree B=true)
    (H : inside B x) (hf : feasible x) :
    ∃b mark,inside b x ∧ mark≠.empty ∧ pass b mark=true := by
  induction tree generalizing B with
  | leaf mark =>
    have hi := clip_contains H hf
    refine ⟨clip B,mark,hi,?_,hc⟩
    rintro rfl
    change decide ((clip B).a1<(clip B).a0 ∨ (clip B).j1<(clip B).j0)=true at hc
    obtain ha|hj := of_decide_eq_true hc
    · exact (not_lt_of_ge (show (clip B).a0≤(clip B).a1 by exact_mod_cast hi.2.2.1.1.trans hi.2.2.1.2)) ha
    · exact (not_lt_of_ge (show (clip B).j0≤(clip B).j1 by exact_mod_cast hi.2.2.2.1.trans hi.2.2.2.2)) hj
  | branch ax L R hl hr =>
    have HA := Bool.and_eq_true_iff.mp hc
    obtain h|h := child_contains (clip B) ax x (clip_contains H hf)
    · exact hl _ HA.1 h
    · exact hr _ HA.2 h

end VolumePaper.PairEnd.DirectCover
