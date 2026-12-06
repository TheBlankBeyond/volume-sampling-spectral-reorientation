import VolumePaper.PairEndDirectMenuCheck

namespace VolumePaper.PairEnd.DirectCover

def boxDomain (B : Box) : Prop := 100000000≤B.b0 ∧ B.b1≤54*S ∧
  0≤B.h0 ∧ B.h1≤S ∧ 0≤B.a0 ∧ B.a1≤S ∧ 0≤B.j0 ∧ B.j1≤S

def boxClipped (B : Box) : Prop :=
  B.a1≤B.b1 ∧ B.a1+B.j0≤S ∧ B.j1≤B.a1 ∧ B.j1+B.a0≤S

theorem clip_domain {B : Box} (d : boxDomain B) : boxDomain (clip B) ∧ boxClipped (clip B) := by
  dsimp [boxDomain,boxClipped,clip] at *
  omega

theorem child_domain {B : Box} (ds : boxDomain B) (ax : Axis) (side : Bool)
    {x : Point} (h : inside B x) : boxDomain (child B ax side) := by
  obtain ⟨b,h,a,j⟩ := h
  have b' : B.b0≤B.b1 := by exact_mod_cast b.1.trans b.2
  have h' : B.h0≤B.h1 := by exact_mod_cast h.1.trans h.2
  have a' : B.a0≤B.a1 := by exact_mod_cast a.1.trans a.2
  have j' : B.j0≤B.j1 := by exact_mod_cast j.1.trans j.2
  cases ax <;> cases side <;> dsimp [boxDomain,child] at * <;> omega

theorem checked_slab_domain (tree : Tree) (B : Box) (x : Point) (hc : check tree B=true)
    (menu : avoidsFour tree=true) (d : boxDomain B) (H : inside B x) (hf : feasible x) :
    ∃b mark,boxDomain b ∧ boxClipped b ∧ inside b x ∧ mark≠.empty ∧ mark≠.four ∧ pass b mark=true := by
  induction tree generalizing B with
  | leaf mark =>
    have hi := clip_contains H hf
    refine ⟨clip B,mark,(clip_domain d).1,(clip_domain d).2,hi,?_,?_,hc⟩
    · rintro rfl
      change decide ((clip B).a1<(clip B).a0 ∨ (clip B).j1<(clip B).j0)=true at hc
      obtain ha|hj := of_decide_eq_true hc
      · exact (not_lt_of_ge (show (clip B).a0≤(clip B).a1 by exact_mod_cast hi.2.2.1.1.trans hi.2.2.1.2)) ha
      · exact (not_lt_of_ge (show (clip B).j0≤(clip B).j1 by exact_mod_cast hi.2.2.2.1.trans hi.2.2.2.2)) hj
    · simpa [avoidsFour] using menu
  | branch ax L R hl hr =>
    have HC := Bool.and_eq_true_iff.mp hc
    have HM := Bool.and_eq_true_iff.mp menu
    have hi := clip_contains H hf
    obtain h|h := child_contains (clip B) ax x hi
    · exact hl _ HC.1 HM.1 (child_domain (clip_domain d).1 _ _ hi) h
    · exact hr _ HC.2 HM.2 (child_domain (clip_domain d).1 _ _ hi) h

end VolumePaper.PairEnd.DirectCover
