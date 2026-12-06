import VolumePaper.PairEndDirectPartition

namespace VolumePaper.PairEnd.DirectCover

def avoidsFour : Tree → Bool
  | .leaf mark => mark != .four
  | .branch _ L R => avoidsFour L && avoidsFour R

theorem checked_slab_without_four (tree : Tree) (B : Box) (x : Point) (hc : check tree B=true)
    (hmenu : avoidsFour tree=true) (H : inside B x) (hf : feasible x) :
    ∃b mark,inside b x ∧ mark≠.empty ∧ mark≠.four ∧ pass b mark=true := by
  induction tree generalizing B with
  | leaf mark =>
    have hi := clip_contains H hf
    refine ⟨clip B,mark,hi,?_,?_,hc⟩
    · rintro rfl
      change decide ((clip B).a1<(clip B).a0 ∨ (clip B).j1<(clip B).j0)=true at hc
      obtain ha|hj := of_decide_eq_true hc
      · exact (not_lt_of_ge (show (clip B).a0≤(clip B).a1 by exact_mod_cast hi.2.2.1.1.trans hi.2.2.1.2)) ha
      · exact (not_lt_of_ge (show (clip B).j0≤(clip B).j1 by exact_mod_cast hi.2.2.2.1.trans hi.2.2.2.2)) hj
    · simpa [avoidsFour] using hmenu
  | branch ax L R hl hr =>
    have HA := Bool.and_eq_true_iff.mp hc
    have HM := Bool.and_eq_true_iff.mp hmenu
    obtain h|h := child_contains (clip B) ax x (clip_contains H hf)
    · exact hl _ HA.1 HM.1 h
    · exact hr _ HA.2 HM.2 h

end VolumePaper.PairEnd.DirectCover
