import VolumePaper.PairEndSuffixMenu
import VolumePaper.PairEndDirectBoxDomain

namespace VolumePaper.PairEnd.DirectCover.Suffix

theorem checked_suffix_domain (tree : Tree) (B : Box) (x : Point) (hc : check tree B=true)
    (menu : avoidsFour tree=true) (d : boxDomain B) (H : inside B x) (hf : feasible x) :
    ∃b mark,boxDomain b ∧ inside b x ∧ mark≠.empty ∧ mark≠.four ∧ pass b mark=true := by
  induction tree generalizing B with
  | leaf mark =>
    have hi := clip_contains H hf
    refine ⟨clip B,mark,(clip_domain d).1,hi,?_,?_,hc⟩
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

theorem three_selected_suffix_sieve_with_domain (x : Point) (hb : 1/10≤x.b ∧ x.b≤14)
    (hh : 0≤x.h ∧ x.h≤1) (ha : 0≤x.a ∧ x.a≤1) (hj : 0≤x.j ∧ x.j≤1)
    (hf : feasible x) : ∃b mark,boxDomain b ∧ inside b x ∧ mark≠.empty ∧ mark≠.four ∧ pass b mark=true := by
  have slab {a b : ℤ} (lo : (a:ℝ)≤(S:ℝ)*x.b) (hi : (S:ℝ)*x.b≤(b:ℝ)) :
      inside ⟨a,b,0,S,0,S,0,S⟩ x := by
    refine ⟨⟨lo,hi⟩,?_,?_,?_⟩
    all_goals
      simp only [encl,Int.cast_zero]
      norm_num [S] at *
      constructor <;> linarith [hh.1,hh.2,ha.1,ha.2,hj.1,hj.2]
  by_cases c0 : x.b≤1/4
  · apply checked_suffix_domain Data.treeSlab0 _ x Data.validSlab0 Data.noFourSlab0 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c1 : x.b≤1/2
  · apply checked_suffix_domain Data.treeSlab1 _ x Data.validSlab1 Data.noFourSlab1 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c2 : x.b≤1
  · apply checked_suffix_domain Data.treeSlab2 _ x Data.validSlab2 Data.noFourSlab2 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c3 : x.b≤2
  · apply checked_suffix_domain Data.treeSlab3 _ x Data.validSlab3 Data.noFourSlab3 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c4 : x.b≤4
  · apply checked_suffix_domain Data.treeSlab4 _ x Data.validSlab4 Data.noFourSlab4 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c5 : x.b≤8
  · apply checked_suffix_domain Data.treeSlab5 _ x Data.validSlab5 Data.noFourSlab5 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c6 : x.b≤12
  · apply checked_suffix_domain Data.treeSlab6 _ x Data.validSlab6 Data.noFourSlab6 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  apply checked_suffix_domain Data.treeSlab7 _ x Data.validSlab7 Data.noFourSlab7 (by norm_num [boxDomain,S]) _ hf
  apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]

#print axioms three_selected_suffix_sieve_with_domain
end VolumePaper.PairEnd.DirectCover.Suffix
