import VolumePaper.PairEndDirectMenu
import VolumePaper.PairEndDirectBoxDomain

namespace VolumePaper.PairEnd.DirectCover

/-- Every feasible normalized spectrum in the compact slab has a signed
integer merit witness from the strengthened original direct-pair sieve. -/
theorem strengthened_direct_sieve_with_domain (x : Point) (hb : 1/10≤x.b ∧ x.b≤54)
    (hh : 0≤x.h ∧ x.h≤1) (ha : 0≤x.a ∧ x.a≤1) (hj : 0≤x.j ∧ x.j≤1)
    (hf : feasible x) : ∃b mark,boxDomain b ∧ boxClipped b ∧ inside b x ∧ mark≠.empty ∧ mark≠.four ∧ pass b mark=true := by
  have slab {a b : ℤ} (lo : (a:ℝ)≤(S:ℝ)*x.b) (hi : (S:ℝ)*x.b≤(b:ℝ)) :
      inside ⟨a,b,0,S,0,S,0,S⟩ x := by
    refine ⟨⟨lo,hi⟩,?_,?_,?_⟩
    all_goals
      simp only [encl,Int.cast_zero]
      norm_num [S] at *
      constructor <;> linarith [hh.1,hh.2,ha.1,ha.2,hj.1,hj.2]
  by_cases c0 : x.b≤1/4
  · apply checked_slab_domain Data.treeSlab0 _ x Data.validSlab0 Data.noFourSlab0 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c1 : x.b≤1/2
  · apply checked_slab_domain Data.treeSlab1 _ x Data.validSlab1 Data.noFourSlab1 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c2 : x.b≤1
  · apply checked_slab_domain Data.treeSlab2 _ x Data.validSlab2 Data.noFourSlab2 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c3 : x.b≤2
  · apply checked_slab_domain Data.treeSlab3 _ x Data.validSlab3 Data.noFourSlab3 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c4 : x.b≤4
  · apply checked_slab_domain Data.treeSlab4 _ x Data.validSlab4 Data.noFourSlab4 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c5 : x.b≤8
  · apply checked_slab_domain Data.treeSlab5 _ x Data.validSlab5 Data.noFourSlab5 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c6 : x.b≤12
  · apply checked_slab_domain Data.treeSlab6 _ x Data.validSlab6 Data.noFourSlab6 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c7 : x.b≤16
  · apply checked_slab_domain Data.treeSlab7 _ x Data.validSlab7 Data.noFourSlab7 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  by_cases c8 : x.b≤21
  · apply checked_slab_domain Data.treeSlab8 _ x Data.validSlab8 Data.noFourSlab8 (by norm_num [boxDomain,S]) _ hf
    apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]
  apply checked_slab_domain Data.treeSlab9 _ x Data.validSlab9 Data.noFourSlab9 (by norm_num [boxDomain,S]) _ hf
  apply slab <;> norm_num [S] at * <;> linarith [hb.1,hb.2]

#print axioms strengthened_direct_sieve_with_domain
end VolumePaper.PairEnd.DirectCover


