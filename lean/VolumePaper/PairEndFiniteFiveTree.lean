import VolumePaper.PairEndFiniteFiveLeaf
import VolumePaper.PairEndFiniteFivePartition

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem checked_five_tree {r d : ℕ} (d1 : 1≤d) (size : r≤d) (round : roundedTailCount (r+3)≤d+3)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : FiveTree) (B : FiveBox) (ok : fiveCheck d tree B=true) (dom : boxDomain B.base)
    (inx : fiveInside B (spectralPoint v) (spectralTail v 2)) : 7/9+2/(9*((d+3:ℕ):ℝ))<rho v 2 := by
  induction tree generalizing B with
  | empty =>
    have box := five_clip_physical size v vp ord mass B inx
    let C := fiveClip d B
    have a : C.base.a0≤C.base.a1 := by exact_mod_cast box.1.2.2.1.1.trans box.1.2.2.1.2
    have j : C.base.j0≤C.base.j1 := by exact_mod_cast box.1.2.2.2.1.trans box.1.2.2.2.2
    have f : C.f0≤C.f1 := by exact_mod_cast box.2.1.trans box.2.2
    have bad := of_decide_eq_true (show decide (C.base.a1<C.base.a0 ∨ C.base.j1<C.base.j0 ∨ C.f1<C.f0)=true from ok)
    omega
  | ordinary k =>
    have box := five_clip_physical size v vp ord mass B inx
    obtain ⟨vld,cov⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ne,guard⟩ := Bool.and_eq_true_iff.mp vld
    apply finite_leaf_ratio (m:=r+1) (d:=d+1) (by omega) (by omega) round v vp ord mass _ (five_clip_domain d B dom) box.1 k _ cov (of_decide_eq_true guard)
    simpa using ne
  | water k =>
    have box := five_clip_physical size v vp ord mass B inx
    obtain ⟨vld,cov⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ne,guard⟩ := Bool.and_eq_true_iff.mp vld
    obtain ⟨fl,fh⟩ := enclosed_real box.2
    apply five_leaf_ratio d1 size round v vp ord mass _ (five_clip_domain d B dom) box.1 _ _ fl fh k _ cov (of_decide_eq_true guard)
    simpa using ne
  | branch ax l r' il ir =>
    let p := spectralPoint v
    let f := spectralTail v 2
    let c := fiveClip d B
    have box := five_clip_physical size v vp ord mass B inx
    have dm := five_clip_domain d B dom
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    cases ax with
    | some a =>
      obtain L|R := child_contains c.base a p box.1
      · exact il _ lc (child_domain dm a true box.1) ⟨L,box.2⟩
      · exact ir _ rc (child_domain dm a false box.1) ⟨R,box.2⟩
    | none =>
      by_cases low : (S:ℝ)*f≤((c.f0+c.f1)/2:ℤ)
      · exact il _ lc dm ⟨box.1,box.2.1,low⟩
      · exact ir _ rc dm ⟨box.1,le_of_not_ge low,box.2.2⟩

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
