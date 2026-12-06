import VolumePaper.PairEndCappedCoreLeaf
import VolumePaper.PairEndFiniteFiveTree

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

inductive SevenTree
  | empty
  | ordinary (k : Mark)
  | water (k : Mark)
  | fixed (core : Matrix (Fin 3) (Fin 3) ℤ)
  | vertex (core : Matrix (Fin 3) (Fin 3) ℤ)
  | branch (ax : Option Axis) (l r : SevenTree)

def sevenGuard (X : FiveBox) := decide (0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(fiveMoments 4 X.base X.f0).lower) ∧ waterBudget 4 X≤X.base.b0+(bounds X.base).miss)

def sevenCheck : SevenTree→FiveBox→Bool
  | .empty,B => fiveCheck 4 .empty B
  | .ordinary k,B => fiveCheck 4 (.ordinary k) B
  | .water k,B => fiveCheck 4 (.water k) B
  | .fixed core,B =>
    let X := fiveClip 4 B
    sevenGuard X && FiveSpectral.coreCheckCorner (coreBox X) core (fun k=>FiveSpectral.q (cornerLoads 7 X k)) (waterBudget 4 X)
  | .vertex core,B =>
    let X := fiveClip 4 B
    sevenGuard X && cappedCoreCheck X core (waterBudget 4 X)
  | .branch ax l r,B =>
    let X := fiveClip 4 B
    sevenCheck l (fiveChild X ax true) && sevenCheck r (fiveChild X ax false)

theorem sevenCheck_branch (B : FiveBox) (ax : Option Axis) (l r : SevenTree)
    (hl : sevenCheck l (fiveChild (fiveClip 4 B) ax true)=true)
    (hr : sevenCheck r (fiveChild (fiveClip 4 B) ax false)=true) : sevenCheck (.branch ax l r) B=true :=
  (@Bool.and_eq_true_iff (sevenCheck l (fiveChild (fiveClip 4 B) ax true)) (sevenCheck r (fiveChild (fiveClip 4 B) ax false))).mpr ⟨hl,hr⟩

theorem checked_seven_tree {r : ℕ} (size : r≤4) (round : roundedTailCount (r+3)≤7)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : SevenTree) (B : FiveBox) (ok : sevenCheck tree B=true) (dom : boxDomain B.base)
    (inx : fiveInside B (spectralPoint v) (spectralTail v 2)) : 7/9+2/(9*(7:ℝ))<rho v 2 := by
  induction tree generalizing B with
  | empty => exact checked_five_tree (d:=4) (by decide) size round v vp ord mass .empty B ok dom inx
  | ordinary k => exact checked_five_tree (d:=4) (by decide) size round v vp ord mass (.ordinary k) B ok dom inx
  | water k => exact checked_five_tree (d:=4) (by decide) size round v vp ord mass (.water k) B ok dom inx
  | fixed core =>
    obtain ⟨guard,chk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨den,miss⟩ := of_decide_eq_true guard
    exact small_fixed_leaf (d:=4) (by decide) size (by decide) v vp ord mass _ (five_clip_domain 4 B dom)
      (five_clip_physical size v vp ord mass B inx) den core chk miss
  | vertex core =>
    obtain ⟨guard,chk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨den,miss⟩ := of_decide_eq_true guard
    exact capped_core_leaf size v vp ord mass _ (five_clip_domain 4 B dom) (five_clip_physical size v vp ord mass B inx) den core chk miss
  | branch ax l r' il ir =>
    let p := spectralPoint v
    let f := spectralTail v 2
    let c := fiveClip 4 B
    have box := five_clip_physical size v vp ord mass B inx
    have dm := five_clip_domain 4 B dom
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
