import VolumePaper.PairEndAnyFixedLeaf
import VolumePaper.PairEndIntegerSevenChecker
import VolumePaper.PairEndFiniteFiveTree

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Matrix Finset VolumePaper.Model

inductive AnyFixedTree where
  | leaf (t : FiveTree)
  | fixed (core : Matrix (Fin 3) (Fin 3) ℤ)
  | branch (ax : Option Axis) (l r : AnyFixedTree)

def AnyFixedTree.empty := leaf .empty
def AnyFixedTree.ordinary (k : Mark) := leaf (.ordinary k)
def AnyFixedTree.water (k : Mark) := leaf (.water k)

def anyFixedCheck (d : ℕ) : AnyFixedTree→FiveBox→Bool
  | .leaf t,B => integralFiveCheck d t B
  | .fixed core,B =>
    let X := fiveClip d B
    let K := integralWaterBudget d X
    decide (0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(integralFiveMoments d X.base X.f0).lower) ∧
      K≤X.base.b0+(bounds X.base).miss) &&
      FiveSpectral.integralCoreCorner (coreBox X) core (basicCornerLoads d X) K
  | .branch ax l r,B =>
    let X := fiveClip d B
    anyFixedCheck d l (fiveChild X ax true) && anyFixedCheck d r (fiveChild X ax false)

theorem anyFixedCheck_branch (d : ℕ) (B : FiveBox) (ax : Option Axis) (l r : AnyFixedTree)
    (hl : anyFixedCheck d l (fiveChild (fiveClip d B) ax true)=true)
    (hr : anyFixedCheck d r (fiveChild (fiveClip d B) ax false)=true) :
    anyFixedCheck d (.branch ax l r) B=true :=
  (@Bool.and_eq_true_iff (anyFixedCheck d l (fiveChild (fiveClip d B) ax true))
    (anyFixedCheck d r (fiveChild (fiveClip d B) ax false))).mpr ⟨hl,hr⟩

noncomputable section

theorem checked_any_fixed_tree {r d : ℕ} (d1 : 1≤d) (size : r≤d) (round : roundedTailCount (r+3)≤d+3)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : AnyFixedTree) (B : FiveBox) (ok : anyFixedCheck d tree B=true) (dom : boxDomain B.base)
    (inx : fiveInside B (spectralPoint v) (spectralTail v 2)) : 7/9+2/(9*((d+3:ℕ):ℝ))<rho v 2 := by
  induction tree generalizing B with
  | leaf t => exact checked_five_tree d1 size round v vp ord mass t B (integral_checked_five d d1 t B ok) dom inx
  | fixed core =>
    let X := fiveClip d B
    obtain ⟨guard,chk⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨den,miss⟩ := of_decide_eq_true guard
    have eq : integralWaterBudget d X=waterBudget d X := by simp only [integralWaterBudget,waterBudget,integral_five_bounds_eq d d1]
    change 0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(integralFiveMoments d X.base X.f0).lower) at den
    rw [integral_five_moments_eq d d1] at den
    change integralWaterBudget d X≤X.base.b0+(bounds X.base).miss at miss
    change FiveSpectral.integralCoreCorner (coreBox X) core (basicCornerLoads d X) (integralWaterBudget d X)=true at chk
    rw [eq] at chk miss
    exact basic_fixed_leaf d1 size v vp ord mass X (five_clip_domain d B dom) (five_clip_physical size v vp ord mass B inx)
      den core (FiveSpectral.integral_core_corner_sound _ _ _ _ chk) miss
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
