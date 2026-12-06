import VolumePaper.PairEndFastIntegerChecker
import VolumePaper.PairEndIntegerCoreChecker
import VolumePaper.PairEndFiniteSevenTree

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Matrix

def integralWaterBudget (d : ℕ) (X : FiveBox) : ℤ :=
  let c := integralFiveBounds d X.base X.f0 X.f1
  min c.relative c.absolute

def integralSevenGuard (X : FiveBox) : Bool :=
  decide (0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(integralFiveMoments 4 X.base X.f0).lower) ∧
    integralWaterBudget 4 X≤X.base.b0+(bounds X.base).miss)

def integralCappedCheck (X : FiveBox) (core : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) := decide
  (∀i j,vertexValid X.f1 (boxResidual X) i j → FiveSpectral.integralCoreCorner (coreBox X) core (vertexLoad X i j) K=true)

def integralSevenCheck : SevenTree→FiveBox→Bool
  | .empty,B => integralFiveCheck 4 .empty B
  | .ordinary k,B => integralFiveCheck 4 (.ordinary k) B
  | .water k,B => integralFiveCheck 4 (.water k) B
  | .fixed core,B =>
    let X := fiveClip 4 B
    integralSevenGuard X && FiveSpectral.integralCoreCorner (coreBox X) core (cornerLoads 7 X) (integralWaterBudget 4 X)
  | .vertex core,B =>
    let X := fiveClip 4 B
    integralSevenGuard X && integralCappedCheck X core (integralWaterBudget 4 X)
  | .branch ax l r,B =>
    let X := fiveClip 4 B
    integralSevenCheck l (fiveChild X ax true) && integralSevenCheck r (fiveChild X ax false)

theorem integral_budget_four (X : FiveBox) : integralWaterBudget 4 X=waterBudget 4 X := by
  simp only [integralWaterBudget,waterBudget,integral_five_bounds_eq 4 (by decide)]

theorem integral_guard_seven (X : FiveBox) : integralSevenGuard X=sevenGuard X := by
  unfold integralSevenGuard sevenGuard
  rw [integral_budget_four,integral_five_moments_eq 4 (by decide)]

theorem integral_seven_checked (t : SevenTree) (B : FiveBox) (ok : integralSevenCheck t B=true) :
    sevenCheck t B=true := by
  induction t generalizing B with
  | empty => exact integral_checked_five 4 (by decide) .empty B ok
  | ordinary k => exact integral_checked_five 4 (by decide) (.ordinary k) B ok
  | water k => exact integral_checked_five 4 (by decide) (.water k) B ok
  | fixed core =>
    obtain ⟨guard,leaf⟩ := Bool.and_eq_true_iff.mp ok
    rw [integral_guard_seven] at guard
    rw [integral_budget_four] at leaf
    exact Bool.and_eq_true_iff.mpr ⟨guard,FiveSpectral.integral_core_corner_sound _ _ _ _ leaf⟩
  | vertex core =>
    obtain ⟨guard,leaf⟩ := Bool.and_eq_true_iff.mp ok
    rw [integral_guard_seven] at guard
    rw [integral_budget_four] at leaf
    have test := of_decide_eq_true leaf
    apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,decide_eq_true ?_⟩
    intro i j valid
    exact FiveSpectral.integral_core_corner_sound _ _ _ _ (test i j valid)
  | branch ax l r hl hr =>
    obtain ⟨ol,or⟩ := Bool.and_eq_true_iff.mp ok
    exact sevenCheck_branch B ax l r (hl _ ol) (hr _ or)

end VolumePaper.PairEnd.DirectCover.FiniteCompact
