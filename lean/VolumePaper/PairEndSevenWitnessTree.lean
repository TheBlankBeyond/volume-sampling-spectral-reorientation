import VolumePaper.PairEndSevenCachedRows

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

inductive SevenWitnessTree where
  | scalar (t : CachedQuarterTree)
  | fixed (frame : CappedFrame) (box : FiveBox) (budget : ℤ)
  | vertex (frame : CappedFrame) (box : FiveBox) (budget : ℤ)
  | branch (ax : Option Axis) (frac : CutPart) (l r : SevenWitnessTree)

def SevenWitnessTree.empty := scalar .empty
def SevenWitnessTree.ordinary (k : Mark) := scalar (.ordinary k)
def SevenWitnessTree.water (k : Mark) := scalar (.water k)

def SevenWitnessTree.forget : SevenWitnessTree→QuarterSevenTree
  | .scalar t => t.forget
  | .fixed f _ _ => .fixed f.T
  | .vertex f _ _ => .vertex f.T
  | .branch ax frac l r => .branch ax frac l.forget r.forget

def witnessedGuard (X : FiveBox) (K : ℤ) :=
  let b := X.base
  decide (0<md b.b1 (b.b1+S)+md b.h0 (b.b1+(integralFiveMoments 4 b X.f0).lower) ∧ K≤b.b0+(bounds b).miss)

def witnessQuarterCheck : SevenWitnessTree→FiveBox→Bool
  | .scalar t,B => cachedQuarterCheck t B
  | .fixed f X K,B =>
    decide (X=fiveClip 4 B ∧ K=integralWaterBudget 4 X) &&
    witnessedGuard X K && cappedHead X && cappedCorner X f (cornerLoads 7 X) K
  | .vertex f X K,B =>
    decide (X=fiveClip 4 B ∧ K=integralWaterBudget 4 X) &&
    witnessedGuard X K && cappedHead X && decide (∀i j,vertexValid X.f1 (boxResidual X) i j →
      cappedCorner X f (vertexLoad X i j) K=true)
  | .branch ax frac l r,B =>
    let C := fiveClip 4 B
    witnessQuarterCheck l (cutChild C frac ax true) && witnessQuarterCheck r (cutChild C frac ax false)

theorem witnessQuarter_sound (t : SevenWitnessTree) (B : FiveBox) (ok : witnessQuarterCheck t B=true) :
    quarterCheck t.forget B=true := by
  induction t generalizing B with
  | scalar t => exact cachedQuarter_sound _ _ ok
  | fixed f X K =>
    obtain ⟨p,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,head⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨bounds,guard⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true bounds
    exact Bool.and_eq_true_iff.mpr ⟨guard,cappedCorner_sound _ _ _ _ head hit⟩
  | vertex f X K =>
    obtain ⟨p,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,head⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨bounds,guard⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true bounds
    apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,decide_eq_true ?_⟩
    intro i j v
    exact cappedCorner_sound _ _ _ _ head ((of_decide_eq_true hit) i j v)
  | branch ax frac l r il ir =>
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    exact quarterCheck_branch _ _ _ _ _ (il _ lc) (ir _ rc)

#print axioms witnessQuarter_sound
end VolumePaper.PairEnd.DirectCover.FiniteCompact
