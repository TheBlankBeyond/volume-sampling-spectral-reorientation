import VolumePaper.PairEndSevenPolynomialRows
import VolumePaper.PairEndSevenVertexGrid
import VolumePaper.PairEndSevenWitnessTree

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

def withSignBoard (hint : Option SignBoard) (computed : SignBoard) (predicate : SignBoard→Bool) : Bool :=
  match hint with
  | none => predicate computed
  | some P => decide (P=computed) && predicate P

theorem withSignBoard_sound (hint : Option SignBoard) (C : SignBoard) (predicate : SignBoard→Bool)
    (ok : withSignBoard hint C predicate=true) : predicate C=true := by
  cases hint with
  | none => exact ok
  | some P =>
    obtain ⟨e,p⟩ := Bool.and_eq_true_iff.mp ok
    exact (of_decide_eq_true e : P=C) ▸ p

inductive PolynomialQuarterTree where
  | scalar (t : CachedQuarterTree)
  | fixed (frame : CappedFrame) (X : FiveBox) (K : ℤ) (board : Option SignBoard)
  | vertex (frame : CappedFrame) (X : FiveBox) (K : ℤ) (board : Option SignBoard)
  | branch (ax : Option Axis) (frac : CutPart) (l r : PolynomialQuarterTree)

def PolynomialQuarterTree.empty := scalar .empty
def PolynomialQuarterTree.ordinary (k : Mark) := scalar (.ordinary k)
def PolynomialQuarterTree.water (k : Mark) := scalar (.water k)

def PolynomialQuarterTree.forget : PolynomialQuarterTree→QuarterSevenTree
  | .scalar t => t.forget
  | .fixed f _ _ _ => .fixed f.T
  | .vertex f _ _ _ => .vertex f.T
  | .branch ax frac l r => .branch ax frac l.forget r.forget

def polynomialQuarterCheck : PolynomialQuarterTree→FiveBox→Bool
  | .scalar t,B => cachedQuarterCheck t B
  | .fixed f X K P,B =>
    decide (X=fiveClip 4 B ∧ K=integralWaterBudget 4 X) && witnessedGuard X K && cappedHead X &&
      withSignBoard P (signBoard f X K) (fun c=>c.passes (cornerLoads 7 X))
  | .vertex f X K P,B =>
    decide (X=fiveClip 4 B ∧ K=integralWaterBudget 4 X) && witnessedGuard X K && cappedHead X &&
      withSignBoard P (signBoard f X K) (fun c=>decide (0≤X.f1 ∧ ∀i,
        vertexRow X.f1 (boxResidual X) (fun s j=>c.passes (vertexLoad X s j)) i=true))
  | .branch ax frac l r,B =>
    let C := fiveClip 4 B
    polynomialQuarterCheck l (cutChild C frac ax true) && polynomialQuarterCheck r (cutChild C frac ax false)

theorem polynomialQuarter_sound (t : PolynomialQuarterTree) (B : FiveBox) (ok : polynomialQuarterCheck t B=true) :
    quarterCheck t.forget B=true := by
  induction t generalizing B with
  | scalar t => exact cachedQuarter_sound _ _ ok
  | fixed f X K P =>
    obtain ⟨p,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,head⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨bounds,guard⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true bounds
    exact Bool.and_eq_true_iff.mpr ⟨guard,cappedCorner_sound _ _ _ _ head
      (signBoard_sound _ _ _ _ head (withSignBoard_sound _ _ _ hit))⟩
  | vertex f X K P =>
    obtain ⟨p,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨p,head⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨bounds,guard⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true bounds
    obtain ⟨hn,rows⟩ := of_decide_eq_true (withSignBoard_sound _ _ _ hit)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,decide_eq_true ?_⟩
    intro i j v
    exact cappedCorner_sound _ _ _ _ head (signBoard_sound _ _ _ _ head (vertexRow_sound _ _ _ hn i j (rows i) v))
  | branch ax frac l r il ir =>
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    exact quarterCheck_branch _ _ _ _ _ (il _ lc) (ir _ rc)

#print axioms polynomialQuarter_sound
end VolumePaper.PairEnd.DirectCover.FiniteCompact
