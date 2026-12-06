import VolumePaper.PairEndQuarterSevenTree

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open FiveSpectral Finset Matrix

def CappedFrameOK (T : Matrix (Fin 3) (Fin 3) ℤ) (rows : Fin 3→IntegralCoreRow) : Prop :=
  (∀j,0<columnSquareNorm T j) ∧ (∀j k : Fin 3,j≠k → ∑i,T i j*T i k=0) ∧
  (∀l,coreMinor T l≠0) ∧ ∀l, rows l=integralCoreRow T l

instance (T rows) : Decidable (CappedFrameOK T rows) := by unfold CappedFrameOK;infer_instance

structure CappedFrame where
  T : Matrix (Fin 3) (Fin 3) ℤ
  rows : Fin 3→IntegralCoreRow
  valid : CappedFrameOK T rows

def cappedCorner (X : FiveBox) (frame : CappedFrame) (loads : Fin 3→ℤ) (K : ℤ) : Bool :=
  let b := X.base
  let u := loads 0
  let v := loads 1
  let w := loads 2
  decide (0≤u ∧ 0≤v ∧ 0≤w ∧
    integralSign (frame.rows 0) b.b0 b.h1 b.a0 b.a1 v w K ∧
    integralSign (frame.rows 1) b.b0 b.h1 b.a0 b.a1 u w K ∧
    integralSign (frame.rows 2) b.b0 b.h1 b.a0 b.a1 u v K)

def cappedHead (X : FiveBox) : Bool :=
  let b := X.base
  decide (0<b.b0 ∧ 0<b.h1 ∧ b.h1≤FiveSpectral.S ∧ 0≤b.a0 ∧ b.a1≤b.b0)

theorem cappedCorner_sound (X : FiveBox) (frame : CappedFrame) (loads : Fin 3→ℤ) (K : ℤ)
    (head : cappedHead X=true) (checked : cappedCorner X frame loads K=true) :
    integralCoreCorner (coreBox X) frame.T loads K=true := by
  obtain ⟨bp,hp,hu,ap,ab⟩ := of_decide_eq_true head
  obtain ⟨u,v,w,s0,s1,s2⟩ := of_decide_eq_true checked
  obtain ⟨gram,orth,minor,rows⟩ := frame.valid
  apply decide_eq_true
  refine ⟨gram,orth,minor,bp,hp,hu,ap,?_,ab,?_⟩
  · intro i
    fin_cases i
    · exact u
    · exact v
    · exact w
  · intro l
    rw [←rows l]
    fin_cases l
    · exact s0
    · exact s1
    · exact s2

inductive CachedQuarterTree where
  | empty
  | ordinary (k : Mark)
  | water (k : Mark)
  | fixed (frame : CappedFrame)
  | vertex (frame : CappedFrame)
  | branch (ax : Option Axis) (frac : CutPart) (l r : CachedQuarterTree)

def CachedQuarterTree.forget : CachedQuarterTree→QuarterSevenTree
  | .empty => .empty
  | .ordinary k => .ordinary k
  | .water k => .water k
  | .fixed frame => .fixed frame.T
  | .vertex frame => .vertex frame.T
  | .branch ax f l r => .branch ax f l.forget r.forget

def cachedQuarterCheck : CachedQuarterTree→FiveBox→Bool
  | .empty,B => integralFiveCheck 4 .empty B
  | .ordinary k,B => integralFiveCheck 4 (.ordinary k) B
  | .water k,B => integralFiveCheck 4 (.water k) B
  | .fixed frame,B =>
    let X := fiveClip 4 B
    integralSevenGuard X && cappedHead X && cappedCorner X frame (cornerLoads 7 X) (integralWaterBudget 4 X)
  | .vertex frame,B =>
    let X := fiveClip 4 B
    integralSevenGuard X && cappedHead X && decide (∀i j,vertexValid X.f1 (boxResidual X) i j →
      cappedCorner X frame (vertexLoad X i j) (integralWaterBudget 4 X)=true)
  | .branch ax f l r,B =>
    let C := fiveClip 4 B
    cachedQuarterCheck l (cutChild C f ax true) && cachedQuarterCheck r (cutChild C f ax false)

theorem cachedQuarter_sound (t : CachedQuarterTree) (B : FiveBox) (ok : cachedQuarterCheck t B=true) :
    quarterCheck t.forget B=true := by
  induction t generalizing B with
  | empty => exact ok
  | ordinary => exact ok
  | water => exact ok
  | fixed f =>
    obtain ⟨both,corner⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨guard,head⟩ := Bool.and_eq_true_iff.mp both
    exact Bool.and_eq_true_iff.mpr ⟨guard,cappedCorner_sound _ _ _ _ head corner⟩
  | vertex f =>
    obtain ⟨both,vtx⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨guard,head⟩ := Bool.and_eq_true_iff.mp both
    apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,decide_eq_true ?_⟩
    intro i j h
    exact cappedCorner_sound _ _ _ _ head ((of_decide_eq_true vtx) i j h)
  | branch ax frac l r il ir =>
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    exact quarterCheck_branch _ _ _ _ _ (il _ lc) (ir _ rc)

#print axioms cachedQuarter_sound
end VolumePaper.PairEnd.DirectCover.FiniteCompact
