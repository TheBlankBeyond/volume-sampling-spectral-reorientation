import VolumePaper.PairEndSevenCachedRows

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

def higherVertices (i : Fin 5) : List (Fin 5) :=
  ![[1,2,3,4],[2,3,4],[3,4],[4],[]] i

private theorem higher_mem (i j : Fin 5) (h : i.val<j.val) : j ∈ higherVertices i := by
  fin_cases i <;> fin_cases j <;> first | decide | norm_num at h

def vertexRow (H R : ℤ) (use : Fin 5→Fin 5→Bool) (i : Fin 5) : Bool :=
  let d := vertexMoment H R i
  if d=0 then use i i
  else if d<0 then (higherVertices i).all (fun j=>if 0<vertexMoment H R j then use i j else true)
  else true

theorem vertexRow_sound (H R : ℤ) (use : Fin 5→Fin 5→Bool) (hn : 0≤H) (i j : Fin 5)
    (row : vertexRow H R use i=true) (v : vertexValid H R i j) : use i j=true := by
  rcases v with ⟨neg,pos⟩|⟨rfl,zero⟩
  · have ij : i.val<j.val := by
      by_contra! order
      have scaled := mul_le_mul_of_nonneg_right (show (j.val:ℤ)≤(i.val:ℤ) by exact_mod_cast order) hn
      unfold vertexMoment at neg pos
      omega
    have all : (higherVertices i).all (fun t=>if 0<vertexMoment H R t then use i t else true)=true := by
      simpa only [vertexRow,if_neg neg.ne,if_pos neg] using row
    simpa only [if_pos pos] using (List.all_eq_true.mp all) j (higher_mem i j ij)
  · simpa only [vertexRow,if_pos zero] using row

def gridQuarterCheck : CachedQuarterTree→FiveBox→Bool
  | .empty,B => integralFiveCheck 4 .empty B
  | .ordinary k,B => integralFiveCheck 4 (.ordinary k) B
  | .water k,B => integralFiveCheck 4 (.water k) B
  | .fixed frame,B => cachedQuarterCheck (.fixed frame) B
  | .vertex frame,B =>
    let X := fiveClip 4 B
    let H := X.f1
    let R := boxResidual X
    let K := integralWaterBudget 4 X
    let use := fun i j=>cappedCorner X frame (vertexLoad X i j) K
    integralSevenGuard X && cappedHead X && decide (0≤H ∧ ∀i,vertexRow H R use i=true)
  | .branch ax frac l r,B =>
    let C := fiveClip 4 B
    gridQuarterCheck l (cutChild C frac ax true) && gridQuarterCheck r (cutChild C frac ax false)

theorem gridQuarter_sound (t : CachedQuarterTree) (B : FiveBox) (ok : gridQuarterCheck t B=true) :
    quarterCheck t.forget B=true := by
  induction t generalizing B with
  | empty => exact ok
  | ordinary => exact ok
  | water => exact ok
  | fixed f => exact cachedQuarter_sound (.fixed f) B ok
  | vertex f =>
    obtain ⟨both,vtx⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨guard,head⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨hp,rows⟩ := of_decide_eq_true vtx
    apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,decide_eq_true ?_⟩
    intro i j h
    exact cappedCorner_sound _ _ _ _ head (vertexRow_sound _ _ _ hp i j (rows i) h)
  | branch ax frac l r il ir =>
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    exact quarterCheck_branch _ _ _ _ _ (il _ lc) (ir _ rc)

#print axioms gridQuarter_sound
end VolumePaper.PairEnd.DirectCover.FiniteCompact
