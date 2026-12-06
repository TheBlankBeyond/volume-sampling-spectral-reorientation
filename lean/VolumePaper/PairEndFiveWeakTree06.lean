import VolumePaper.PairEndFiveWeakTree05

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node85 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (1/3)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(17/48)
  · apply node86 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node89 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf93 : Leaf := ⟨⟨3958333333,4166666667⟩,⟨3333333333,3541666667⟩,⟨5502094222,6068355175⟩,![0,5,-4],false⟩
theorem good93 : good leaf93=true := by decide +kernel
theorem node93 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (1/3)≤y ∧ y≤(17/48)) : Covered x y := by
  refine ⟨leaf93,good93,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf93] <;> constructor <;> linarith

def leaf94 : Leaf := ⟨⟨3958333333,4166666667⟩,⟨3541666666,3750000000⟩,⟨5487976936,6057312073⟩,![0,5,-4],false⟩
theorem good94 : good leaf94=true := by decide +kernel
theorem node94 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (17/48)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf94,good94,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf94] <;> constructor <;> linarith

theorem node92 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (1/3)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(17/48)
  · apply node93 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node94 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node84 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(5/12) ∧ (1/3)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(19/48)
  · apply node85 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node92 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node68 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(5/12) ∧ (7/24)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(1/3)
  · apply node69 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node84 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node4 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(5/12) ∧ (1/4)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(3/8)
  · apply node5 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node68 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf98 : Leaf := ⟨⟨4166666666,4375000000⟩,⟨2812500000,3125000000⟩,⟨5638782946,6250001000⟩,![5,0,-4],false⟩
theorem good98 : good leaf98=true := by decide +kernel
theorem node98 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(7/16) ∧ (13/48)≤y ∧ y≤(5/16)) : Covered x y := by
  refine ⟨leaf98,good98,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf98] <;> constructor <;> linarith

def leaf99 : Leaf := ⟨⟨4375000000,4583333334⟩,⟨2708333333,3125000000⟩,⟨5758069051,6388889889⟩,![5,0,-4],false⟩
theorem good99 : good leaf99=true := by decide +kernel
theorem node99 (x y : ℝ) (H : Domain x y) (p : (7/16)≤x ∧ x≤(11/24) ∧ (13/48)≤y ∧ y≤(5/16)) : Covered x y := by
  refine ⟨leaf99,good99,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf99] <;> constructor <;> linarith

theorem node97 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (1/4)≤y ∧ y≤(5/16)) : Covered x y := by
  by_cases mid : x≤(7/16)
  · apply node98 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node99 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf102 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨2604166666,2812500000⟩,⟨5996063171,6527778778⟩,![5,0,-4],false⟩
theorem good102 : good leaf102=true := by decide +kernel
theorem node102 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (1/4)≤y ∧ y≤(9/32)) : Covered x y := by
  refine ⟨leaf102,good102,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf102] <;> constructor <;> linarith

def leaf103 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨2500000000,2812500000⟩,⟨6111810846,6666667667⟩,![5,0,-4],false⟩
theorem good103 : good leaf103=true := by decide +kernel
theorem node103 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (1/4)≤y ∧ y≤(9/32)) : Covered x y := by
  refine ⟨leaf103,good103,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf103] <;> constructor <;> linarith

theorem node101 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (1/4)≤y ∧ y≤(9/32)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node102 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node103 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf105 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨2812500000,3125000000⟩,⟨5949973507,6527778778⟩,![5,0,-4],false⟩
theorem good105 : good leaf105=true := by decide +kernel
theorem node105 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (9/32)≤y ∧ y≤(5/16)) : Covered x y := by
  refine ⟨leaf105,good105,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf105] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
