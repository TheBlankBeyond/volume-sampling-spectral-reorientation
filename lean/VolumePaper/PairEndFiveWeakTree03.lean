import VolumePaper.PairEndFiveWeakTree02

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node44 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (21/64)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(35/96)
  · apply node45 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node50 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node36 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : y≤(21/64)
  · apply node37 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node44 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node6 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(3/8) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(17/48)
  · apply node7 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node36 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node54 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(65/192) ∧ (11/32)≤y ∧ y≤(11/32)) : Covered x y := by
  obtain ⟨_,_,o,p1,p2,_,_⟩ := H
  obtain ⟨_,_,_,_⟩ := p
  exfalso
  linarith

def leaf55 : Leaf := ⟨⟨3385416666,3437500000⟩,⟨3437500000,3437500000⟩,⟨5217935187,5320233511⟩,![5,0,-4],false⟩
theorem good55 : good leaf55=true := by decide +kernel
theorem node55 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (11/32)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf55,good55,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf55] <;> constructor <;> linarith

theorem node53 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(11/32) ∧ (11/32)≤y ∧ y≤(17/48)) : Covered x y := by
  by_cases mid : x≤(65/192)
  · apply node54 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node55 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf57 : Leaf := ⟨⟨3437500000,3489583334⟩,⟨3437500000,3489583334⟩,⟨5241647927,5380816045⟩,![0,5,-4],false⟩
theorem good57 : good leaf57=true := by decide +kernel
theorem node57 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (11/32)≤y ∧ y≤(17/48)) : Covered x y := by
  refine ⟨leaf57,good57,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf57] <;> constructor <;> linarith

def leaf58 : Leaf := ⟨⟨3489583333,3541666667⟩,⟨3437500000,3541666667⟩,⟨5264705984,5441065612⟩,![0,5,-4],false⟩
theorem good58 : good leaf58=true := by decide +kernel
theorem node58 (x y : ℝ) (H : Domain x y) (p : (67/192)≤x ∧ x≤(17/48) ∧ (11/32)≤y ∧ y≤(17/48)) : Covered x y := by
  refine ⟨leaf58,good58,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf58] <;> constructor <;> linarith

theorem node56 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(17/48) ∧ (11/32)≤y ∧ y≤(17/48)) : Covered x y := by
  by_cases mid : x≤(67/192)
  · apply node57 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node58 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node52 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(17/48) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(11/32)
  · apply node53 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node56 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf62 : Leaf := ⟨⟨3541666666,3645833334⟩,⟨3437500000,3515625000⟩,⟨5285850433,5546771916⟩,![0,5,-4],false⟩
theorem good62 : good leaf62=true := by decide +kernel
theorem node62 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (11/32)≤y ∧ y≤(45/128)) : Covered x y := by
  refine ⟨leaf62,good62,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf62] <;> constructor <;> linarith

def leaf63 : Leaf := ⟨⟨3541666666,3645833334⟩,⟨3515625000,3593750000⟩,⟨5283038808,5544455083⟩,![0,5,-4],false⟩
theorem good63 : good leaf63=true := by decide +kernel
theorem node63 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (45/128)≤y ∧ y≤(23/64)) : Covered x y := by
  refine ⟨leaf63,good63,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf63] <;> constructor <;> linarith

theorem node61 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (11/32)≤y ∧ y≤(23/64)) : Covered x y := by
  by_cases mid : y≤(45/128)
  · apply node62 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node63 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf64 : Leaf := ⟨⟨3645833333,3750000000⟩,⟨3437500000,3593750000⟩,⟨5338898269,5656931879⟩,![0,5,-4],false⟩
theorem good64 : good leaf64=true := by decide +kernel
theorem node64 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (11/32)≤y ∧ y≤(23/64)) : Covered x y := by
  refine ⟨leaf64,good64,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf64] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
