import VolumePaper.PairEndFiveWeakTree00

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node20 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (43/128)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : y≤(87/256)
  · apply node21 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node24 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node18 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(11/32) ∧ (43/128)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(65/192)
  · apply node19 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node20 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node8 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(11/32) ∧ (31/96)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : y≤(43/128)
  · apply node9 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node18 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf28 : Leaf := ⟨⟨3437500000,3489583334⟩,⟨3255208333,3294270834⟩,⟨5248498959,5373342814⟩,![5,0,-4],false⟩
theorem good28 : good leaf28=true := by decide +kernel
theorem node28 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (125/384)≤y ∧ y≤(253/768)) : Covered x y := by
  refine ⟨leaf28,good28,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf28] <;> constructor <;> linarith

def leaf29 : Leaf := ⟨⟨3437500000,3489583334⟩,⟨3294270833,3333333334⟩,⟨5248338101,5377888413⟩,![5,0,-4],false⟩
theorem good29 : good leaf29=true := by decide +kernel
theorem node29 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (253/768)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf29,good29,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf29] <;> constructor <;> linarith

theorem node27 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (31/96)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(253/768)
  · apply node28 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node29 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf30 : Leaf := ⟨⟨3489583333,3541666667⟩,⟨3229166666,3333333334⟩,⟨5268159402,5443873959⟩,![5,0,-4],false⟩
theorem good30 : good leaf30=true := by decide +kernel
theorem node30 (x y : ℝ) (H : Domain x y) (p : (67/192)≤x ∧ x≤(17/48) ∧ (31/96)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf30,good30,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf30] <;> constructor <;> linarith

theorem node26 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(17/48) ∧ (31/96)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(67/192)
  · apply node27 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node30 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf33 : Leaf := ⟨⟨3437500000,3489583334⟩,⟨3333333333,3385416667⟩,⟨5243366254,5382226216⟩,![5,0,-4],false⟩
theorem good33 : good leaf33=true := by decide +kernel
theorem node33 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (1/3)≤y ∧ y≤(65/192)) : Covered x y := by
  refine ⟨leaf33,good33,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf33] <;> constructor <;> linarith

def leaf34 : Leaf := ⟨⟨3437500000,3489583334⟩,⟨3385416666,3437500000⟩,⟨5242650328,5381662207⟩,![5,0,-4],false⟩
theorem good34 : good leaf34=true := by decide +kernel
theorem node34 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (65/192)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf34,good34,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf34] <;> constructor <;> linarith

theorem node32 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(67/192) ∧ (1/3)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : y≤(65/192)
  · apply node33 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node34 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf35 : Leaf := ⟨⟨3489583333,3541666667⟩,⟨3333333333,3437500000⟩,⟨5267008586,5443031671⟩,![0,5,-4],false⟩
theorem good35 : good leaf35=true := by decide +kernel
theorem node35 (x y : ℝ) (H : Domain x y) (p : (67/192)≤x ∧ x≤(17/48) ∧ (1/3)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf35,good35,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf35] <;> constructor <;> linarith

theorem node31 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(17/48) ∧ (1/3)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(67/192)
  · apply node32 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node35 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node25 (x y : ℝ) (H : Domain x y) (p : (11/32)≤x ∧ x≤(17/48) ∧ (31/96)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : y≤(1/3)
  · apply node26 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node31 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end VolumePaper.PairEnd.FiveWeak
