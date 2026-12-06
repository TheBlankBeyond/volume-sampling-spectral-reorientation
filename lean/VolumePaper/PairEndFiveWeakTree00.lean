import VolumePaper.PairEndFiveWeakBoxes

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

def Domain (x y : ℝ) := 1/3≤x ∧ x≤1 ∧ (1-x)/2≤y ∧ y≤x ∧ y≤1-x ∧ y≤1/2 ∧ 0≤y
def Covered (x y : ℝ) := ∃W : Leaf,good W=true ∧ Holds W.A x ∧ Holds W.B y

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def leaf10 : Leaf := ⟨⟨3333333333,3385416667⟩,⟨3307291666,3359375000⟩,⟨5205175042,5296154352⟩,![5,0,-4],false⟩
theorem good10 : good leaf10=true := by decide +kernel
theorem node10 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(65/192) ∧ (21/64)≤y ∧ y≤(43/128)) : Covered x y := by
  refine ⟨leaf10,good10,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf10] <;> constructor <;> linarith

def leaf13 : Leaf := ⟨⟨3385416666,3411458334⟩,⟨3294270833,3320312500⟩,⟨5224718196,5293947639⟩,![5,0,-4],false⟩
theorem good13 : good leaf13=true := by decide +kernel
theorem node13 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(131/384) ∧ (21/64)≤y ∧ y≤(85/256)) : Covered x y := by
  refine ⟨leaf13,good13,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf13] <;> constructor <;> linarith

def leaf14 : Leaf := ⟨⟨3411458333,3437500000⟩,⟨3281250000,3320312500⟩,⟨5241682721,5320106479⟩,![5,0,-4],false⟩
theorem good14 : good leaf14=true := by decide +kernel
theorem node14 (x y : ℝ) (H : Domain x y) (p : (131/384)≤x ∧ x≤(11/32) ∧ (21/64)≤y ∧ y≤(85/256)) : Covered x y := by
  refine ⟨leaf14,good14,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf14] <;> constructor <;> linarith

theorem node12 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (21/64)≤y ∧ y≤(85/256)) : Covered x y := by
  by_cases mid : x≤(131/384)
  · apply node13 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node14 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf16 : Leaf := ⟨⟨3385416666,3411458334⟩,⟨3320312500,3359375000⟩,⟨5220055697,5298463511⟩,![5,0,-4],false⟩
theorem good16 : good leaf16=true := by decide +kernel
theorem node16 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(131/384) ∧ (85/256)≤y ∧ y≤(43/128)) : Covered x y := by
  refine ⟨leaf16,good16,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf16] <;> constructor <;> linarith

def leaf17 : Leaf := ⟨⟨3411458333,3437500000⟩,⟨3320312500,3359375000⟩,⟨5241522161,5320000457⟩,![5,0,-4],false⟩
theorem good17 : good leaf17=true := by decide +kernel
theorem node17 (x y : ℝ) (H : Domain x y) (p : (131/384)≤x ∧ x≤(11/32) ∧ (85/256)≤y ∧ y≤(43/128)) : Covered x y := by
  refine ⟨leaf17,good17,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf17] <;> constructor <;> linarith

theorem node15 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (85/256)≤y ∧ y≤(43/128)) : Covered x y := by
  by_cases mid : x≤(131/384)
  · apply node16 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node17 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node11 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (21/64)≤y ∧ y≤(43/128)) : Covered x y := by
  by_cases mid : y≤(85/256)
  · apply node12 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node15 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node9 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(11/32) ∧ (21/64)≤y ∧ y≤(43/128)) : Covered x y := by
  by_cases mid : x≤(65/192)
  · apply node10 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node11 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf19 : Leaf := ⟨⟨3333333333,3385416667⟩,⟨3359375000,3385416667⟩,⟨5205175042,5286949160⟩,![5,0,-4],false⟩
theorem good19 : good leaf19=true := by decide +kernel
theorem node19 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(65/192) ∧ (43/128)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf19,good19,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf19] <;> constructor <;> linarith

def leaf22 : Leaf := ⟨⟨3385416666,3411458334⟩,⟨3359375000,3398437500⟩,⟨5219788072,5298251467⟩,![5,0,-4],false⟩
theorem good22 : good leaf22=true := by decide +kernel
theorem node22 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(131/384) ∧ (43/128)≤y ∧ y≤(87/256)) : Covered x y := by
  refine ⟨leaf22,good22,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf22] <;> constructor <;> linarith

def leaf23 : Leaf := ⟨⟨3411458333,3437500000⟩,⟨3359375000,3398437500⟩,⟨5241200967,5319735440⟩,![5,0,-4],false⟩
theorem good23 : good leaf23=true := by decide +kernel
theorem node23 (x y : ℝ) (H : Domain x y) (p : (131/384)≤x ∧ x≤(11/32) ∧ (43/128)≤y ∧ y≤(87/256)) : Covered x y := by
  refine ⟨leaf23,good23,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf23] <;> constructor <;> linarith

theorem node21 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (43/128)≤y ∧ y≤(87/256)) : Covered x y := by
  by_cases mid : x≤(131/384)
  · apply node22 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node23 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf24 : Leaf := ⟨⟨3385416666,3437500000⟩,⟨3398437500,3437500000⟩,⟨5205175042,5334230172⟩,![0,5,-4],false⟩
theorem good24 : good leaf24=true := by decide +kernel
theorem node24 (x y : ℝ) (H : Domain x y) (p : (65/192)≤x ∧ x≤(11/32) ∧ (87/256)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf24,good24,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf24] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
