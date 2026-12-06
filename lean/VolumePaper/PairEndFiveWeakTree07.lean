import VolumePaper.PairEndFiveWeakTree06

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def leaf106 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨2812500000,3125000000⟩,⟨6101299343,6666667667⟩,![5,0,-4],false⟩
theorem good106 : good leaf106=true := by decide +kernel
theorem node106 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (9/32)≤y ∧ y≤(5/16)) : Covered x y := by
  refine ⟨leaf106,good106,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf106] <;> constructor <;> linarith

theorem node104 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (9/32)≤y ∧ y≤(5/16)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node105 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node106 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node100 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (1/4)≤y ∧ y≤(5/16)) : Covered x y := by
  by_cases mid : y≤(9/32)
  · apply node101 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node104 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node96 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(1/2) ∧ (1/4)≤y ∧ y≤(5/16)) : Covered x y := by
  by_cases mid : x≤(11/24)
  · apply node97 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node100 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf110 : Leaf := ⟨⟨4166666666,4375000000⟩,⟨3125000000,3437500000⟩,⟨5628161100,6250001000⟩,![0,5,-4],false⟩
theorem good110 : good leaf110=true := by decide +kernel
theorem node110 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(7/16) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf110,good110,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf110] <;> constructor <;> linarith

def leaf111 : Leaf := ⟨⟨4375000000,4583333334⟩,⟨3125000000,3437500000⟩,⟨5781726954,6388889889⟩,![5,0,-4],false⟩
theorem good111 : good leaf111=true := by decide +kernel
theorem node111 (x y : ℝ) (H : Domain x y) (p : (7/16)≤x ∧ x≤(11/24) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf111,good111,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf111] <;> constructor <;> linarith

theorem node109 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(7/16)
  · apply node110 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node111 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf113 : Leaf := ⟨⟨4166666666,4375000000⟩,⟨3437500000,3750000000⟩,⟨5606838209,6250001000⟩,![0,5,-4],false⟩
theorem good113 : good leaf113=true := by decide +kernel
theorem node113 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(7/16) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf113,good113,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf113] <;> constructor <;> linarith

def leaf114 : Leaf := ⟨⟨4375000000,4583333334⟩,⟨3437500000,3750000000⟩,⟨5756882770,6388889889⟩,![0,5,-4],false⟩
theorem good114 : good leaf114=true := by decide +kernel
theorem node114 (x y : ℝ) (H : Domain x y) (p : (7/16)≤x ∧ x≤(11/24) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf114,good114,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf114] <;> constructor <;> linarith

theorem node112 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(7/16)
  · apply node113 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node114 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node108 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (5/16)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(11/32)
  · apply node109 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node112 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf117 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨3125000000,3437500000⟩,⟨5932347668,6527778778⟩,![5,0,-4],false⟩
theorem good117 : good leaf117=true := by decide +kernel
theorem node117 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf117,good117,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf117] <;> constructor <;> linarith

def leaf118 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨3125000000,3437500000⟩,⟨6080204664,6666667667⟩,![5,0,-4],false⟩
theorem good118 : good leaf118=true := by decide +kernel
theorem node118 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf118,good118,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf118] <;> constructor <;> linarith

theorem node116 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node117 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node118 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end VolumePaper.PairEnd.FiveWeak
