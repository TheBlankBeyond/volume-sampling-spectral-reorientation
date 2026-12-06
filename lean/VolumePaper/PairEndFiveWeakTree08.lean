import VolumePaper.PairEndFiveWeakTree07

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def leaf120 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨3437500000,3750000000⟩,⟨5904002530,6527778778⟩,![5,0,-4],false⟩
theorem good120 : good leaf120=true := by decide +kernel
theorem node120 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf120,good120,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf120] <;> constructor <;> linarith

def leaf121 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨3437500000,3750000000⟩,⟨6048381148,6666667667⟩,![5,0,-4],false⟩
theorem good121 : good leaf121=true := by decide +kernel
theorem node121 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf121,good121,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf121] <;> constructor <;> linarith

theorem node119 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node120 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node121 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node115 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (5/16)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(11/32)
  · apply node116 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node119 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node107 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(1/2) ∧ (5/16)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(11/24)
  · apply node108 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node115 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node95 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(1/2) ∧ (1/4)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(5/16)
  · apply node96 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node107 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node3 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(1/2) ∧ (1/4)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(5/12)
  · apply node4 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node95 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node125 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(17/48) ∧ (3/8)≤y ∧ y≤(3/8)) : Covered x y := by
  obtain ⟨_,_,o,p1,p2,_,_⟩ := H
  obtain ⟨_,_,_,_⟩ := p
  exfalso
  linarith

theorem node127 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (3/8)≤y ∧ y≤(3/8)) : Covered x y := by
  obtain ⟨_,_,o,p1,p2,_,_⟩ := H
  obtain ⟨_,_,_,_⟩ := p
  exfalso
  linarith

def leaf128 : Leaf := ⟨⟨3645833333,3750000000⟩,⟨3750000000,3750000000⟩,⟨5382239191,5589426713⟩,![5,0,-4],false⟩
theorem good128 : good leaf128=true := by decide +kernel
theorem node128 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (3/8)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf128,good128,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf128] <;> constructor <;> linarith

theorem node126 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (3/8)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(35/96)
  · apply node127 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node128 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node124 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(3/8) ∧ (3/8)≤y ∧ y≤(5/12)) : Covered x y := by
  by_cases mid : x≤(17/48)
  · apply node125 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node126 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf131 : Leaf := ⟨⟨3750000000,3854166667⟩,⟨3750000000,3854166667⟩,⟨5420928342,5704513820⟩,![0,5,-4],false⟩
theorem good131 : good leaf131=true := by decide +kernel
theorem node131 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(37/96) ∧ (3/8)≤y ∧ y≤(19/48)) : Covered x y := by
  refine ⟨leaf131,good131,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf131] <;> constructor <;> linarith

def leaf132 : Leaf := ⟨⟨3854166666,3958333334⟩,⟨3750000000,3958333334⟩,⟨5457060752,5818428057⟩,![0,5,-4],false⟩
theorem good132 : good leaf132=true := by decide +kernel
theorem node132 (x y : ℝ) (H : Domain x y) (p : (37/96)≤x ∧ x≤(19/48) ∧ (3/8)≤y ∧ y≤(19/48)) : Covered x y := by
  refine ⟨leaf132,good132,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf132] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
