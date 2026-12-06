import VolumePaper.PairEndFiveWeakTree08

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node130 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (3/8)≤y ∧ y≤(5/12)) : Covered x y := by
  by_cases mid : x≤(37/96)
  · apply node131 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node132 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf134 : Leaf := ⟨⟨3958333333,4166666667⟩,⟨3750000000,3958333334⟩,⟨5469079507,6041806372⟩,![0,5,-4],false⟩
theorem good134 : good leaf134=true := by decide +kernel
theorem node134 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (3/8)≤y ∧ y≤(19/48)) : Covered x y := by
  refine ⟨leaf134,good134,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf134] <;> constructor <;> linarith

def leaf135 : Leaf := ⟨⟨3958333333,4166666667⟩,⟨3958333333,4166666667⟩,⟨5445336817,6021792026⟩,![0,5,-4],false⟩
theorem good135 : good leaf135=true := by decide +kernel
theorem node135 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (19/48)≤y ∧ y≤(5/12)) : Covered x y := by
  refine ⟨leaf135,good135,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf135] <;> constructor <;> linarith

theorem node133 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (3/8)≤y ∧ y≤(5/12)) : Covered x y := by
  by_cases mid : y≤(19/48)
  · apply node134 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node135 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node129 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(5/12) ∧ (3/8)≤y ∧ y≤(5/12)) : Covered x y := by
  by_cases mid : x≤(19/48)
  · apply node130 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node133 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node123 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(5/12) ∧ (3/8)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(3/8)
  · apply node124 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node129 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf140 : Leaf := ⟨⟨4166666666,4375000000⟩,⟨3750000000,4062500000⟩,⟨5574653266,6230694236⟩,![0,5,-4],false⟩
theorem good140 : good leaf140=true := by decide +kernel
theorem node140 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(7/16) ∧ (3/8)≤y ∧ y≤(13/32)) : Covered x y := by
  refine ⟨leaf140,good140,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf140] <;> constructor <;> linarith

def leaf141 : Leaf := ⟨⟨4375000000,4583333334⟩,⟨3750000000,4062500000⟩,⟨5721145464,6382184210⟩,![0,5,-4],false⟩
theorem good141 : good leaf141=true := by decide +kernel
theorem node141 (x y : ℝ) (H : Domain x y) (p : (7/16)≤x ∧ x≤(11/24) ∧ (3/8)≤y ∧ y≤(13/32)) : Covered x y := by
  refine ⟨leaf141,good141,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf141] <;> constructor <;> linarith

theorem node139 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (3/8)≤y ∧ y≤(13/32)) : Covered x y := by
  by_cases mid : x≤(7/16)
  · apply node140 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node141 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf143 : Leaf := ⟨⟨4166666666,4375000000⟩,⟨4062500000,4375000000⟩,⟨5531358165,6194217237⟩,![0,5,-4],false⟩
theorem good143 : good leaf143=true := by decide +kernel
theorem node143 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(7/16) ∧ (13/32)≤y ∧ y≤(7/16)) : Covered x y := by
  refine ⟨leaf143,good143,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf143] <;> constructor <;> linarith

def leaf144 : Leaf := ⟨⟨4375000000,4583333334⟩,⟨4062500000,4375000000⟩,⟨5674245400,6342400866⟩,![0,5,-4],false⟩
theorem good144 : good leaf144=true := by decide +kernel
theorem node144 (x y : ℝ) (H : Domain x y) (p : (7/16)≤x ∧ x≤(11/24) ∧ (13/32)≤y ∧ y≤(7/16)) : Covered x y := by
  refine ⟨leaf144,good144,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf144] <;> constructor <;> linarith

theorem node142 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (13/32)≤y ∧ y≤(7/16)) : Covered x y := by
  by_cases mid : x≤(7/16)
  · apply node143 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node144 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node138 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (3/8)≤y ∧ y≤(7/16)) : Covered x y := by
  by_cases mid : y≤(13/32)
  · apply node139 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node142 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf147 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨3750000000,4062500000⟩,⟨5864734171,6527778778⟩,![0,5,-4],false⟩
theorem good147 : good leaf147=true := by decide +kernel
theorem node147 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (3/8)≤y ∧ y≤(13/32)) : Covered x y := by
  refine ⟨leaf147,good147,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf147] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
