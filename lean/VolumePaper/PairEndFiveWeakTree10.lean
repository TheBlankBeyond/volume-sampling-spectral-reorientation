import VolumePaper.PairEndFiveWeakTree09

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def leaf148 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨3750000000,4062500000⟩,⟨6005605055,6666667667⟩,![5,0,-4],false⟩
theorem good148 : good leaf148=true := by decide +kernel
theorem node148 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (3/8)≤y ∧ y≤(13/32)) : Covered x y := by
  refine ⟨leaf148,good148,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf148] <;> constructor <;> linarith

theorem node146 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (3/8)≤y ∧ y≤(13/32)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node147 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node148 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf150 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨4062500000,4375000000⟩,⟨5814252613,6487674447⟩,![0,5,-4],false⟩
theorem good150 : good leaf150=true := by decide +kernel
theorem node150 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (13/32)≤y ∧ y≤(7/16)) : Covered x y := by
  refine ⟨leaf150,good150,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf150] <;> constructor <;> linarith

def leaf151 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨4062500000,4375000000⟩,⟨5951566888,6630222904⟩,![0,5,-4],false⟩
theorem good151 : good leaf151=true := by decide +kernel
theorem node151 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (13/32)≤y ∧ y≤(7/16)) : Covered x y := by
  refine ⟨leaf151,good151,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf151] <;> constructor <;> linarith

theorem node149 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (13/32)≤y ∧ y≤(7/16)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node150 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node151 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node145 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (3/8)≤y ∧ y≤(7/16)) : Covered x y := by
  by_cases mid : y≤(13/32)
  · apply node146 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node149 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node137 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(1/2) ∧ (3/8)≤y ∧ y≤(7/16)) : Covered x y := by
  by_cases mid : x≤(11/24)
  · apply node138 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node145 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf154 : Leaf := ⟨⟨4166666666,4375000000⟩,⟨4375000000,4375000000⟩,⟨5624614624,6052226456⟩,![0,5,-4],false⟩
theorem good154 : good leaf154=true := by decide +kernel
theorem node154 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(7/16) ∧ (7/16)≤y ∧ y≤(11/24)) : Covered x y := by
  refine ⟨leaf154,good154,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf154] <;> constructor <;> linarith

def leaf155 : Leaf := ⟨⟨4375000000,4583333334⟩,⟨4375000000,4583333334⟩,⟨5666984884,6260688411⟩,![0,5,-4],false⟩
theorem good155 : good leaf155=true := by decide +kernel
theorem node155 (x y : ℝ) (H : Domain x y) (p : (7/16)≤x ∧ x≤(11/24) ∧ (7/16)≤y ∧ y≤(11/24)) : Covered x y := by
  refine ⟨leaf155,good155,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf155] <;> constructor <;> linarith

theorem node153 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(11/24) ∧ (7/16)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(7/16)
  · apply node154 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node155 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf158 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨4375000000,4687500000⟩,⟨5752172140,6434133681⟩,![0,5,-4],false⟩
theorem good158 : good leaf158=true := by decide +kernel
theorem node158 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (7/16)≤y ∧ y≤(15/32)) : Covered x y := by
  refine ⟨leaf158,good158,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf158] <;> constructor <;> linarith

def leaf159 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨4375000000,4687500000⟩,⟨5885861559,6573366629⟩,![0,5,-4],false⟩
theorem good159 : good leaf159=true := by decide +kernel
theorem node159 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (7/16)≤y ∧ y≤(15/32)) : Covered x y := by
  refine ⟨leaf159,good159,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf159] <;> constructor <;> linarith

theorem node157 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (7/16)≤y ∧ y≤(15/32)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node158 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node159 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf161 : Leaf := ⟨⟨4583333333,4791666667⟩,⟨4687500000,4791666667⟩,⟨5787579534,6309138121⟩,![0,5,-4],false⟩
theorem good161 : good leaf161=true := by decide +kernel
theorem node161 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(23/48) ∧ (15/32)≤y ∧ y≤(1/2)) : Covered x y := by
  refine ⟨leaf161,good161,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf161] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
