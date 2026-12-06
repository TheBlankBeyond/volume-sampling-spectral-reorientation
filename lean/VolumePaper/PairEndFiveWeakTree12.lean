import VolumePaper.PairEndFiveWeakTree11

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node169 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(7/12) ∧ (13/48)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(13/24)
  · apply node170 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node173 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node165 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(7/12) ∧ (1/6)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(13/48)
  · apply node166 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node169 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf176 : Leaf := ⟨⟨5833333333,6250000000⟩,⟨1875000000,2500000000⟩,⟨6614988414,7500001000⟩,![5,0,-4],true⟩
theorem good176 : good leaf176=true := by decide +kernel
theorem node176 (x y : ℝ) (H : Domain x y) (p : (7/12)≤x ∧ x≤(5/8) ∧ (1/6)≤y ∧ y≤(1/4)) : Covered x y := by
  refine ⟨leaf176,good176,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf176] <;> constructor <;> linarith

def leaf177 : Leaf := ⟨⟨6250000000,6666666667⟩,⟨1666666666,2500000000⟩,⟨6818700922,7777778778⟩,![5,0,-4],true⟩
theorem good177 : good leaf177=true := by decide +kernel
theorem node177 (x y : ℝ) (H : Domain x y) (p : (5/8)≤x ∧ x≤(2/3) ∧ (1/6)≤y ∧ y≤(1/4)) : Covered x y := by
  refine ⟨leaf177,good177,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf177] <;> constructor <;> linarith

theorem node175 (x y : ℝ) (H : Domain x y) (p : (7/12)≤x ∧ x≤(2/3) ∧ (1/6)≤y ∧ y≤(1/4)) : Covered x y := by
  by_cases mid : x≤(5/8)
  · apply node176 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node177 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf179 : Leaf := ⟨⟨5833333333,6250000000⟩,⟨2500000000,3333333334⟩,⟨6476156158,7500001000⟩,![5,0,-4],true⟩
theorem good179 : good leaf179=true := by decide +kernel
theorem node179 (x y : ℝ) (H : Domain x y) (p : (7/12)≤x ∧ x≤(5/8) ∧ (1/4)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf179,good179,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf179] <;> constructor <;> linarith

def leaf180 : Leaf := ⟨⟨6250000000,6666666667⟩,⟨2500000000,3333333334⟩,⟨6742279051,7777778778⟩,![5,0,-4],true⟩
theorem good180 : good leaf180=true := by decide +kernel
theorem node180 (x y : ℝ) (H : Domain x y) (p : (5/8)≤x ∧ x≤(2/3) ∧ (1/4)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf180,good180,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf180] <;> constructor <;> linarith

theorem node178 (x y : ℝ) (H : Domain x y) (p : (7/12)≤x ∧ x≤(2/3) ∧ (1/4)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(5/8)
  · apply node179 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node180 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node174 (x y : ℝ) (H : Domain x y) (p : (7/12)≤x ∧ x≤(2/3) ∧ (1/6)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(1/4)
  · apply node175 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node178 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node164 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(2/3) ∧ (1/6)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(7/12)
  · apply node165 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node174 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf185 : Leaf := ⟨⟨5000000000,5416666667⟩,⟨3333333333,3750000000⟩,⟨6017346797,6944445445⟩,![0,5,-4],false⟩
theorem good185 : good leaf185=true := by decide +kernel
theorem node185 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (1/3)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf185,good185,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf185] <;> constructor <;> linarith

def leaf186 : Leaf := ⟨⟨5000000000,5416666667⟩,⟨3750000000,4166666667⟩,⟨5949207363,6944445445⟩,![0,5,-4],false⟩
theorem good186 : good leaf186=true := by decide +kernel
theorem node186 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (3/8)≤y ∧ y≤(5/12)) : Covered x y := by
  refine ⟨leaf186,good186,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf186] <;> constructor <;> linarith

theorem node184 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (1/3)≤y ∧ y≤(5/12)) : Covered x y := by
  by_cases mid : y≤(3/8)
  · apply node185 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node186 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf187 : Leaf := ⟨⟨5416666666,5833333334⟩,⟨3333333333,4166666667⟩,⟨6083244277,7222223223⟩,![0,5,-4],false⟩
theorem good187 : good leaf187=true := by decide +kernel
theorem node187 (x y : ℝ) (H : Domain x y) (p : (13/24)≤x ∧ x≤(7/12) ∧ (1/3)≤y ∧ y≤(5/12)) : Covered x y := by
  refine ⟨leaf187,good187,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf187] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
