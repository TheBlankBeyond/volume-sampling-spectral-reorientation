import VolumePaper.PairEndFiveWeakTree10

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def leaf162 : Leaf := ⟨⟨4791666666,5000000000⟩,⟨4687500000,5000000000⟩,⟨5807973636,6505624982⟩,![0,5,-4],false⟩
theorem good162 : good leaf162=true := by decide +kernel
theorem node162 (x y : ℝ) (H : Domain x y) (p : (23/48)≤x ∧ x≤(1/2) ∧ (15/32)≤y ∧ y≤(1/2)) : Covered x y := by
  refine ⟨leaf162,good162,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf162] <;> constructor <;> linarith

theorem node160 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (15/32)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(23/48)
  · apply node161 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node162 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node156 (x y : ℝ) (H : Domain x y) (p : (11/24)≤x ∧ x≤(1/2) ∧ (7/16)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : y≤(15/32)
  · apply node157 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node160 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node152 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(1/2) ∧ (7/16)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(11/24)
  · apply node153 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node156 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node136 (x y : ℝ) (H : Domain x y) (p : (5/12)≤x ∧ x≤(1/2) ∧ (3/8)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : y≤(7/16)
  · apply node137 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node152 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node122 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(1/2) ∧ (3/8)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(5/12)
  · apply node123 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node136 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node2 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(1/2) ∧ (1/6)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : y≤(3/8)
  · apply node3 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node122 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf167 : Leaf := ⟨⟨5000000000,5416666667⟩,⟨2291666666,2708333334⟩,⟨6101132897,6944445445⟩,![5,0,-4],false⟩
theorem good167 : good leaf167=true := by decide +kernel
theorem node167 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (5/24)≤y ∧ y≤(13/48)) : Covered x y := by
  refine ⟨leaf167,good167,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf167] <;> constructor <;> linarith

def leaf168 : Leaf := ⟨⟨5416666666,5833333334⟩,⟨2083333333,2708333334⟩,⟨6318304134,7222223223⟩,![5,0,-4],false⟩
theorem good168 : good leaf168=true := by decide +kernel
theorem node168 (x y : ℝ) (H : Domain x y) (p : (13/24)≤x ∧ x≤(7/12) ∧ (5/24)≤y ∧ y≤(13/48)) : Covered x y := by
  refine ⟨leaf168,good168,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf168] <;> constructor <;> linarith

theorem node166 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(7/12) ∧ (5/24)≤y ∧ y≤(13/48)) : Covered x y := by
  by_cases mid : x≤(13/24)
  · apply node167 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node168 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf171 : Leaf := ⟨⟨5000000000,5416666667⟩,⟨2708333333,3020833334⟩,⟨6125977827,6944445445⟩,![5,0,-4],false⟩
theorem good171 : good leaf171=true := by decide +kernel
theorem node171 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (13/48)≤y ∧ y≤(29/96)) : Covered x y := by
  refine ⟨leaf171,good171,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf171] <;> constructor <;> linarith

def leaf172 : Leaf := ⟨⟨5000000000,5416666667⟩,⟨3020833333,3333333334⟩,⟨6101132897,6944445445⟩,![5,0,-4],false⟩
theorem good172 : good leaf172=true := by decide +kernel
theorem node172 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (29/96)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf172,good172,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf172] <;> constructor <;> linarith

theorem node170 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (13/48)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(29/96)
  · apply node171 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node172 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf173 : Leaf := ⟨⟨5416666666,5833333334⟩,⟨2708333333,3333333334⟩,⟨6275101049,7222223223⟩,![0,5,-4],false⟩
theorem good173 : good leaf173=true := by decide +kernel
theorem node173 (x y : ℝ) (H : Domain x y) (p : (13/24)≤x ∧ x≤(7/12) ∧ (13/48)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf173,good173,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf173] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
