import VolumePaper.PairEndFiveWeakTree12

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node183 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(7/12) ∧ (1/3)≤y ∧ y≤(5/12)) : Covered x y := by
  by_cases mid : x≤(13/24)
  · apply node184 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node187 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf189 : Leaf := ⟨⟨5000000000,5416666667⟩,⟨4166666666,5000000000⟩,⟨5860080389,6944445445⟩,![0,5,-4],false⟩
theorem good189 : good leaf189=true := by decide +kernel
theorem node189 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(13/24) ∧ (5/12)≤y ∧ y≤(1/2)) : Covered x y := by
  refine ⟨leaf189,good189,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf189] <;> constructor <;> linarith

def leaf190 : Leaf := ⟨⟨5416666666,5833333334⟩,⟨4166666666,4583333334⟩,⟨6337382314,7222223223⟩,![5,0,-4],true⟩
theorem good190 : good leaf190=true := by decide +kernel
theorem node190 (x y : ℝ) (H : Domain x y) (p : (13/24)≤x ∧ x≤(7/12) ∧ (5/12)≤y ∧ y≤(1/2)) : Covered x y := by
  refine ⟨leaf190,good190,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf190] <;> constructor <;> linarith

theorem node188 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(7/12) ∧ (5/12)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(13/24)
  · apply node189 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node190 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node182 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(7/12) ∧ (1/3)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : y≤(5/12)
  · apply node183 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node188 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf191 : Leaf := ⟨⟨5833333333,6666666667⟩,⟨3333333333,4166666667⟩,⟨6470211414,7777778778⟩,![0,5,-4],false⟩
theorem good191 : good leaf191=true := by decide +kernel
theorem node191 (x y : ℝ) (H : Domain x y) (p : (7/12)≤x ∧ x≤(2/3) ∧ (1/3)≤y ∧ y≤(1/2)) : Covered x y := by
  refine ⟨leaf191,good191,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf191] <;> constructor <;> linarith

theorem node181 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(2/3) ∧ (1/3)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(7/12)
  · apply node182 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node191 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node163 (x y : ℝ) (H : Domain x y) (p : (1/2)≤x ∧ x≤(2/3) ∧ (1/6)≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : y≤(1/3)
  · apply node164 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node181 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node1 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(2/3) ∧ 0≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(1/2)
  · apply node2 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node163 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf195 : Leaf := ⟨⟨6666666666,7500000000⟩,⟨1250000000,2083333334⟩,⟨6851837678,8333334334⟩,![5,0,-4],true⟩
theorem good195 : good leaf195=true := by decide +kernel
theorem node195 (x y : ℝ) (H : Domain x y) (p : (2/3)≤x ∧ x≤(3/4) ∧ (1/12)≤y ∧ y≤(5/24)) : Covered x y := by
  refine ⟨leaf195,good195,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf195] <;> constructor <;> linarith

def leaf196 : Leaf := ⟨⟨7500000000,8333333334⟩,⟨833333333,2083333334⟩,⟨7416986642,8888889889⟩,![5,0,-4],true⟩
theorem good196 : good leaf196=true := by decide +kernel
theorem node196 (x y : ℝ) (H : Domain x y) (p : (3/4)≤x ∧ x≤(5/6) ∧ (1/12)≤y ∧ y≤(5/24)) : Covered x y := by
  refine ⟨leaf196,good196,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf196] <;> constructor <;> linarith

theorem node194 (x y : ℝ) (H : Domain x y) (p : (2/3)≤x ∧ x≤(5/6) ∧ (1/12)≤y ∧ y≤(5/24)) : Covered x y := by
  by_cases mid : x≤(3/4)
  · apply node195 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node196 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf198 : Leaf := ⟨⟨6666666666,7500000000⟩,⟨2083333333,3333333334⟩,⟨6974901600,8333334334⟩,![5,0,-4],true⟩
theorem good198 : good leaf198=true := by decide +kernel
theorem node198 (x y : ℝ) (H : Domain x y) (p : (2/3)≤x ∧ x≤(3/4) ∧ (5/24)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf198,good198,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf198] <;> constructor <;> linarith

def leaf199 : Leaf := ⟨⟨7500000000,8333333334⟩,⟨2083333333,2500000000⟩,⟨7898264048,8888889889⟩,![5,0,-4],true⟩
theorem good199 : good leaf199=true := by decide +kernel
theorem node199 (x y : ℝ) (H : Domain x y) (p : (3/4)≤x ∧ x≤(5/6) ∧ (5/24)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf199,good199,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf199] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
