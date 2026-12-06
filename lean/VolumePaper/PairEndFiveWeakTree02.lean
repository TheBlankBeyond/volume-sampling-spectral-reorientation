import VolumePaper.PairEndFiveWeakTree01

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node7 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(17/48) ∧ (5/16)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : x≤(11/32)
  · apply node8 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node25 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf39 : Leaf := ⟨⟨3541666666,3593750000⟩,⟨3203125000,3281250000⟩,⟨5319968430,5477417665⟩,![5,0,-4],false⟩
theorem good39 : good leaf39=true := by decide +kernel
theorem node39 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(23/64) ∧ (61/192)≤y ∧ y≤(21/64)) : Covered x y := by
  refine ⟨leaf39,good39,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf39] <;> constructor <;> linarith

def leaf40 : Leaf := ⟨⟨3593750000,3645833334⟩,⟨3177083333,3281250000⟩,⟨5352989552,5529258209⟩,![5,0,-4],false⟩
theorem good40 : good leaf40=true := by decide +kernel
theorem node40 (x y : ℝ) (H : Domain x y) (p : (23/64)≤x ∧ x≤(35/96) ∧ (61/192)≤y ∧ y≤(21/64)) : Covered x y := by
  refine ⟨leaf40,good40,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf40] <;> constructor <;> linarith

theorem node38 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (5/16)≤y ∧ y≤(21/64)) : Covered x y := by
  by_cases mid : x≤(23/64)
  · apply node39 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node40 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf42 : Leaf := ⟨⟨3645833333,3750000000⟩,⟨3125000000,3203125000⟩,⟨5374903647,5625317352⟩,![5,0,-4],false⟩
theorem good42 : good leaf42=true := by decide +kernel
theorem node42 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (5/16)≤y ∧ y≤(41/128)) : Covered x y := by
  refine ⟨leaf42,good42,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf42] <;> constructor <;> linarith

def leaf43 : Leaf := ⟨⟨3645833333,3750000000⟩,⟨3203125000,3281250000⟩,⟨5374255744,5634479331⟩,![5,0,-4],false⟩
theorem good43 : good leaf43=true := by decide +kernel
theorem node43 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (41/128)≤y ∧ y≤(21/64)) : Covered x y := by
  refine ⟨leaf43,good43,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf43] <;> constructor <;> linarith

theorem node41 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (5/16)≤y ∧ y≤(21/64)) : Covered x y := by
  by_cases mid : y≤(41/128)
  · apply node42 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node43 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node37 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (5/16)≤y ∧ y≤(21/64)) : Covered x y := by
  by_cases mid : x≤(35/96)
  · apply node38 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node41 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf47 : Leaf := ⟨⟨3541666666,3593750000⟩,⟨3281250000,3359375000⟩,⟨5319322614,5476995515⟩,![5,0,-4],false⟩
theorem good47 : good leaf47=true := by decide +kernel
theorem node47 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(23/64) ∧ (21/64)≤y ∧ y≤(43/128)) : Covered x y := by
  refine ⟨leaf47,good47,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf47] <;> constructor <;> linarith

def leaf48 : Leaf := ⟨⟨3593750000,3645833334⟩,⟨3281250000,3359375000⟩,⟨5361324070,5519278603⟩,![5,0,-4],false⟩
theorem good48 : good leaf48=true := by decide +kernel
theorem node48 (x y : ℝ) (H : Domain x y) (p : (23/64)≤x ∧ x≤(35/96) ∧ (21/64)≤y ∧ y≤(43/128)) : Covered x y := by
  refine ⟨leaf48,good48,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf48] <;> constructor <;> linarith

theorem node46 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (21/64)≤y ∧ y≤(43/128)) : Covered x y := by
  by_cases mid : x≤(23/64)
  · apply node47 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node48 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf49 : Leaf := ⟨⟨3541666666,3645833334⟩,⟨3359375000,3437500000⟩,⟨5288011847,5548456120⟩,![0,5,-4],false⟩
theorem good49 : good leaf49=true := by decide +kernel
theorem node49 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (43/128)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf49,good49,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf49] <;> constructor <;> linarith

theorem node45 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (21/64)≤y ∧ y≤(11/32)) : Covered x y := by
  by_cases mid : y≤(43/128)
  · apply node46 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node49 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf50 : Leaf := ⟨⟨3645833333,3750000000⟩,⟨3281250000,3437500000⟩,⟨5344123585,5661115455⟩,![0,5,-4],false⟩
theorem good50 : good leaf50=true := by decide +kernel
theorem node50 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (21/64)≤y ∧ y≤(11/32)) : Covered x y := by
  refine ⟨leaf50,good50,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf50] <;> constructor <;> linarith

end VolumePaper.PairEnd.FiveWeak
