import VolumePaper.PairEndFiveWeakTree04

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def leaf79 : Leaf := ⟨⟨3958333333,4062500000⟩,⟨2968750000,3125000000⟩,⟨5595287202,5913708689⟩,![5,0,-4],false⟩
theorem good79 : good leaf79=true := by decide +kernel
theorem node79 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(13/32) ∧ (7/24)≤y ∧ y≤(5/16)) : Covered x y := by
  refine ⟨leaf79,good79,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf79] <;> constructor <;> linarith

def leaf80 : Leaf := ⟨⟨4062500000,4166666667⟩,⟨2916666666,3125000000⟩,⟨5657525776,6015277462⟩,![5,0,-4],false⟩
theorem good80 : good leaf80=true := by decide +kernel
theorem node80 (x y : ℝ) (H : Domain x y) (p : (13/32)≤x ∧ x≤(5/12) ∧ (7/24)≤y ∧ y≤(5/16)) : Covered x y := by
  refine ⟨leaf80,good80,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf80] <;> constructor <;> linarith

theorem node78 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (7/24)≤y ∧ y≤(5/16)) : Covered x y := by
  by_cases mid : x≤(13/32)
  · apply node79 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node80 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf82 : Leaf := ⟨⟨3958333333,4062500000⟩,⟨3125000000,3333333334⟩,⟨5572939111,5930650713⟩,![5,0,-4],false⟩
theorem good82 : good leaf82=true := by decide +kernel
theorem node82 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(13/32) ∧ (5/16)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf82,good82,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf82] <;> constructor <;> linarith

def leaf83 : Leaf := ⟨⟨4062500000,4166666667⟩,⟨3125000000,3333333334⟩,⟨5652874974,6011953907⟩,![5,0,-4],false⟩
theorem good83 : good leaf83=true := by decide +kernel
theorem node83 (x y : ℝ) (H : Domain x y) (p : (13/32)≤x ∧ x≤(5/12) ∧ (5/16)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf83,good83,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf83] <;> constructor <;> linarith

theorem node81 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (5/16)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(13/32)
  · apply node82 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node83 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node77 (x y : ℝ) (H : Domain x y) (p : (19/48)≤x ∧ x≤(5/12) ∧ (7/24)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(5/16)
  · apply node78 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node81 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node69 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(5/12) ∧ (7/24)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(19/48)
  · apply node70 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node77 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf87 : Leaf := ⟨⟨3750000000,3854166667⟩,⟨3333333333,3541666667⟩,⟨5404628856,5760974990⟩,![0,5,-4],false⟩
theorem good87 : good leaf87=true := by decide +kernel
theorem node87 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(37/96) ∧ (1/3)≤y ∧ y≤(17/48)) : Covered x y := by
  refine ⟨leaf87,good87,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf87] <;> constructor <;> linarith

def leaf88 : Leaf := ⟨⟨3854166666,3958333334⟩,⟨3333333333,3541666667⟩,⟨5485150931,5842932048⟩,![5,0,-4],false⟩
theorem good88 : good leaf88=true := by decide +kernel
theorem node88 (x y : ℝ) (H : Domain x y) (p : (37/96)≤x ∧ x≤(19/48) ∧ (1/3)≤y ∧ y≤(17/48)) : Covered x y := by
  refine ⟨leaf88,good88,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf88] <;> constructor <;> linarith

theorem node86 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (1/3)≤y ∧ y≤(17/48)) : Covered x y := by
  by_cases mid : x≤(37/96)
  · apply node87 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node88 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf90 : Leaf := ⟨⟨3750000000,3854166667⟩,⟨3541666666,3750000000⟩,⟨5394116385,5752079742⟩,![0,5,-4],false⟩
theorem good90 : good leaf90=true := by decide +kernel
theorem node90 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(37/96) ∧ (17/48)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf90,good90,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf90] <;> constructor <;> linarith

def leaf91 : Leaf := ⟨⟨3854166666,3958333334⟩,⟨3541666666,3750000000⟩,⟨5473469687,5832924279⟩,![0,5,-4],false⟩
theorem good91 : good leaf91=true := by decide +kernel
theorem node91 (x y : ℝ) (H : Domain x y) (p : (37/96)≤x ∧ x≤(19/48) ∧ (17/48)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf91,good91,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf91] <;> constructor <;> linarith

theorem node89 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (17/48)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(37/96)
  · apply node90 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node91 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end VolumePaper.PairEnd.FiveWeak
