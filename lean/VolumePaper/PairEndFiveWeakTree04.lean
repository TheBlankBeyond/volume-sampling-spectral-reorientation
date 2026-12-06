import VolumePaper.PairEndFiveWeakTree03

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node60 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (11/32)≤y ∧ y≤(23/64)) : Covered x y := by
  by_cases mid : x≤(35/96)
  · apply node61 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node64 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf66 : Leaf := ⟨⟨3541666666,3645833334⟩,⟨3593750000,3645833334⟩,⟨5289452119,5532710733⟩,![0,5,-4],false⟩
theorem good66 : good leaf66=true := by decide +kernel
theorem node66 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(35/96) ∧ (23/64)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf66,good66,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf66] <;> constructor <;> linarith

def leaf67 : Leaf := ⟨⟨3645833333,3750000000⟩,⟨3593750000,3750000000⟩,⟨5331047592,5650229486⟩,![0,5,-4],false⟩
theorem good67 : good leaf67=true := by decide +kernel
theorem node67 (x y : ℝ) (H : Domain x y) (p : (35/96)≤x ∧ x≤(3/8) ∧ (23/64)≤y ∧ y≤(3/8)) : Covered x y := by
  refine ⟨leaf67,good67,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf67] <;> constructor <;> linarith

theorem node65 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (23/64)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(35/96)
  · apply node66 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node67 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node59 (x y : ℝ) (H : Domain x y) (p : (17/48)≤x ∧ x≤(3/8) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(23/64)
  · apply node60 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node65 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node51 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(3/8) ∧ (11/32)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : x≤(17/48)
  · apply node52 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node59 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node5 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤(3/8) ∧ (7/24)≤y ∧ y≤(3/8)) : Covered x y := by
  by_cases mid : y≤(11/32)
  · apply node6 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node51 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf72 : Leaf := ⟨⟨3750000000,3854166667⟩,⟨3072916666,3177083334⟩,⟨5449154122,5728222536⟩,![5,0,-4],false⟩
theorem good72 : good leaf72=true := by decide +kernel
theorem node72 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(37/96) ∧ (29/96)≤y ∧ y≤(61/192)) : Covered x y := by
  refine ⟨leaf72,good72,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf72] <;> constructor <;> linarith

def leaf73 : Leaf := ⟨⟨3854166666,3958333334⟩,⟨3020833333,3177083334⟩,⟨5513053355,5830697226⟩,![5,0,-4],false⟩
theorem good73 : good leaf73=true := by decide +kernel
theorem node73 (x y : ℝ) (H : Domain x y) (p : (37/96)≤x ∧ x≤(19/48) ∧ (29/96)≤y ∧ y≤(61/192)) : Covered x y := by
  refine ⟨leaf73,good73,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf73] <;> constructor <;> linarith

theorem node71 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (29/96)≤y ∧ y≤(61/192)) : Covered x y := by
  by_cases mid : x≤(37/96)
  · apply node72 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node73 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf75 : Leaf := ⟨⟨3750000000,3854166667⟩,⟨3177083333,3333333334⟩,⟨5428764043,5746232303⟩,![5,0,-4],false⟩
theorem good75 : good leaf75=true := by decide +kernel
theorem node75 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(37/96) ∧ (61/192)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf75,good75,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf75] <;> constructor <;> linarith

def leaf76 : Leaf := ⟨⟨3854166666,3958333334⟩,⟨3177083333,3333333334⟩,⟨5510445354,5829026135⟩,![5,0,-4],false⟩
theorem good76 : good leaf76=true := by decide +kernel
theorem node76 (x y : ℝ) (H : Domain x y) (p : (37/96)≤x ∧ x≤(19/48) ∧ (61/192)≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf76,good76,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf76] <;> constructor <;> linarith

theorem node74 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (61/192)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(37/96)
  · apply node75 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node76 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node70 (x y : ℝ) (H : Domain x y) (p : (3/8)≤x ∧ x≤(19/48) ∧ (7/24)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(61/192)
  · apply node71 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node74 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end VolumePaper.PairEnd.FiveWeak
