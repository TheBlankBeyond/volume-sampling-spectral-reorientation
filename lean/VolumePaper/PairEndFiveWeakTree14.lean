import VolumePaper.PairEndFiveWeakTree13

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.PairEnd.Cover

set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem node197 (x y : ℝ) (H : Domain x y) (p : (2/3)≤x ∧ x≤(5/6) ∧ (5/24)≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : x≤(3/4)
  · apply node198 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node199 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node193 (x y : ℝ) (H : Domain x y) (p : (2/3)≤x ∧ x≤(5/6) ∧ 0≤y ∧ y≤(1/3)) : Covered x y := by
  by_cases mid : y≤(5/24)
  · apply node194 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node197 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

def leaf200 : Leaf := ⟨⟨8333333333,10000000000⟩,⟨0,1666666667⟩,⟨7823110116,10000001000⟩,![5,0,-4],true⟩
theorem good200 : good leaf200=true := by decide +kernel
theorem node200 (x y : ℝ) (H : Domain x y) (p : (5/6)≤x ∧ x≤1 ∧ 0≤y ∧ y≤(1/3)) : Covered x y := by
  refine ⟨leaf200,good200,?_,?_⟩ <;> obtain ⟨_,_,_,_,_,_,_⟩ := H <;> obtain ⟨_,_,_,_⟩ := p <;> norm_num [Holds,Cover.val,Cover.S,leaf200] <;> constructor <;> linarith

theorem node192 (x y : ℝ) (H : Domain x y) (p : (2/3)≤x ∧ x≤1 ∧ 0≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(5/6)
  · apply node193 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node200 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem node0 (x y : ℝ) (H : Domain x y) (p : (1/3)≤x ∧ x≤1 ∧ 0≤y ∧ y≤(1/2)) : Covered x y := by
  by_cases mid : x≤(2/3)
  · apply node1 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · apply node192 x y H
    obtain ⟨_,_,_,_,_,_,_⟩ := H
    obtain ⟨_,_,_,_⟩ := p
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end VolumePaper.PairEnd.FiveWeak
