import VolumePaper.PairEndCoverSemantic
import VolumePaper.PairEndProfile
import VolumePaper.PairEndMoments

namespace VolumePaper.PairEnd.Cover

/-- Unconditional real scalar certificate for the full four-parameter
inverse-cover domain, with exact denominator-cleared strict block comparisons. -/
theorem inverse_four_parameter_merits (x : Point) (e : ℝ) (h : PhysicalProfile x e) :
    RealMerits x e := by
  obtain ⟨b,m,hb,hm⟩ := SemanticData.real_predicate_partition x h.aRange h.tRange h.lRange h.zRange
  exact real_merits_of_leaf x e h b m hb hm

/-- Physical core weights, reserve mass, and the normalized second pair mass
suffice as coordinates. All ratios in the block test have been cleared. -/
theorem inverse_core_mass_alternatives {a b c t w e : ℝ} (ha : 1/3≤a ∧ a≤2/3)
    (hc : 0≤c) (hcb : c≤b) (hba : b≤a) (ht : 0≤t)
    (hw : 0≤w ∧ w≤t) (hs : a+b+c+t=1) (he : 0≤e ∧ e≤1)
    (hm : 1-a^2-b^2-c^2-w*min c w≤2*e) :
    3 * e > 1 ∨ 3 * e > 2 * (1 - a) ∨
      (∃ j : ℕ, 16 ≤ j ∧ j ≤ 64 ∧
        BlockMerits a t (1-t) w (t-w) (a*(b+c)+b*c) e ((j:ℝ)/16)) := by
  obtain ⟨x,h,hx,hy,hw',hb',hc'⟩ := make_profile ha hc hcb hba ht hw hs he hm
  have hf := inverse_four_parameter_merits x e h
  dsimp only [RealMerits] at hf
  have hr : x.t*(1-x.z)=t-w := by linarith only [hy,hw']
  have hbc : 1-x.t-x.a=b+c := by linarith only [hs,hy,hx]
  rw [hb',hc',hr,hw',hbc,hx,hy] at hf
  exact hf

end VolumePaper.PairEnd.Cover

