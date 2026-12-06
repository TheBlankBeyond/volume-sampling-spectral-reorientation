import VolumePaper.PairEndFiveGroupedAnalyticRaw
import VolumePaper.PairEndFiveGroupedAnalyticTargets

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.Raw

def box (B : Box) : FiveSpectral.Box :=
  ⟨⟨B.b.lo,B.b.hi⟩,⟨B.h.lo,B.h.hi⟩,⟨B.a.lo,B.a.hi⟩,⟨B.j.lo,B.j.hi⟩,⟨B.f.lo,B.f.hi⟩⟩

theorem agreement (B : Box) (third angle : Bool) (coeff : ℚ) (k K : ℤ) :
    (pass B angle k K && targetCheck B third coeff K)=
      FiveGroupedAnalytic.accept (box B) third angle coeff k K := rfl

end VolumePaper.PairEnd.FiveGroupedAnalytic.Raw
