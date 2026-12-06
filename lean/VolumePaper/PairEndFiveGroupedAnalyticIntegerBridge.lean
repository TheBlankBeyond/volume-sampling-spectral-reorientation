import VolumePaper.PairEndFiveGroupedAnalyticIntegerSound
import VolumePaper.PairEndFiveAnalyticTargets

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget

def rawBox (B : FiveSpectral.Box) : Raw.Box :=
  ⟨⟨B.b.lo,B.b.hi⟩,⟨B.h.lo,B.h.hi⟩,⟨B.a.lo,B.a.hi⟩,⟨B.j.lo,B.j.hi⟩,⟨B.f.lo,B.f.hi⟩⟩

def check (B : FiveSpectral.Box) (third : Bool) (m n K : ℤ) : Bool :=
  capCheck (rawBox B) third m n K

theorem check_sound (B : FiveSpectral.Box) (third : Bool) (m n K : ℤ)
    (ok : check B third m n K=true) : FiveSpectral.targetCheck B third ((m:ℚ)/n) K=true :=
  capCheck_sound (rawBox B) third m n K ok

end VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget
