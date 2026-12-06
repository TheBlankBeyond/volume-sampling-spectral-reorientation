import VolumePaper.PairEndDirectPassTargets

namespace VolumePaper.PairEnd.DirectCover

def finiteCap (B : Box) : ℤ := min B.a1 (updiv S 22)

/-- Remove the original absolute offset before rescaling the mean bound,
    then add the finite certificate's smaller absolute allowance. -/
def finiteTarget (B : Box) (z : ℤ) : ℤ :=
  updiv (mu (7*S+2*finiteCap B) (z-4500000)) 7 + 1000

namespace Onset

def pass (B : Box) (mark : Mark) : Bool :=
  mark != .four && passTargets B (finiteTarget B (bounds B).relative)
    (finiteTarget B (bounds B).absolute) mark

def check : Tree → Box → Bool
  | .leaf m,B => pass (clip B) m
  | .branch ax L R,B => check L (child (clip B) ax true) && check R (child (clip B) ax false)

end Onset
end VolumePaper.PairEnd.DirectCover
