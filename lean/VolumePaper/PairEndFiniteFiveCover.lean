import VolumePaper.PairEndFiniteFiveMoments
import VolumePaper.PairEndFiniteFiveLower
import VolumePaper.PairEndFiniteFiveFloors
import VolumePaper.PairEndFiniteNewtonPhysical

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

def fiveBounds (d : ℕ) (B : Box) (f0 f1 : ℤ) : Bounds :=
  let q := fiveMoments d B f0
  let low := fiveLow B f1
  {bounds B with
    ul := q.lower
    low := low
    absolute := updiv (mu (blockFactor (d+3)) (absoluteQuot B q)) 3+1000
    relative := updiv (mu (blockFactor (d+3)) (newtonQuot B q low)) 9+1000}

def fivePass (d : ℕ) (B : Box) (f0 f1 : ℤ) (mark : Mark) : Bool :=
  let N := d+3
  let b := fiveBounds d B f0 f1
  let target := min b.relative b.absolute
  let g := fiveFloor N B f1
  match mark with
  | .empty => decide (B.a1<B.a0 ∨ B.j1<B.j0)
  | .four => false
  | .deleteRel => decide (b.relative≤2*rd (B.b0+b.ul) (B.b0+S))
  | .deleteAbs => decide (b.absolute≤2*rd (B.b0+b.low) (B.b0+S))
  | .tiltAbs i => tilt B b i false
  | .tiltRel i => tilt B b i true
  | .symmetric z =>
    let x := S+z-g
    cubic N B z g && decide (target≤B.b0+b.miss ∧
      target≤S+md (max 0 (B.b0-B.a1)) (rd x (B.b0+x)+rd g (B.b0+g)))
  | .determinant z =>
    let eta1 := S+updiv (S+2*B.a1) 3
    cubic N B z g && decide (target≤B.b0+b.miss ∧ mu B.h1 (max 0 (eta1+2*B.a1-B.b0))≤B.b0) &&
      detEnd B g (S+z) target && detEnd B g eta1 target
  | mark => passTargets B b.relative b.absolute mark


end VolumePaper.PairEnd.DirectCover.FiniteCompact
