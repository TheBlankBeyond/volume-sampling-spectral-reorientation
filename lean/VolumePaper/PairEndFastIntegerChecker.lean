import VolumePaper.PairEndIntegerWaterMoments
import VolumePaper.PairEndFiniteFiveJoin

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

def integralFiveBounds (d : ℕ) (B : Box) (f0 f1 : ℤ) : Bounds :=
  let q := integralFiveMoments d B f0
  let low := fiveLow B f1
  {bounds B with
    ul := q.lower
    low := low
    absolute := updiv (mu (blockFactor (d+3)) (absoluteQuot B q)) 3+1000
    relative := updiv (mu (blockFactor (d+3)) (newtonQuot B q low)) 9+1000}

def integralFivePass (d : ℕ) (B : Box) (f0 f1 : ℤ) (mark : Mark) : Bool :=
  let N := d+3
  let b := integralFiveBounds d B f0 f1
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


theorem integral_five_bounds_eq (d : ℕ) (hd : 0<d) (B : Box) (f0 f1 : ℤ) :
    integralFiveBounds d B f0 f1=fiveBounds d B f0 f1 := by
  simp only [integralFiveBounds,fiveBounds,integral_five_moments_eq d hd]

theorem integral_five_pass_eq (d : ℕ) (hd : 0<d) (B : Box) (f0 f1 : ℤ) (k : Mark) :
    integralFivePass d B f0 f1 k=fivePass d B f0 f1 k := by
  cases k <;> simp only [integralFivePass,fivePass,integral_five_bounds_eq d hd]

def integralFiveCheck (d : ℕ) : FiveTree→FiveBox→Bool
  | .empty,B => fiveCheck d .empty B
  | .ordinary k,B => fiveCheck d (.ordinary k) B
  | .water k,B =>
    let X := fiveClip d B
    let b := X.base
    k != .empty && decide (0<md b.b1 (b.b1+S)+md b.h0 (b.b1+(integralFiveMoments d b X.f0).lower)) &&
      integralFivePass d b X.f0 X.f1 k
  | .branch ax l r,B =>
    let X := fiveClip d B
    integralFiveCheck d l (fiveChild X ax true) && integralFiveCheck d r (fiveChild X ax false)

theorem integral_five_check_eq (d : ℕ) (hd : 0<d) (t : FiveTree) (B : FiveBox) :
    integralFiveCheck d t B=fiveCheck d t B := by
  induction t generalizing B with
  | empty => rfl
  | ordinary k => rfl
  | water k => simp only [integralFiveCheck,fiveCheck,integral_five_pass_eq d hd,integral_five_moments_eq d hd]
  | branch ax l r hl hr => simp only [integralFiveCheck,fiveCheck,hl,hr]

theorem integral_checked_five (d : ℕ) (hd : 0<d) (t : FiveTree) (B : FiveBox)
    (check : integralFiveCheck d t B=true) : fiveCheck d t B=true :=
  (integral_five_check_eq d hd t B).symm.trans check

end VolumePaper.PairEnd.DirectCover.FiniteCompact
