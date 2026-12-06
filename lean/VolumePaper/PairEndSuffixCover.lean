import VolumePaper.PairEndDirectCover

namespace VolumePaper.PairEnd.DirectCover.Suffix

def bounds (B : Box) : Bounds :=
  let m := DirectCover.bounds B
  {m with relative:=m.relative+2166667,absolute:=m.absolute+2166667}

def pass (B : Box) (mark : Mark) : Bool :=
  let b := bounds B
  let target := min b.relative b.absolute
  let lo := B.b0; let hi := B.b1; let h := B.h1
  let a := B.a1; let j := B.j0
  let g := max 0 ((S-a-2*B.j1)/3)
  match mark with
  | .empty => decide (B.a1<B.a0 ∨ B.j1<B.j0)
  | .prefix3 => decide (target≤S-a+rd (3*md lo B.a0) (lo+mu B.a0 (S+h)))
  | .four =>
    let pr := md B.a0 j
    let num := md (md lo lo) (B.a0+j)+md (md lo (S+h)) pr
    let den := mu lo lo+mu (mu lo (S+h)) (B.a0+j)+mu h (mu B.a0 j)
    decide (target≤b.miss+md (872677*S/1000000) (3*rd num den))
  | .soules =>
    let ratio := rd (S+2*lo-mu a a) (mu (S+2*hi) (S+2*hi)-md B.a0 B.a0)
    decide (target≤S+rd (lo-mu h a) (2*lo+h)+md (md (max 0 (lo-a)) ratio) (rd S (S+mu h (S+ru S lo))))
  | .deleteRel => decide (b.relative≤2*rd (lo+b.ul) (lo+S))
  | .deleteAbs => decide (b.absolute≤2*rd (lo+b.low) (lo+S))
  | .tiltRel i => tilt B b i true
  | .tiltAbs i => tilt B b i false
  | .symmetric z =>
    let x := S+z-g
    cubicPass B z g && decide (target≤lo+b.miss ∧
      target≤S+md (max 0 (lo-a)) (rd x (lo+x)+rd g (lo+g)))
  | .determinant z =>
    let eta1 := S+updiv (S+2*a) 3
    cubicPass B z g && decide (target≤lo+b.miss ∧ mu h (max 0 (eta1+2*a-lo))≤lo) &&
      detEnd B g (S+z) target && detEnd B g eta1 target

def check : Tree → Box → Bool
  | .leaf m,B => pass (clip B) m
  | .branch ax L R,B => check L (child (clip B) ax true) && check R (child (clip B) ax false)

end VolumePaper.PairEnd.DirectCover.Suffix

