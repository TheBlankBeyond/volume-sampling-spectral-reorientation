import VolumePaper.PairEndDirectPassTargets

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

structure Moments where
  lower : ℤ
  upper : ℤ
  third : ℤ

def moments (N : ℕ) (B : Box) : Moments :=
  let d : ℤ := (N-2:ℕ)
  let r := S-B.a0-B.j0
  let miss := (bounds B).miss
  let lower := (S-mu B.a1 B.a1-mu B.j1 B.j1-updiv (mu r r) d)/2
  let upper := updiv (S-md B.a0 B.a0-md B.j0 B.j0-(md miss miss)/d) 2
  let third := mu (mu B.a1 B.j1) r+updiv ((d-1)*mu (B.a1+B.j1) (mu r r)) (2*d)
    +updiv ((d-1)*(d-2)*mu (mu r r) r) (6*d*d)
  ⟨lower,upper,third⟩

def absoluteQuot (B : Box) (q : Moments) : ℤ :=
  ru (mu B.b1 (B.b1+q.upper)+mu B.h0 (mu B.b1 q.upper+q.third))
    (md B.b1 (B.b1+S)+md B.h0 (B.b1+q.lower))

def relativeQuot (B : Box) (q : Moments) : ℤ :=
  let low := (bounds B).low
  let L := rd (md B.h0 (S+rd low B.b1)) (S+B.b1)
  let fn := ru (S+updiv (2*L) 3) (S+L)
  let fd := ru (S+ru (mu B.h1 (mu B.b1 q.upper+q.third)) (md B.b0 (B.b0+low))) (S+L)
  mu (3*ru (B.b1+q.upper) (S+B.b1)) (min fn fd)

def blockFactor (N : ℕ) : ℤ := 7*S+2*updiv S N

def blockBounds (N : ℕ) (B : Box) : Bounds :=
  let q := moments N B
  {bounds B with
    ul := q.lower
    absolute := updiv (mu (blockFactor N) (absoluteQuot B q)) 3+1000
    relative := updiv (mu (blockFactor N) (relativeQuot B q)) 9+1000}

def binFloor (N : ℕ) (B : Box) : ℤ :=
  max (max 0 ((S-B.a1-2*B.j1)/3)) (S-B.a1-2*(((N+1)/3:ℕ):ℤ)*B.j1)

def binTop (N : ℕ) (B : Box) : ℤ :=
  min (min S (B.a1+updiv (S-B.a0+2*B.j1) 3)) (B.a1+(((N+1)/3:ℕ):ℤ)*B.j1)

def cubic (N : ℕ) (B : Box) (z g : ℤ) : Bool :=
  let ymin := B.a0+g
  let ymax := binTop N B
  let w := max (3*ymin) (S+2*B.a0)
  let l := max ymin (w-2*ymax)
  let u := min ymax (w-2*ymin)
  let prod := md (md l u) (w-l-u)
  decide (S/3≤z ∧ z≤S ∧ (z≤((N:ℤ)+2)*S/(3*N) ∨ mu (mu z z) (z+S+2*B.a1)≤4*prod))

def pass (N : ℕ) (B : Box) (mark : Mark) : Bool :=
  let b := blockBounds N B
  let target := min b.relative b.absolute
  let g := binFloor N B
  match mark with
  | .empty => decide (B.a1<B.a0 ∨ B.j1<B.j0)
  | .four => false
  | .deleteRel => decide (b.relative≤2*rd (B.b0+b.ul) (B.b0+S))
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

def clipBox (N : ℕ) (B : Box) : Box :=
  let c := clip B
  {c with a0:=max c.a0 (S/N),j0:=max c.j0 ((S-c.a1)/((N:ℤ)-1))}

def check (N : ℕ) : Tree → Box → Bool
  | .leaf k,B =>
    let c := clipBox N B
    let q := moments N c
    (k == .empty || decide (0<md c.b1 (c.b1+S)+md c.h0 (c.b1+q.lower))) && pass N c k
  | .branch ax l r,B =>
    let c:=clipBox N B
    check N l (child c ax true) && check N r (child c ax false)

end VolumePaper.PairEnd.DirectCover.FiniteCompact

