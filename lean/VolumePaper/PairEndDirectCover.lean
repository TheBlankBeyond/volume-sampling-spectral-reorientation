import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace VolumePaper.PairEnd.DirectCover

def S : ℤ := 1000000000
def updiv (x y : ℤ) := -((-x)/y)
def md (x y : ℤ) := x*y/S
def mu (x y : ℤ) := updiv (x*y) S
def rd (x y : ℤ) := x*S/y
def ru (x y : ℤ) := updiv (x*S) y

structure Box where
  b0 : ℤ
  b1 : ℤ
  h0 : ℤ
  h1 : ℤ
  a0 : ℤ
  a1 : ℤ
  j0 : ℤ
  j1 : ℤ
deriving DecidableEq,Repr

def clip (B : Box) : Box :=
  let a1 := min (min B.a1 B.b1) (S-B.j0)
  {B with a1:=a1,j1:=min (min B.j1 a1) (S-B.a0)}

inductive Axis | b | h | a | j deriving DecidableEq,Repr
inductive Mark
  | empty | prefix3 | four | soules | deleteRel | deleteAbs
  | tiltRel (i : ℤ) | tiltAbs (i : ℤ) | symmetric (z : ℤ) | determinant (z : ℤ)
deriving DecidableEq,Repr

def child (B : Box) : Axis → Bool → Box
  | .b,true => {B with b1:=(B.b0+B.b1)/2}
  | .b,false => {B with b0:=(B.b0+B.b1)/2}
  | .h,true => {B with h1:=(B.h0+B.h1)/2}
  | .h,false => {B with h0:=(B.h0+B.h1)/2}
  | .a,true => {B with a1:=(B.a0+B.a1)/2}
  | .a,false => {B with a0:=(B.a0+B.a1)/2}
  | .j,true => {B with j1:=(B.j0+B.j1)/2}
  | .j,false => {B with j0:=(B.j0+B.j1)/2}

structure Bounds where
  ul : ℤ
  low : ℤ
  miss : ℤ
  relative : ℤ
  absolute : ℤ

def bounds (B : Box) : Bounds :=
  let b0 := B.b0; let b1 := B.b1; let h0 := B.h0; let h1 := B.h1
  let a0 := B.a0; let a1 := B.a1; let j0 := B.j0; let j1 := B.j1
  let r1 := S-a0-j0
  let miss := max 0 (S-a1-j1)
  let ul := (S-mu a1 a1-mu j1 j1)/2
  let uh := updiv (S-md a0 a0-md j0 j0) 2
  let low := max (max 0 ((S-a1)/2)) ((S-mu a1 a1-mu j1 j1-mu j1 r1)/2)
  let V := mu (mu a1 j1) r1+updiv (mu (a1+j1) (mu r1 r1)) 2+updiv (mu (mu r1 r1) r1) 6
  let L := rd (md h0 (S+rd low b1)) (S+b1)
  let fn := ru (S+updiv (2*L) 3) (S+L)
  let fd := ru (S+ru (mu h1 (mu b1 uh+V)) (md b0 (b0+low))) (S+L)
  let relative := updiv (mu (7*S) (mu (3*ru (b1+uh) (S+b1)) (min fn fd))) 9+4500000
  let absu := (S-mu a0 a0-mu j0 j0)/2
  let absv := mu (mu a0 j0) r1+updiv (mu (a0+j0) (mu r1 r1)) 2+updiv (mu (mu r1 r1) r1) 6
  let numerator := mu b1 (b1+uh)+mu h0 (mu b1 uh+absv)
  let denominator := md b1 (b1+S)+md h0 (b1+absu)
  let absolute := updiv (mu (7*S) (ru numerator denominator)) 3+4500000
  ⟨ul,low,miss,relative,absolute⟩

def cubicPass (B : Box) (z g : ℤ) : Bool :=
  let ymin := B.a0+g
  let ymax := min S (B.a1+updiv (S-B.a0+2*B.j1) 3)
  let w := max (3*ymin) (S+2*B.a0)
  let l := max ymin (w-2*ymax)
  let u := min ymax (w-2*ymin)
  let prod := md (md l u) (w-l-u)
  decide (S/3≤z ∧ z≤S ∧ (z=S/3 ∨ mu (mu z z) (z+S+2*B.a1)≤4*prod))

def detEnd (B : Box) (g eta target : ℤ) : Bool :=
  let T := updiv (mu (3*S+B.h1) eta) 4-md (S-B.h1) g/2
  let dl := md g (eta-g)
  let du := mu g (eta-g)
  let c := max 0 (md B.b0 (S+B.h0)-2*mu B.a1 B.h1)
  let num := eta-ru (mu B.a1 T) B.b0+rd (md c dl) (mu B.b1 B.b1)
  let den := S+ru T B.b0+ru (mu B.h1 du) (md B.b0 B.b0)
  decide (0<num ∧ target≤S+rd num den)

def tilt (B : Box) (b : Bounds) (i : ℤ) (relative : Bool) : Bool :=
  let theta := i*S/40
  let q := S-theta+mu theta B.h1
  let missed := rd B.b0 (theta+mu (S-theta) B.h1)+b.miss
  let target := if relative then b.relative else b.absolute
  let temp := if relative then b.ul else b.low
  decide (0≤i ∧ i≤40 ∧ target≤missed ∧ target≤2*rd (B.b0+md q temp) (B.b0+q))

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

inductive Tree
  | leaf (m : Mark)
  | branch (axis : Axis) (left right : Tree)

def check : Tree → Box → Bool
  | .leaf m,B => pass (clip B) m
  | .branch ax L R,B => check L (child (clip B) ax true) && check R (child (clip B) ax false)

end VolumePaper.PairEnd.DirectCover
