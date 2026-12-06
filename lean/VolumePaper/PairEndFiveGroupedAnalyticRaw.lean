import Mathlib.Algebra.Order.Field.Rat

/-! Arithmetic-only definitions for bulk kernel reductions. The physical
bridge proves definitional agreement with the full certificate. -/
namespace VolumePaper.PairEnd.FiveGroupedAnalytic.Raw

def S : ℤ := 1000000000
def updiv (x y : ℤ) := -((-x)/y)
def md (x y : ℤ) := x*y/S
def mu (x y : ℤ) := updiv (x*y) S
def rd (x y : ℤ) := x*S/y
def ru (x y : ℤ) := updiv (x*S) y

structure HeadBox where
  b0 : ℤ
  b1 : ℤ
  h0 : ℤ
  h1 : ℤ
  a0 : ℤ
  a1 : ℤ
  j0 : ℤ
  j1 : ℤ
deriving DecidableEq,Repr

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving Repr

structure Box where
  b : Interval
  h : Interval
  a : Interval
  j : Interval
  f : Interval
  deriving Repr

def q (i : ℤ) : ℚ := (i:ℚ)/(S:ℚ)

def detEnd (B : HeadBox) (g eta target : ℤ) : Bool :=
  let T := updiv (mu (3*S+B.h1) eta) 4-md (S-B.h1) g/2
  let dl := md g (eta-g)
  let du := mu g (eta-g)
  let c := max 0 (md B.b0 (S+B.h0)-2*mu B.a1 B.h1)
  let num := eta-ru (mu B.a1 T) B.b0+rd (md c dl) (mu B.b1 B.b1)
  let den := S+ru T B.b0+ru (mu B.h1 du) (md B.b0 B.b0)
  decide (0<num ∧ target≤S+rd num den)

def directBox (B : Box) : HeadBox :=
  ⟨B.b.lo,B.b.hi,B.h.lo,B.h.hi,B.a.lo,B.a.hi,B.j.lo,B.j.hi⟩
def domain (B : HeadBox) : Bool :=
  decide (100000000≤B.b0 ∧ B.b1≤54*S ∧ 0≤B.h0 ∧ B.h1≤S ∧ 0≤B.a0 ∧ B.a1≤S ∧ 0≤B.j0 ∧ B.j1≤S)

def product (B : HeadBox) : ℤ :=
  let lo := B.a0
  let hi := min (min S (B.a1+updiv (S-B.a0+2*B.j1) 3)) (B.a1+B.j1)
  let w := max (3*lo) (S+2*B.a0)
  let l := max lo (w-2*hi)
  let u := min hi (w-2*lo)
  md (md l u) (w-l-u)

def cubic (B : HeadBox) (k : ℤ) : Bool :=
  decide (0≤k ∧ (k≤520517604 ∨ mu (mu k k) (k+S+2*B.a1)≤4*product B))

def groupPass (B : HeadBox) (angle : Bool) (k K : ℤ) : Bool :=
  let e := S+updiv (S+2*B.a1) 3
  domain B && cubic B k &&
    decide (K≤B.b0+max 0 (S-B.a1-B.j1)) &&
    if angle then decide (mu B.h1 (max 0 (e+2*B.a1-B.b0))≤B.b0) &&
        detEnd B 0 (S+k) K && detEnd B 0 e K
    else decide (K≤S+md (max 0 (B.b0-B.a1)) (rd (S+k) (B.b0+S+k)))

def pass (B : Box) (angle : Bool) (k K : ℤ) : Bool := groupPass (directBox B) angle k K

def momentsRat (B : Box) (third : Bool) : ℚ×ℚ :=
  let f := if third then q B.f.lo else 0
  let a := max (q B.a.lo) f
  let v := max (q B.j.lo) f
  let x := max (max a v) (1/3)
  let j := max v ((1-x)/2)
  let r := 1-x-j
  (x*j+x*r+j*r,x*j*r)

def lowerMomentRat (B : Box) (third : Bool) : ℚ :=
  let I := q B.a.hi
  let J := q B.j.hi
  let A := q B.a.lo
  let t := q B.j.lo
  let F := if third then q B.f.hi else q B.j.hi
  max (max 0 ((1-I)/2)) ((1-I^2-J^2-F*(1-A-t))/2)

def absoluteMeanRat (B : Box) (third : Bool) : ℚ :=
  let b := q B.b.hi
  let h := q B.h.lo
  let (u,v) := momentsRat B third
  3*((b*(b+u)+h*(b*u+v))/(b*(b+1)+h*(b+u)))

def relativeMeanRat (B : Box) (third : Bool) : ℚ :=
  let b := q B.b.hi
  let h := q B.h.lo
  let u := lowerMomentRat B third
  let U := (momentsRat B third).1
  let L := h*(1+u/b)/(1+b)
  3*(b+U)/(1+b)*((1+2*L/3)/(1+L))

def targetCheck (B : Box) (third : Bool) (coeff : ℚ) (K : ℤ) : Bool :=
  decide (coeff*min (absoluteMeanRat B third) (relativeMeanRat B third)≤q K)


end VolumePaper.PairEnd.FiveGroupedAnalytic.Raw
