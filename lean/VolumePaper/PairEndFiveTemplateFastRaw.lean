import VolumePaper.PairEndFiveGroupedAnalyticIntegerTarget
import Mathlib.Data.Fin.VecNotation

namespace VolumePaper.PairEnd.FiveTemplateFast
open FiveGroupedAnalytic
open FiveGroupedAnalytic.Raw

structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α
  deriving DecidableEq, Inhabited

structure Ten (α : Type) where
  p01 : α
  p02 : α
  p03 : α
  p04 : α
  p12 : α
  p13 : α
  p14 : α
  p23 : α
  p24 : α
  p34 : α
  deriving DecidableEq, Inhabited

def Five.get {α : Type} (v : Five α) : Fin 5→α := ![v.a,v.b,v.c,v.d,v.e]

def Five.ofFun {α : Type} (f : Fin 5→α) : Five α := ⟨f 0,f 1,f 2,f 3,f 4⟩

def packed {α : Type} (f : Fin 5→Fin 5→α) : Ten α :=
  ⟨f 0 1,f 0 2,f 0 3,f 0 4,f 1 2,f 1 3,f 1 4,f 2 3,f 2 4,f 3 4⟩

def pairList {α : Type} (f : Fin 5→Fin 5→α) : List α :=
  [f 0 1,f 0 2,f 0 3,f 0 4,f 1 2,f 1 3,f 1 4,f 2 3,f 2 4,f 3 4]

def dot (w v : Ten ℤ) : ℤ :=
  w.p01*v.p01+w.p02*v.p02+w.p03*v.p03+w.p04*v.p04+w.p12*v.p12+w.p13*v.p13+w.p14*v.p14+w.p23*v.p23+w.p24*v.p24+w.p34*v.p34

def dot5 (w v : Five ℤ) : ℤ := w.a*v.a+w.b*v.b+w.c*v.c+w.d*v.d+w.e*v.e

def vector (B : Raw.Box) : Five ℤ :=
  ⟨B.b.lo*S,B.b.lo*B.h.hi,B.a.lo*B.h.hi,B.j.lo*B.h.hi,B.f.lo*B.h.hi⟩

def size (B : Raw.Box) : ℤ := S*B.h.hi

def normalN (B : Raw.Box) : ℤ :=
  let c := 6*B.b.hi
  let h := 6*B.h.lo
  let u := IntegerTarget.U B false
  let v := IntegerTarget.V B false
  let D := IntegerTarget.D
  3*(c*(c*D+u)*D+h*(c*u+v))

def normalD (B : Raw.Box) : ℤ :=
  let c := 6*B.b.hi
  let h := 6*B.h.lo
  let u := IntegerTarget.U B false
  let D := IntegerTarget.D
  D*(c*(c+D)*D+h*(c*D+u))

def total (v : Five ℤ) : ℤ := v.a+v.b+v.c+v.d+v.e

def prodArg (v : Five ℤ) : Ten ℤ := packed (fun i j => v.get i*v.get j)
def scoreArg (v : Five ℤ) (left right : ℤ) : Ten ℤ :=
  let t := total v
  packed (fun i j => v.get i*v.get j*(right*(t-v.get i-v.get j)-left))

def guard (B : Raw.Box) (n : ℤ) : Bool := decide (0≤B.b.lo ∧ 0<B.b.hi ∧ 0≤B.h.lo ∧ 0<B.h.hi ∧
  0≤B.a.lo ∧ 0≤B.j.lo ∧ 0≤B.f.lo ∧ 0≤IntegerTarget.U B false ∧ 0<n)

def checkRows (B : Raw.Box) (m n : ℤ) (W : List (Ten ℤ)) : Bool :=
  let v := vector B
  let present := prodArg v
  let sign := scoreArg v (m*normalN B*size B) (n*normalD B)
  guard B n && W.all (fun w => decide (0<dot w present ∧ 0≤dot w sign))

def rowUpdate (row w : Five ℤ) (s : ℤ) : Five ℤ :=
  let k := 2*dot5 row w
  ⟨s*row.a-k*w.a,s*row.b-k*w.b,s*row.c-k*w.c,s*row.d-k*w.d,s*row.e-k*w.e⟩

def matrixUpdate (M : Five (Five ℤ)) (w : Five ℤ) : Five (Five ℤ) :=
  let s := dot5 w w
  ⟨rowUpdate M.a w s,rowUpdate M.b w s,rowUpdate M.c w s,rowUpdate M.d w s,rowUpdate M.e w s⟩

def identity : Five (Five ℤ) :=
  ⟨⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,0,1,0⟩,⟨0,0,0,0,1⟩⟩

def rawProduct (deck : List (Five ℤ)) := deck.foldl matrixUpdate identity

def weightRows (M : Five (Five ℤ)) : List (Ten ℤ) :=
  pairList fun i j => packed fun a b =>
    ((M.get i).get a*(M.get j).get b-(M.get i).get b*(M.get j).get a)^2

def valid (deck : List (Five ℤ)) : Bool :=
  deck.all (fun w => decide (w.a≠0 ∨ w.b≠0 ∨ w.c≠0 ∨ w.d≠0 ∨ w.e≠0))

end VolumePaper.PairEnd.FiveTemplateFast

