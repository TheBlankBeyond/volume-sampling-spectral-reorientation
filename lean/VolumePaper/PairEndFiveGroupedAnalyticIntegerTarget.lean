import VolumePaper.PairEndFiveGroupedAnalyticRaw

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget
open Raw

def D : ℤ := 6*S
def DL : ℤ := 2*S^2
def f3 (B : Box) (third : Bool) : ℤ := if third then 3*B.f.lo else 0
def x3 (B : Box) (third : Bool) : ℤ :=
  max (max (max (3*B.a.lo) (f3 B third)) (max (3*B.j.lo) (f3 B third))) S
def X (B : Box) (third : Bool) : ℤ := 2*x3 B third
def J (B : Box) (third : Bool) : ℤ :=
  max (max (6*B.j.lo) (2*f3 B third)) (3*S-x3 B third)
def R (B : Box) (third : Bool) : ℤ := D-X B third-J B third
def U (B : Box) (third : Bool) : ℤ :=
  X B third*J B third+X B third*R B third+J B third*R B third
def V (B : Box) (third : Bool) : ℤ := X B third*J B third*R B third
def low (B : Box) (third : Bool) : ℤ :=
  let I := B.a.hi
  let j := B.j.hi
  let f := if third then B.f.hi else j
  max (max 0 ((S-I)*S)) (S^2-I^2-j^2-f*(S-B.a.lo-B.j.lo))

def capCheck (B : Box) (third : Bool) (m n K : ℤ) : Bool :=
  let c := 6*B.b.hi
  let h := 6*B.h.lo
  let u := U B third
  let v := V B third
  let t := low B third
  let abn := c*(c*D+u)*D+h*(c*u+v)
  let abd := D*(c*(c+D)*D+h*(c*D+u))
  let Ln := h*(c*DL+t*D)
  let Ld := c*DL*(D+c)
  let ren := (c*D+u)*(3*Ld+2*Ln)
  let red := D*(D+c)*(Ld+Ln)
  decide (0<c ∧ 0≤h ∧ 0≤u ∧ 0≤m ∧ 0<n ∧
    (m*(3*abn)*S≤n*K*abd ∨ m*ren*S≤n*K*red))

end VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget
