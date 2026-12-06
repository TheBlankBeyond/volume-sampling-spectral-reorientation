import VolumePaper.PairEndFiveGroupedAnalyticIntegerTarget

namespace VolumePaper.PairEnd.FiveSpectral.ForestRaw
open FiveGroupedAnalytic.Raw

structure Coeff where
  n : ℤ
  cA : ℤ
  cU : ℤ
  cZ : ℤ
  eA : ℤ
  eU : ℤ
  eZ : ℤ
  dUZ : ℤ
  dAZ : ℤ
  dAU : ℤ
deriving DecidableEq

def eval (c : Coeff) (A u z : ℤ) : ℤ×ℤ×ℤ×ℤ :=
  (c.n,A*c.cA+u*c.cU+z*c.cZ,A*c.eA+u*c.eU+z*c.eZ,u*z*c.dUZ+A*z*c.dAZ+A*u*c.dAU)

def sign (B : Box) (c : Coeff) (u z K : ℤ) : Bool :=
  let (N,C,E,D) := eval c B.a.lo u z
  let b := B.b.lo
  let H := B.h.hi
  let I := B.a.hi
  let X := E*S+H*C
  let top := (C+E)*b*b*S-I*b*X+(b*(S+H)-2*I*H)*D
  let bot := N*b*b*S+b*X+H*D
  decide (0<bot ∧ (K-S)*bot≤top)

structure Triple where
  a : Coeff
  b : Coeff
  c : Coeff
deriving DecidableEq

def coreTest (B : Box) (t : Triple) (K : ℤ) : Bool :=
  decide (0<B.b.lo ∧ 0<B.h.hi ∧ B.h.hi≤S ∧ 0≤B.a.lo ∧ 0≤B.j.lo ∧ 0≤B.f.lo ∧
    B.a.hi≤B.b.lo ∧ K≤B.b.lo+B.f.lo) &&
  sign B t.a B.f.lo 0 K && sign B t.b B.j.lo 0 K && sign B t.c B.j.lo B.f.lo K

end VolumePaper.PairEnd.FiveSpectral.ForestRaw
