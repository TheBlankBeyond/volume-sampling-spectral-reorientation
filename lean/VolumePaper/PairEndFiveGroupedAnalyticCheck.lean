import VolumePaper.PairEndFiveSpectralBox
import VolumePaper.PairEndDirectBoxCubic
import VolumePaper.PairEndFiveWeakBoxes

namespace VolumePaper.PairEnd.FiveGroupedAnalytic
open Finset DirectCover
open scoped BigOperators Classical

def directBox (B : FiveSpectral.Box) : DirectCover.Box :=
  ⟨B.b.lo,B.b.hi,B.h.lo,B.h.hi,B.a.lo,B.a.hi,B.j.lo,B.j.hi⟩
noncomputable def point (v : Fin 5→ℝ) : Point := ⟨v 1,v 1/v 0,v 2,v 3⟩
def domain (B : DirectCover.Box) : Bool :=
  decide (100000000≤B.b0 ∧ B.b1≤54*S ∧ 0≤B.h0 ∧ B.h1≤S ∧ 0≤B.a0 ∧ B.a1≤S ∧ 0≤B.j0 ∧ B.j1≤S)

def product (B : DirectCover.Box) : ℤ :=
  let lo := B.a0
  let hi := min (min S (B.a1+updiv (S-B.a0+2*B.j1) 3)) (B.a1+B.j1)
  let w := max (3*lo) (S+2*B.a0)
  let l := max lo (w-2*hi)
  let u := min hi (w-2*lo)
  md (md l u) (w-l-u)

def cubic (B : DirectCover.Box) (k : ℤ) : Bool :=
  decide (0≤k ∧ (k≤520517604 ∨ mu (mu k k) (k+S+2*B.a1)≤4*product B))

def groupPass (B : DirectCover.Box) (angle : Bool) (k K : ℤ) : Bool :=
  let e := S+updiv (S+2*B.a1) 3
  domain B && cubic B k &&
    decide (K≤B.b0+max 0 (S-B.a1-B.j1)) &&
    if angle then decide (mu B.h1 (max 0 (e+2*B.a1-B.b0))≤B.b0) &&
        detEnd B 0 (S+k) K && detEnd B 0 e K
    else decide (K≤S+md (max 0 (B.b0-B.a1)) (rd (S+k) (B.b0+S+k)))

def pass (B : FiveSpectral.Box) (angle : Bool) (k K : ℤ) : Bool := groupPass (directBox B) angle k K

theorem from_fit {B : FiveSpectral.Box} {v : Fin 5→ℝ} (fit : FiveSpectral.fits B v) :
    inside (directBox B) (point v) := ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1⟩

end VolumePaper.PairEnd.FiveGroupedAnalytic
