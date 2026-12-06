import VolumePaper.PairEndSevenCachedRows

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open FiveSpectral

def positiveRow (r : IntegralCoreRow) : Prop :=
  0<r.n ∧ 0≤r.cA ∧ 0≤r.cU ∧ 0≤r.cV ∧ 0≤r.eA ∧ 0≤r.eU ∧ 0≤r.eV ∧ 0≤r.dP ∧ 0≤r.dV ∧ 0≤r.dU

theorem frame_positiveRow (f : CappedFrame) (l : Fin 3) : positiveRow (f.rows l) := by
  obtain ⟨cn,_,minor,rows⟩ := f.valid
  rw [rows l]
  have W := cn 0
  have P := cn 1
  have N := cn 2
  have nm := sq_pos_of_ne_zero (minor l)
  dsimp only [positiveRow,integralCoreRow]
  refine ⟨mul_pos N nm,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> positivity

structure BivariateSign where
  base : ℤ
  x : ℤ
  y : ℤ
  xy : ℤ
deriving DecidableEq

def BivariateSign.atLoads (s : BivariateSign) (u v : ℤ) : ℤ :=
  s.base+s.x*u+(s.y+s.xy*u)*v

def rowPolynomial (r : IntegralCoreRow) (b h a I K : ℤ) : BivariateSign :=
  let b2 := b*b*FiveSpectral.S
  let target := K-FiveSpectral.S
  let c := b2-(I+target)*b*h
  let e := b2-(I+target)*b*FiveSpectral.S
  let d := b*(FiveSpectral.S+h)-(2*I+target)*h
  ⟨(c*r.cA+e*r.eA)*a-r.n*target*b2,
    c*r.cU+e*r.eU+d*r.dU*a,
    c*r.cV+e*r.eV+d*r.dV*a,
    d*r.dP⟩

theorem rowPolynomial_sound (r : IntegralCoreRow) (b h a I u v K : ℤ) (valid : positiveRow r)
    (bp : 0<b) (hp : 0<h) (ap : 0≤a) (up : 0≤u) (vp : 0≤v)
    (sign : 0≤(rowPolynomial r b h a I K).atLoads u v) : integralSign r b h a I u v K := by
  obtain ⟨n,cA,cU,cV,eA,eU,eV,dP,dV,dU⟩ := valid
  have sp : (0:ℤ)<FiveSpectral.S := by decide
  have c0 : 0≤r.first a u v := by unfold IntegralCoreRow.first;positivity
  have e0 : 0≤r.second a u v := by unfold IntegralCoreRow.second;positivity
  have d0 : 0≤r.determinant a u v := by unfold IntegralCoreRow.determinant;positivity
  dsimp only [integralSign]
  constructor
  · positivity
  · apply sub_nonneg.mp
    convert sign using 1
    unfold BivariateSign.atLoads rowPolynomial IntegralCoreRow.first IntegralCoreRow.second IntegralCoreRow.determinant
    ring

structure SignBoard where
  row0 : BivariateSign
  row1 : BivariateSign
  row2 : BivariateSign
deriving DecidableEq

def signBoard (f : CappedFrame) (X : FiveBox) (K : ℤ) : SignBoard :=
  let b := X.base
  let p := fun l=>rowPolynomial (f.rows l) b.b0 b.h1 b.a0 b.a1 K
  ⟨p 0,p 1,p 2⟩

def SignBoard.passes (C : SignBoard) (loads : Fin 3→ℤ) : Bool :=
  let u := loads 0
  let v := loads 1
  let w := loads 2
  decide (0≤u ∧ 0≤v ∧ 0≤w ∧ 0≤C.row0.atLoads v w ∧ 0≤C.row1.atLoads u w ∧ 0≤C.row2.atLoads u v)

theorem signBoard_sound (f : CappedFrame) (X : FiveBox) (K : ℤ) (loads : Fin 3→ℤ)
    (head : cappedHead X=true) (checked : (signBoard f X K).passes loads=true) :
    cappedCorner X f loads K=true := by
  obtain ⟨b,h,_,a,_⟩ := of_decide_eq_true head
  obtain ⟨u,v,w,p0,p1,p2⟩ := of_decide_eq_true checked
  exact decide_eq_true ⟨u,v,w,
    rowPolynomial_sound _ _ _ _ _ _ _ _ (frame_positiveRow f 0) b h a v w p0,
    rowPolynomial_sound _ _ _ _ _ _ _ _ (frame_positiveRow f 1) b h a u w p1,
    rowPolynomial_sound _ _ _ _ _ _ _ _ (frame_positiveRow f 2) b h a u v p2⟩

#print axioms signBoard_sound
end VolumePaper.PairEnd.DirectCover.FiniteCompact
