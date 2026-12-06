import VolumePaper.PairEndFiveAnalyticMerits
import VolumePaper.PairEndDirectBoxTilts
import VolumePaper.PairEndDirectBoxSoules

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model
open scoped BigOperators
noncomputable section

def commonBox (B : Box) : DirectCover.Box :=
  ⟨B.b.lo,B.b.hi,B.h.lo,B.h.hi,B.a.lo,B.a.hi,B.j.lo,B.j.hi⟩

theorem common_box_inside (B : Box) (v : Fin 5→ℝ) (fit : fits B v) :
    DirectCover.inside (commonBox B) (DirectCover.spectralPoint (m:=1) v) :=
  ⟨fit.1,fit.2.1,fit.2.2.1,fit.2.2.2.1⟩

theorem realUnit_q (i : ℤ) : DirectCover.realUnit i=(q i:ℝ) := by simp [q,S,DirectCover.realUnit,DirectCover.S]

theorem tail_sum_eq (v : Fin 5→ℝ) (mass : v 2+v 3+v 4=1) :
    ∑i : Fin 3,DirectCover.spectralTail (m:=1) v i=1 := by
  rw [Fin.sum_univ_three]
  exact mass

theorem tail_moment_eq (v : Fin 5→ℝ) :
    elementary (DirectCover.spectralTail (m:=1) v) 2=threeTailU (v 2) (v 3) (v 4) := by
  have h := esp_two_moment (DirectCover.spectralTail (m:=1) v)
    (Finset.univ : Finset (Fin 3))
  unfold elementary
  change 2*Diffuse.espOn _ _ 2=_ at h
  have E (i : Fin 3) : DirectCover.spectralTail (m:=1) v i=v (i.natAdd 2) := rfl
  simp only [E] at h
  change 2*Diffuse.espOn (DirectCover.spectralTail (m:=1) v) Finset.univ 2=
    (∑i : Fin 3,v (i.natAdd 2))^2-(∑i : Fin 3,(v (i.natAdd 2))^2) at h
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at h
  change 2*Diffuse.espOn (DirectCover.spectralTail (m:=1) v) Finset.univ 2=
    (v 2+v 3+v 4)^2-((v 2)^2+(v 3)^2+(v 4)^2) at h
  change Diffuse.espOn (DirectCover.spectralTail (m:=1) v) Finset.univ 2=_
  unfold threeTailU
  nlinarith only [h]

def soulesScore (B : Box) : ℤ :=
  let H := B.h.hi
  let b := B.b.lo
  let C := B.b.hi
  let I := B.a.hi
  let d := DirectCover.rd (S+2*b-DirectCover.mu I I)
    (DirectCover.mu (S+2*C) (S+2*C)-DirectCover.md B.a.lo B.a.lo)
  S+DirectCover.rd (b-DirectCover.mu H I) (2*b+H)+
    DirectCover.md (DirectCover.md (max 0 (b-I)) d)
      (DirectCover.rd S (S+DirectCover.mu H (S+DirectCover.ru S b)))

theorem soules_closed (B : Box) (K : ℤ) (valid : K≤soulesScore B)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (domain : DirectCover.boxDomain (commonBox B)) (fit : fits B v) :
    (q K:ℝ)≤x v 2 := by
  let p := DirectCover.spectralPoint (m:=1) v
  have actual := DirectCover.normalized_spectrum_lower_merits (m:=1) v vp ord (tail_sum_eq v mass)
  obtain ⟨_,hp,h1,_,a1,_,_,f⟩ := DirectCover.physical_spectral_point_domain (m:=1) v vp ord (tail_sum_eq v mass)
  have low := (DirectCover.soules_box_merit (commonBox B) p domain (common_box_inside B v fit) f hp.le h1 a1)
  rw [←realUnit_q]
  exact (DirectCover.realUnit_mono valid).trans (low.trans actual.binary)

def tiltScores (B : Box) (t i : ℤ) : ℤ×ℤ :=
  let theta := i*S/40
  let Q := S-theta+DirectCover.mu theta B.h.hi
  (2*DirectCover.rd (B.b.lo+DirectCover.md Q t) (B.b.lo+Q),
    DirectCover.rd B.b.lo (theta+DirectCover.mu (S-theta) B.h.hi)+max 0 (S-B.a.hi-B.j.hi))

theorem tilt_absolute_closed (B : Box) (third : Bool) (K t i : ℤ)
    (tlo : (q t:ℝ)≤lowerMoment B third) (i0 : 0 ≤ i) (i1 : i ≤ 40)
    (cert : K≤min (tiltScores B t i).1 (tiltScores B t i).2)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (domain : DirectCover.boxDomain (commonBox B)) (fit : fits B v) :
    (q K:ℝ)≤x v 2 := by
  let p := DirectCover.spectralPoint (m:=1) v
  let u := threeTailU (v 2) (v 3) (v 4)
  have S5 := tail_sum_eq v mass
  have h0 : 0≤B.h.lo := domain.2.2.1
  obtain ⟨_,Lu,uU,U1,_,_⟩ := analytic_target_envelopes B third v vp ord mass h0 fit
  obtain ⟨_,hp,h1,_,_,_,_,f⟩ := DirectCover.physical_spectral_point_domain (m:=1) v vp ord S5
  have u1 : u≤1 := uU.trans U1
  have eq := (DirectCover.normalized_spectrum_lower_merits (m:=1) v vp ord S5).tilt
  rw [tail_moment_eq] at eq
  obtain ⟨θ0,θ1,L,M⟩ := DirectCover.box_tilt_witness _ p (common_box_inside B v fit) domain f hp h1
    t i u (by rw [realUnit_q]; exact tlo.trans Lu) u1 i0 i1
  have cd := (le_min_iff.mp cert)
  rw [←realUnit_q]
  exact (le_min ((DirectCover.realUnit_mono cd.1).trans L) ((DirectCover.realUnit_mono cd.2).trans M)).trans
    (eq _ θ0 θ1)

theorem deletion_closed (B : Box) (third : Bool) (K t : ℤ)
    (tlo : (q t:ℝ)≤lowerMoment B third)
    (cert : K≤2*DirectCover.rd (B.b.lo+t) (B.b.lo+S))
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (domain : DirectCover.boxDomain (commonBox B)) (fit : fits B v) :
    (q K:ℝ)≤x v 2 := by
  let p := DirectCover.spectralPoint (m:=1) v
  let u := threeTailU (v 2) (v 3) (v 4)
  have h0 : 0≤B.h.lo := domain.2.2.1
  obtain ⟨_,Lu,uU,U1,_,_⟩ := analytic_target_envelopes B third v vp ord mass h0 fit
  have up := uU.trans U1
  have eq := (DirectCover.normalized_spectrum_lower_merits (m:=1) v vp ord (tail_sum_eq v mass)).deletion
  rw [tail_moment_eq] at eq
  have w := DirectCover.box_delete_witness (commonBox B) p (common_box_inside B v fit) domain
    t u (by rw [realUnit_q]; exact tlo.trans Lu) up
  rw [←realUnit_q]
  exact (DirectCover.realUnit_mono cert).trans (w.trans eq)

#print axioms soules_closed
#print axioms tilt_absolute_closed
#print axioms deletion_closed
end
end VolumePaper.PairEnd.FiveSpectral
