import VolumePaper.PairEndFiniteFiveCover

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem five_physical_bounds {r d : ℕ} (d1 : 1≤d) (size : r≤d) (v : Fin (2+(r+3))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (dom : boxDomain B) (inx : inside B (spectralPoint v)) (f0 f1 : ℤ)
    (fl : realUnit f0≤spectralTail v 2) (fh : spectralTail v 2≤realUnit f1)
    (den : 0<md B.b1 (B.b1+S)+md B.h0 (B.b1+(fiveMoments d B f0).lower)) :
    let p := spectralPoint v
    let u := elementary (spectralTail v) 2
    let c := waterfilledTail d (realUnit B.a0) (realUnit B.j0) (realUnit f0)
    let q := fiveMoments d B f0
    let R := (p.b+c.U d)/(p.b+u)
    realUnit (fiveLow B f1)≤u ∧ u≤c.U d ∧ realUnit q.lower≤c.U d ∧ c.U d≤1 ∧
      y v 2≤3*realUnit (absoluteQuot B q) ∧ y v 2*R≤realUnit (newtonQuot B q (fiveLow B f1)) ∧ y v 2*R≤3 := by
  let p := spectralPoint v
  let w := spectralTail v
  let u := elementary w 2
  let c := waterfilledTail d (realUnit B.a0) (realUnit B.j0) (realUnit f0)
  let q := fiveMoments d B f0
  have hN : (1:ℝ)≤d := by exact_mod_cast d1
  have sz : (r:ℝ)≤d := by exact_mod_cast size
  have wo : Antitone w := fun _ _ h => ord (Nat.add_le_add_left h _)
  obtain ⟨ap,au⟩ := enclosed_real inx.2.2.1
  obtain ⟨jp,ju⟩ := enclosed_real inx.2.2.2
  obtain ⟨_,_,_,jx,fj,df,dp,unit⟩ := waterfilled_prefixes w (fun _ => (vp _).le) wo mass d hN sz _ _ _ ap jp fl
  obtain ⟨U0,U1,V0,VU⟩ := waterfilled_admissible c d dp df fj jx unit
  obtain ⟨uU,yU⟩ := normalized_waterfilled_upper v vp ord mass d hN sz _ _ _ ap jp fl
  obtain ⟨lo,hi,vt⟩ := waterfilled_encoding d B f0
  obtain ⟨bp,_,_,_,_,_,_,fit⟩ := physical_spectral_point_domain v vp ord mass
  obtain ⟨u0,_,l1,l2,t3⟩ := physical_spectral_point_moments v vp ord mass
  have old := (rounded_tail_moment_bounds B p inx fit dom u (elementary w 3) u0 l1 l2 t3).1
  have l := five_low_encoding w (fun _ => (vp _).le) wo mass B f1 fh dom.2.2.2.2.1 dom.2.2.2.2.2.2.1 ap au jp ju old
  have abs := absolute_encoding B p inx bp dom.2.2.1 (c.U d) (c.V d) U0 U1 V0 VU q lo hi vt den
  have pos : 0≤fiveLow B f1 := by
    change 0≤max (max (max 0 _) _) _
    exact ((le_max_left 0 _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have rel := newton_encoding B p inx dom.1 dom.2.2.1 u (c.U d) u0 uU U1 q _ pos l hi
  have yn := normalized_relative_newton v vp ord mass (c.U d) uU U1
  exact ⟨l,uU,lo,U1,yU.trans (mul_le_mul_of_nonneg_left abs (by norm_num)),yn.1.trans rel,yn.2⟩

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
