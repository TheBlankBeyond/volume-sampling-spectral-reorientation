import VolumePaper.PairEndSuffixCompactDomain
import VolumePaper.PairEndDirectCompactIntegration

namespace VolumePaper.PairEnd.DirectCover.Suffix
open Finset VolumePaper.Model VolumePaper.PairEnd VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

theorem compact_physical_suffix_bound {m : ℕ} (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤14) :
    39/50≤rho v 2 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  obtain ⟨bp,hp,h1,a0,a1,j0,j1,f⟩ := physical_spectral_point_domain v vp ord mass
  obtain ⟨B,k,d,box,e,k4,ok⟩ := three_selected_suffix_sieve_with_domain p bb ⟨hp.le,h1⟩ ⟨a0,a1⟩ ⟨j0,j1⟩ f
  obtain ⟨u0,uu,l₁,l₂,h₃⟩ := physical_spectral_point_moments v vp ord mass
  obtain ⟨low,_,_⟩ := rounded_tail_moment_bounds B p box f d u (elementary (spectralTail v) 3) u0 l₁ l₂ h₃
  obtain ⟨yhi,relHi⟩ := sorted_unit_tail_mean_bounds v vp ord B d mass box
  obtain ⟨y3,rel3⟩ := physical_inflated_mean_cap v vp ord mass
  have yp : 0<y v 2 := universal_y_positive (by omega) v vp
  let T := (39/50)*y v 2
  have T0 : 0≤T := by dsimp [T]; positivity
  have flex : realUnit 2166667=(2166667:ℝ)/1000000000 := by norm_num [realUnit,S]
  have atarget : T≤realUnit (bounds B).absolute := by
    change T≤realUnit ((DirectCover.bounds B).absolute+2166667)
    rw [realUnit_add,flex]
    dsimp [T]
    linarith only [yhi,y3]
  have rtarget : T*((p.b+(1-p.a^2-p.j^2)/2)/(p.b+u))≤realUnit (bounds B).relative := by
    change (7/9)*(y v 2*((p.b+dustU p.a p.j)/(p.b+u)))+9/2000≤_ at relHi
    change y v 2*((p.b+dustU p.a p.j)/(p.b+u))≤3 at rel3
    change T*((p.b+dustU p.a p.j)/(p.b+u))≤realUnit ((DirectCover.bounds B).relative+2166667)
    rw [realUnit_add,flex]
    dsimp [T]
    nlinarith only [relHi,rel3]
  have H := checked_pair_merit B p d box f hp h1 (x v 2) u (normalized_spectrum_lower_merits v vp ord mass)
    T T0 _ _ k e k4 ((pass_targets_suffix B k) ▸ ok) u0 low uu atarget rtarget
  exact (le_div_iff₀ yp).mpr H

#print axioms compact_physical_suffix_bound
end
end VolumePaper.PairEnd.DirectCover.Suffix
