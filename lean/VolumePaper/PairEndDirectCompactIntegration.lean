import VolumePaper.PairEndDirectCompactDomain
import VolumePaper.PairEndDirectPointPhysical
import VolumePaper.PairEndDirectUpperSorted
import VolumePaper.PairEndDirectCheckedMerits

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.Model VolumePaper.PairEnd VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

theorem physical_spectral_point_domain {m : ℕ} (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1) :
    let p := spectralPoint v
    0<p.b ∧ 0<p.h ∧ p.h≤1 ∧ 0≤p.a ∧ p.a≤1 ∧ 0≤p.j ∧ p.j≤1 ∧ feasible p := by
  let p := spectralPoint v
  let t := spectralTail v
  have ap : 0<v 0 := vp _
  have bp : 0<p.b := vp _
  have jp : 0<p.j := vp _
  have Ap : 0<p.a := vp _
  have less : p.b≤v 0 := ord (by change (0:ℕ)≤1;omega)
  have jA : p.j≤p.a := ord (by change (2:ℕ)≤3;omega)
  have bA : p.a≤p.b := ord (by change (1:ℕ)≤2;omega)
  have tail : 0≤1-p.a-p.j := by
    change 0≤1-t 0-t 1
    rw [←tail_remainder t mass]
    exact sum_nonneg (fun i _ => by split <;> first | exact (vp _).le | exact le_rfl)
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (_ ∧ _ ∧ _)
  exact ⟨bp,div_pos bp ap,(div_le_one ap).mpr less,Ap.le,by linarith only [tail,jp],
    jp.le,by linarith only [tail,Ap],bA,jA,by linarith only [tail]⟩

theorem physical_spectral_point_moments {m : ℕ} (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1) :
    let p := spectralPoint v
    let u := elementary (spectralTail v) 2
    let t := elementary (spectralTail v) 3
    0≤u ∧ u≤dustU p.a p.j ∧ (1-p.a)/2≤u ∧
    (1-p.a^2-p.j^2-p.j*(1-p.a-p.j))/2≤u ∧
    t≤p.a*p.j*(1-p.a-p.j)+(p.a+p.j)*(1-p.a-p.j)^2/2+(1-p.a-p.j)^3/6 := by
  let w := spectralTail v
  have wp i : 0≤w i := (vp _).le
  have o : w 1≤w 0 := ord (by change (2:ℕ)≤3;omega)
  have t : ∀i∈((univ : Finset (Fin (m+2))).erase 0).erase 1,w i≤w 1 := by
    intro i hi
    have i1 : i.val≠1 := fun e => (mem_erase.mp hi).1 (Fin.ext e)
    have i0 : i.val≠0 := fun e => (mem_erase.mp (mem_erase.mp hi).2).1 (Fin.ext e)
    exact ord (by change 2+1≤2+i.val;omega)
  have A := physical_tail_moment_enclosure w wp univ 0 1 (mem_univ _)
    (mem_erase.mpr ⟨by intro h; have e := congrArg Fin.val h; change (1:ℕ)=0 at e; omega,mem_univ _⟩)
    mass o t
  dsimp only at A
  exact ⟨A.2.1,A.2.2.2.2.2.2.1,A.2.2.2.2.1,A.2.2.2.2.2.1,A.2.2.2.2.2.2.2⟩

theorem physical_inflated_mean_cap {m : ℕ} (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1) :
    let p := spectralPoint v
    let u := elementary (spectralTail v) 2
    let R := (p.b+dustU p.a p.j)/(p.b+u)
    y v 2≤3 ∧ y v 2*R≤3 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  let R := (p.b+dustU p.a p.j)/(p.b+u)
  let i₀ := (0:Fin 2).castAdd (m+2)
  let i₁ := (1:Fin 2).castAdd (m+2)
  let f : Fin (m+2) ↪ Fin (2+(m+2)) := Fin.natAddEmb 2
  have eq : (univ.erase i₀).erase i₁ = univ.map f := by
    ext a
    rw [mem_map,mem_erase,mem_erase]
    constructor
    · rintro ⟨a1,a0,_⟩
      have e0 : a.val≠0 := fun h => a0 (Fin.ext h)
      have e1 : a.val≠1 := fun h => a1 (Fin.ext h)
      refine ⟨⟨a.val-2,by have e := a.isLt;omega⟩,mem_univ _,Fin.ext ?_⟩
      change 2+(a.val-2)=a.val
      omega
    · rintro ⟨j,_,rfl⟩
      refine ⟨?_,?_,mem_univ _⟩ <;> intro h
      · have e := congrArg Fin.val h
        change 2+j.val=1 at e
        omega
      · have e := congrArg Fin.val h
        change 2+j.val=0 at e
        omega
  have mp : ∑j∈(univ.erase i₀).erase i₁,v j=1 := by rw [eq,sum_map];exact mass
  have ep : espOn v ((univ.erase i₀).erase i₁) 2=u := by
    unfold espOn u elementary
    rw [eq,powersetCard_map,sum_map]
    apply sum_congr rfl
    intro a _
    change (∏i∈a.map f,v i)=_
    rw [prod_map]
    rfl
  have h := physical_relative_pair_mean v vp i₀ i₁
    (by intro eq; have e := congrArg Fin.val eq;change (0:ℕ)=1 at e;omega) mp
  dsimp only at h
  rw [ep] at h
  obtain ⟨u0,uu,_,_,_⟩ := physical_spectral_point_moments v vp ord mass
  have b0 : 0<p.b := vp _
  have up : 0<p.b+u := add_pos_of_pos_of_nonneg b0 u0
  have Lp : 0≤(p.b+u)/(v i₀*(1+p.b)) :=
    div_nonneg up.le (mul_nonneg (vp i₀).le (by linarith only [b0]))
  have m (other : ℝ) : min ((1+2*((p.b+u)/(v i₀*(1+p.b)))/3)/(1+(p.b+u)/(v i₀*(1+p.b)))) other ≤ (1:ℝ) :=
    min_le_left _ _ |>.trans ((div_le_one (by linarith only [Lp])).2 (by linarith only [Lp]))
  have cap : y v 2≤3*(p.b+u)/(1+p.b) := by
    apply h.trans
    exact (mul_le_mul_of_nonneg_left (m _) (by positivity)).trans_eq (mul_one _)
  have U1 : dustU p.a p.j≤1 := by unfold dustU; nlinarith only [sq_nonneg p.a,sq_nonneg p.j]
  have R1 : 1≤R := (one_le_div up).mpr (by linarith only [uu])
  have R0 : 0≤R := zero_le_one.trans R1
  have eq' : 3*(p.b+u)/(1+p.b)*R=3*(p.b+dustU p.a p.j)/(1+p.b) := by
    dsimp [R]
    field_simp [up.ne',show 1+p.b≠0 by linarith only [b0]]
  have yy : y v 2*R≤3 := calc
    _≤3*(p.b+u)/(1+p.b)*R := mul_le_mul_of_nonneg_right cap R0
    _=3*(p.b+dustU p.a p.j)/(1+p.b) := eq'
    _≤3 := (div_le_iff₀ (by linarith only [b0])).mpr (by linarith only [U1])
  refine ⟨?_,yy⟩
  exact (le_mul_of_one_le_right (universal_y_positive (by omega) v vp).le R1).trans yy

/-- Complete compact positive-spectrum interpretation of the signed
direct-pair forest, independently of the finite rounded-bracket cover. -/
theorem compact_physical_direct_gap {m : ℕ} (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤54) :
    7/9+3/2000≤rho v 2 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  obtain ⟨bp,hp,h1,a0,a1,j0,j1,f⟩ := physical_spectral_point_domain v vp ord mass
  obtain ⟨B,k,d,_,box,e,k4,ok⟩ := strengthened_direct_sieve_with_domain p bb ⟨hp.le,h1⟩ ⟨a0,a1⟩ ⟨j0,j1⟩ f
  obtain ⟨u0,uu,l₁,l₂,h₃⟩ := physical_spectral_point_moments v vp ord mass
  obtain ⟨low,_,_⟩ := rounded_tail_moment_bounds B p box f d u (elementary (spectralTail v) 3) u0 l₁ l₂ h₃
  obtain ⟨yhi,relHi⟩ := sorted_unit_tail_mean_bounds v vp ord B d mass box
  obtain ⟨y3,rel3⟩ := physical_inflated_mean_cap v vp ord mass
  have yp : 0<y v 2 := universal_y_positive (by omega) v vp
  let T := (7/9+3/2000)*y v 2
  have T0 : 0≤T := by dsimp [T]; positivity
  have atarget : T≤realUnit (bounds B).absolute := by dsimp [T]; linarith only [yhi,y3]
  have rtarget : T*((p.b+(1-p.a^2-p.j^2)/2)/(p.b+u))≤realUnit (bounds B).relative := by
    change (7/9)*(y v 2*((p.b+dustU p.a p.j)/(p.b+u)))+9/2000≤_ at relHi
    change y v 2*((p.b+dustU p.a p.j)/(p.b+u))≤3 at rel3
    change T*((p.b+dustU p.a p.j)/(p.b+u))≤_
    dsimp [T]
    nlinarith only [relHi,rel3]
  have H := checked_pair_merit B p d box f hp h1 (x v 2) u (normalized_spectrum_lower_merits v vp ord mass)
    T T0 _ _ k e k4 ((pass_targets_direct B k) ▸ ok) u0 low uu atarget rtarget
  exact (le_div_iff₀ yp).mpr H

#print axioms compact_physical_direct_gap
end
end VolumePaper.PairEnd.DirectCover
