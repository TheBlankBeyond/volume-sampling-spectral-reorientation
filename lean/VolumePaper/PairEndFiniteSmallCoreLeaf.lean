import VolumePaper.PairEndFiniteSmallLoads
import VolumePaper.PairEndFiniteFiveLeaf

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Matrix Finset VolumePaper.Model
noncomputable section

def waterBudget (d : ℕ) (B : FiveBox) : ℤ :=
  let c := fiveBounds d B.base B.f0 B.f1
  min c.relative c.absolute

theorem water_budget_bound {r d : ℕ} (d1 : 1≤d) (size : r≤d)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (X : FiveBox) (dom : boxDomain X.base) (inx : fiveInside X (spectralPoint v) (spectralTail v 2))
    (den : 0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(fiveMoments d X.base X.f0).lower)) :
    (7/9+2/(9*((d+3:ℕ):ℝ)))*y v 2+1/1000000≤realUnit (waterBudget d X) := by
  let B := X.base
  let p := spectralPoint v
  let q := fiveMoments d B X.f0
  let u := elementary (spectralTail v) 2
  let U := (waterfilledTail d (realUnit B.a0) (realUnit B.j0) (realUnit X.f0)).U d
  let R := (p.b+U)/(p.b+u)
  have yp := universal_y_positive (by omega : 2<2+(r+3)) v vp
  have u0 : 0≤u := (physical_spectral_point_moments v vp ord mass).1
  have bp : 0<p.b := vp _
  obtain ⟨fl,fh⟩ := enclosed_real inx.2
  obtain ⟨_,uf,_,_,ac,rc,_⟩ := five_physical_bounds d1 size v vp ord mass B dom inx.1 X.f0 X.f1 fl fh den
  have up : 0<p.b+u := add_pos_of_pos_of_nonneg bp u0
  have R1 : 1≤R := (one_le_div up).mpr (add_le_add_right uf p.b)
  have yR : y v 2≤y v 2*R := by simpa only [mul_one] using mul_le_mul_of_nonneg_left R1 yp.le
  have ab := block_target_budget (d+3) (by omega) (absoluteQuot B q) 3 3 (by decide) (by decide)
    (y v 2) yp.le (by simpa using ac)
  have re := block_target_budget (d+3) (by omega) (newtonQuot B q (fiveLow B X.f1)) 1 9 (by decide) (by decide)
    (y v 2) yp.le (by simpa using yR.trans rc)
  rw [waterBudget,realUnit_min]
  exact le_min re ab

theorem cyclic_integer_payoff {r : ℕ} (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : ∑i,spectralTail v i=1) (X : FiveBox) (inx : fiveInside X (spectralPoint v) (spectralTail v 2))
    (K : ℤ) (load : Fin 3→ℤ) (core : Matrix (Fin 3) (Fin 3) ℤ)
    (chk : FiveSpectral.coreCheckCorner (coreBox X) core (fun i=>FiveSpectral.q (load i)) K=true)
    (caps : ∀i,realUnit (load i)≤residualBin (spectralTail v) i)
    (missed : K≤X.base.b0+(bounds X.base).miss) : realUnit K≤x v 2 := by
  let p := spectralPoint v
  have f := (physical_spectral_point_domain v vp ord mass).2.2.2.2.2.2.2
  have m := box_missing_mass X.base p inx.1 f
  have rep := realUnit_mono missed
  rw [realUnit_add] at rep
  have L := fixed_cyclic_corner v vp ord mass X K (fun i=>FiveSpectral.q (load i)) core chk
    (enclosed_real inx.1.1).1 (enclosed_real inx.1.2.1).2 (enclosed_real inx.1.2.2.1).1 (enclosed_real inx.1.2.2.1).2
    (fun i=>by simpa only [coreUnit] using caps i)
  change min (realUnit X.base.b0+∑i : Fin (r+3),if (2:ℕ) ≤ i.val then spectralTail v i else 0) (realUnit K)≤x v 2 at L
  rw [tail_remainder _ mass] at L
  exact (le_min (rep.trans (add_le_add_right m _)) le_rfl).trans L

theorem small_fixed_leaf {r d : ℕ} (d1 : 1≤d) (size : r≤d) (d4 : d≤4)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (X : FiveBox) (dom : boxDomain X.base) (inx : fiveInside X (spectralPoint v) (spectralTail v 2))
    (den : 0<md X.base.b1 (X.base.b1+S)+md X.base.h0 (X.base.b1+(fiveMoments d X.base X.f0).lower))
    (core : Matrix (Fin 3) (Fin 3) ℤ)
    (chk : FiveSpectral.coreCheckCorner (coreBox X) core (fun i=>FiveSpectral.q (cornerLoads (d+3) X i)) (waterBudget d X)=true)
    (miss : waterBudget d X≤X.base.b0+(bounds X.base).miss) : 7/9+2/(9*((d+3:ℕ):ℝ))<rho v 2 := by
  have b := water_budget_bound d1 size v vp ord mass X dom inx den
  have x' := cyclic_integer_payoff v vp ord mass X inx _ _ core chk (corner_loads_sound size d4 v vp ord mass X inx) miss
  have yp := universal_y_positive (by omega : 2<2+(r+3)) v vp
  apply (lt_div_iff₀ yp).mpr
  linarith only [b,x']

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
