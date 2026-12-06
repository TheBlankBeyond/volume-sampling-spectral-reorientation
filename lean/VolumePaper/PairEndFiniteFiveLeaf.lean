import VolumePaper.PairEndFiniteFiveChecked
import VolumePaper.PairEndFiniteFivePhysicalBounds

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem five_leaf_ratio {r d : ℕ} (d1 : 1≤d) (size : r≤d) (round : roundedTailCount (r+3)≤d+3)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (dom : boxDomain B) (inx : inside B (spectralPoint v)) (f0 f1 : ℤ)
    (fl : realUnit f0≤spectralTail v 2) (fh : spectralTail v 2≤realUnit f1)
    (k : Mark) (ne : k≠.empty) (ok : fivePass d B f0 f1 k=true)
    (den : 0<md B.b1 (B.b1+S)+md B.h0 (B.b1+(fiveMoments d B f0).lower)) :
    7/9+2/(9*((d+3:ℕ):ℝ))<rho v 2 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  let U := (waterfilledTail d (realUnit B.a0) (realUnit B.j0) (realUnit f0)).U d
  let R := (p.b+U)/(p.b+u)
  let c : ℝ := 7/9+2/(9*((d+3:ℕ):ℝ))
  let T := (c+1/10000000)*y v 2
  let q := fiveMoments d B f0
  have yp := universal_y_positive (by omega : 2<2+(r+3)) v vp
  have bp : 0<p.b := vp _
  obtain ⟨u0,_,_,_,_⟩ := physical_spectral_point_moments v vp ord mass
  obtain ⟨low,uf,fl',U1,ac,rc,rc3⟩ := five_physical_bounds d1 size v vp ord mass B dom inx f0 f1 fl fh den
  have cap := (physical_inflated_mean_cap v vp ord mass).1
  have du : 0<p.b+u := add_pos_of_pos_of_nonneg bp u0
  have Rp : 0≤R := div_nonneg (add_nonneg bp.le (u0.trans uf)) du.le
  have abs := block_target_budget (d+3) (by omega) (absoluteQuot B q) 3 3 (by decide) (by decide)
    (y v 2) yp.le (by simpa using ac)
  have rel := block_target_budget (d+3) (by omega) (newtonQuot B q (fiveLow B f1)) 1 9 (by decide) (by decide)
    (y v 2*R) (mul_nonneg yp.le Rp) (by simpa using rc)
  have tp : 0≤T := by dsimp [T,c];positivity
  have ta : T≤realUnit (fiveBounds d B f0 f1).absolute := by
    change c*y v 2+1/1000000≤realUnit (fiveBounds d B f0 f1).absolute at abs
    dsimp only [T];linarith only [cap,abs]
  have tr : T*R≤realUnit (fiveBounds d B f0 f1).relative := by
    change c*(y v 2*R)+1/1000000≤realUnit (fiveBounds d B f0 f1).relative at rel
    change y v 2*R≤3 at rc3
    dsimp only [T];nlinarith only [rel,rc3]
  have closed := five_checked_pair d1 size round v vp ord mass B dom inx f0 f1 fh k ne ok T tp low U uf fl' U1 ta tr
  have result : c+1/10000000≤rho v 2 := (le_div_iff₀ yp).mpr closed
  change c<rho v 2
  linarith only [result]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
