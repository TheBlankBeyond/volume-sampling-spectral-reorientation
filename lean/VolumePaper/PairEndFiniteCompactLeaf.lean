import VolumePaper.PairEndFiniteCompactChecked

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem finite_leaf_ratio {m d : ℕ} (d2 : 2≤d) (size : m≤d) (round : roundedTailCount (m+2)≤d+2)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (dom : boxDomain B) (inx : inside B (spectralPoint v)) (k : Mark) (ne : k≠.empty)
    (ok : pass (d+2) B k=true)
    (denPos : 0<md B.b1 (B.b1+S)+md B.h0 (B.b1+(moments (d+2) B).lower)) :
    7/9+2/(9*((d+2:ℕ):ℝ))<rho v 2 := by
  let p := spectralPoint v
  let u := elementary (spectralTail v) 2
  let U := finiteU d p.a p.j
  let R := (p.b+U)/(p.b+u)
  let c : ℝ := 7/9+2/(9*((d+2:ℕ):ℝ))
  let T := (c+1/10000000)*y v 2
  have yp := universal_y_positive (by omega : 2<2+(m+2)) v vp
  obtain ⟨bp,_,_,_,_,_,_,f⟩ := physical_spectral_point_domain v vp ord mass
  obtain ⟨u0,uu,l₁,l₂,h₃⟩ := physical_spectral_point_moments v vp ord mass
  obtain ⟨low,_,_⟩ := rounded_tail_moment_bounds B p inx f dom u (elementary (spectralTail v) 3) u0 l₁ l₂ h₃
  obtain ⟨ac,rc,uf,fl,U1⟩ := sorted_finite_bounds d2 size v vp ord B dom mass inx denPos
  have cap := physical_inflated_mean_cap v vp ord mass
  have Udiff : U≤dustU p.a p.j := by
    dsimp only [U,finiteU,dustU]
    linarith only [div_nonneg (sq_nonneg (1-p.a-p.j)) (Nat.cast_nonneg (α:=ℝ) d)]
  have du : 0<p.b+u := add_pos_of_pos_of_nonneg bp u0
  have Rp : 0≤R := div_nonneg (add_nonneg bp.le (u0.trans uf)) du.le
  have rc3 : y v 2*R≤3 := (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right Udiff p.b) du.le) yp.le).trans cap.2
  have abs := block_target_budget (d+2) (by omega) (absoluteQuot B (moments (d+2) B)) 3 3 (by decide) (by decide)
    (y v 2) yp.le (by simpa using ac)
  have rel := block_target_budget (d+2) (by omega) (relativeQuot B (moments (d+2) B)) 1 9 (by decide) (by decide)
    (y v 2*R) (mul_nonneg yp.le Rp) (by simpa using rc)
  have tp : 0≤T := by dsimp [T,c];positivity
  have ta : T≤realUnit (blockBounds (d+2) B).absolute := by
    change c*y v 2+1/1000000≤realUnit (blockBounds (d+2) B).absolute at abs
    dsimp only [T];linarith only [cap.1,abs]
  have tr : T*R≤realUnit (blockBounds (d+2) B).relative := by
    change c*(y v 2*R)+1/1000000≤realUnit (blockBounds (d+2) B).relative at rel
    dsimp only [T];nlinarith only [rel,rc3]
  have closed := finite_checked_pair d2 size round v vp ord mass B dom inx k ne ok T tp low uf fl U1 ta tr
  have result : c+1/10000000≤rho v 2 := (le_div_iff₀ yp).mpr closed
  change c<rho v 2
  linarith only [result]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

