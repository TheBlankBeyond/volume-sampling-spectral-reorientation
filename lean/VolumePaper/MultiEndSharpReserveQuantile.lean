import VolumePaper.MultiEndSharpReserveSpectral
import VolumePaper.MultiEndScaledHeadCut
import VolumePaper.MultiEndConcentratedBranch

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- The balanced physical populations do not amplify the ridge correction:
its product with the normalized game budget is bounded by a constant
times the budget divided by the strong-head cap. -/
private theorem balanced_prefix_budgets {k t r : ℕ} (tp : 0<t) (low : k≤3*r)
    (pop : 4*t≤t+r) {L H : ℝ} (lp : 0<L) (hn : 0≤H) (kp : 0<(k:ℝ)) :
    let a : ℝ := ((t+r)/(4*t):ℕ)
    let D : ℝ := L⁻¹*((t+r+4*t-1)/(4*t):ℕ)
    let B := H/a
    B≤24*(H/k)*t ∧ B*D≤4*(H/L) := by
  let N := 4*t
  let K := t+r
  let a : ℝ := (K/N:ℕ)
  let e : ℝ := ((K+N-1)/N:ℕ)
  have np : 0<N := by dsimp [N]; omega
  have ap : 0<a := by dsimp only [a]; exact_mod_cast Nat.div_pos pop np
  have key := grouped_population_scales np pop
  have down : (K:ℝ)≤2*((N:ℝ)*a) := by dsimp only [a]; exact_mod_cast key.1
  have up : (N:ℝ)*e≤2*K := by dsimp only [e]; exact_mod_cast key.2
  have cpp : 0<(N:ℝ) := by exact_mod_cast np
  have cap : e≤4*a := by
    apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ cpp
    linarith only [up,down]
  have kw : (k:ℝ)≤24*(t:ℝ)*a := by
    have lo : (k:ℝ)≤3*r := by exact_mod_cast low
    dsimp only [K,N] at down
    push_cast at down
    nlinarith only [lo,down,(Nat.cast_nonneg t : (0:ℝ)≤t)]
  change H/a≤24*(H/k)*t ∧ (H/a)*(L⁻¹*e)≤4*(H/L)
  constructor
  · rw [div_le_iff₀ ap]
    field_simp [kp.ne']
    nlinarith only [mul_le_mul_of_nonneg_left kw hn]
  · have lim := mul_le_mul_of_nonneg_left cap hn
    calc H/a*(L⁻¹*e) = (H*e)/(a*L) := by ring
         _ ≤ (H*(4*a))/(a*L) := div_le_div_of_nonneg_right lim (mul_pos ap lp).le
         _ = _ := by field_simp <;> ring

/-- Pointwise all-spectrum quantile with an explicit weak-head and reserve
correction. Only the scalar head exclusion mass remains as input. -/
theorem sharp_reserved_quantile_budget {k m : ℕ} (hk : 16≤k) (v : Fin (k+m)→ℝ)
    (vp : ∀j,0<v j) (hs : Antitone v) {W γ : ℝ}
    (wp : 0<W) (scale : 1≤γ) (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤W)
    (big : 8*W<(k:ℝ)) :
    ∃l : ℕ,(l:ℝ)≤2*W ∧ (0<l → ∀j : Fin m,γ*v (j.natAdd k)≤1) ∧
      ∀(t h : ℕ) (_ht : 1600≤t) (_tm : t≤m),16*t≤k → 0<h → 3*Real.sqrt t≤h →
        let H := x v k
        let P := (l:ℝ)+64*γ*(H/k)*W+h
        4*P≤t → (t:ℝ)*v ⟨k+t-1,by omega⟩≤125*(H/k)*P := by
  let r := k/2
  have rp : 0<r := by dsimp [r]; omega
  have rk : 2*r≤k := by dsimp [r]; omega
  have kr : k≤3*r := by dsimp [r]; omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have gp : 0<γ := by linarith
  obtain ⟨l,ll,fit,strong,reserve,_,weak⟩ := scaled_head_cut rp rk v vp hs wp scale head big
  refine ⟨l,ll,weak,?_⟩
  intro t h ht tm tk hp size
  let H := x v k
  let P := (l:ℝ)+64*γ*(H/k)*W+h
  change 4*P≤t → _
  intro large
  let L := (k:ℝ)/(4*γ*W)
  let d := (k:ℝ)/(8*γ*W)
  have lp : 0<L := div_pos kp (by positivity)
  have dp : 0<d := div_pos kp (by positivity)
  have nn : 0≤H := universal_x_nonnegative (by omega) v vp
  have hn : 0≤H/k := div_nonneg nn kp.le
  have pop : 4*t≤t+r := by dsimp [r]; omega
  have correction : 0≤64*γ*(H/k)*W := by positivity
  have lt : l≤t := by
    dsimp only [P] at large
    exact_mod_cast (show (l:ℝ)≤t by linarith only [large,correction,(Nat.cast_nonneg h : (0:ℝ)≤h),(Nat.cast_nonneg l : (0:ℝ)≤l)])
  let a : ℝ := ((t+r)/(4*t):ℕ)
  let D : ℝ := L⁻¹*((t+r+4*t-1)/(4*t):ℕ)
  let B := H/a
  let atom := v ⟨k+t-1,by omega⟩
  have pp : 0<atom := vp _
  have low := sharp_reserved_spectral_prefix ht hp size tm fit lt pop v vp hs lp dp strong reserve
  change (((9/10:ℝ)*t)/atom⁻¹)*(((t-l:ℕ):ℝ)-H/d-h-2*B*D)≤
    (7/2:ℝ)*B*((t:ℝ)-(t-l:ℕ)+H/d+h+2*B*D) at low
  rw [div_inv_eq_mul,Nat.cast_sub lt] at low
  obtain ⟨bmax,bd⟩ := balanced_prefix_budgets (by omega : 0<t) kr pop lp nn kp
  change B≤24*(H/k)*t at bmax
  change B*D≤4*(H/L) at bd
  have e1 : H/d=8*γ*(H/k)*W := by dsimp only [d]; field_simp <;> ring
  have e2 : H/L=4*γ*(H/k)*W := by dsimp only [L]; field_simp <;> ring
  rw [e2] at bd
  let T := (l:ℝ)+H/d+h+2*B*D
  have below : T≤P := by
    dsimp only [T,P]
    rw [e1]
    nlinarith only [bd,mul_nonneg (mul_nonneg gp.le hn) wp.le]
  have half : (3*(t:ℝ))/4≤(t:ℝ)-T := by linarith only [large,below]
  have bn : 0≤B := div_nonneg nn (Nat.cast_nonneg _)
  have canonical : ((9/10:ℝ)*t*atom)*((t:ℝ)-T)≤(7/2:ℝ)*B*T := by
    dsimp only [T]; linarith only [low]
  have pnon : 0≤P := by dsimp only [P]; positivity
  have paid := (mul_le_mul_of_nonneg_left half (show 0≤(9/10:ℝ)*t*atom by positivity)).trans
    (canonical.trans (mul_le_mul_of_nonneg_left below (mul_nonneg (by norm_num) bn)))
  have max := mul_le_mul_of_nonneg_right bmax pnon
  have tpp : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  change (t:ℝ)*atom≤125*(H/k)*P
  apply le_of_mul_le_mul_left (a:=(t:ℝ)) _ tpp
  nlinarith only [paid,max,mul_nonneg (mul_nonneg hn pnon) tpp.le]

#print axioms sharp_reserved_quantile_budget
end VolumePaper.MultiEnd
