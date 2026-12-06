import VolumePaper.MultiEndSharpSpectralPrefix
import VolumePaper.MultiEndSharpPopulationBounds

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Explicit inverse-prefix bound on the true normalized physical game,
including the exact weak-head cutoff and balanced row populations. -/
theorem large_direct_quantile {k m : ℕ} (hk : 0<k) (hm : 0<m) (v : Fin (k+m)→ℝ)
    (vp : ∀i,0<v i) (hs : Antitone v) (norm : elementary v (k+1)=elementary v k)
    (large : 202500*(x v k)^2≤k) :
    let S := ∑j : Fin m,v (j.natAdd k)
    let H := x v k
    let R := Real.sqrt (H*S)
    ∀t : ℕ,1600≤t → 256*R≤t → 8*t≤k → (tm : t≤m) →
      (k:ℝ)*v ⟨k+t-1,by omega⟩≤84*H/Real.sqrt t+167*H*R/t := by
  let S := ∑j : Fin m,v (j.natAdd k)
  let H := x v k
  let R := Real.sqrt (H*S)
  let L := H/R
  have mass := normalized_mass_bounds hk hm v vp norm
  have SH : S≤H := by
    apply x_lower_of_orientation (by omega) v vp 1 (by simp [Orthogonal,Parseval])
    exact fun I hi => pca_tail_floor v vp hs 1 (by simp [Orthogonal,Parseval]) I hi
  have S1 : 1≤S := mass.1
  have H1 : 1≤H := S1.trans SH
  have hp : 0<H := by linarith only [H1]
  have sp : 0<S := by linarith only [S1]
  have rp : 0<R := Real.sqrt_pos.mpr (mul_pos hp sp)
  have rs : R^2=H*S := Real.sq_sqrt (mul_pos hp sp).le
  have lp : 0<L := div_pos hp rp
  have corr : H/L=R := by dsimp [L]; field_simp
  have LS : L*S=R := by dsimp only [L]; field_simp; nlinarith only [rs]
  have SR : S≤R := by nlinarith only [rs,mul_le_mul_of_nonneg_right SH sp.le,rp,sp]
  have RH : R≤H := by nlinarith only [rs,mul_le_mul_of_nonneg_left SH hp.le,rp,hp]
  have ar : R≥1 := S1.trans SR
  let heads (i : Fin k) := v (i.castAdd m)
  have sort : Antitone heads := fun _ _ hij => hs (by exact hij)
  obtain ⟨l,lk,cut,strong⟩ := sharp_head_cut heads (fun j=>vp _) sort lp mass.2
  change (l:ℝ)≤(1+L)*S at cut
  have lw : (l:ℝ)≤2*R := by nlinarith only [cut,LS,SR]
  have sm : 1000*l≤k := by
    exact_mod_cast (show 1000*(l:ℝ)≤k by
      change 202500*H^2≤k at large
      nlinarith only [large,lw,RH,mul_le_mul_of_nonneg_left H1 hp.le,hp])
  change ∀t : ℕ,1600≤t → 256*R≤t → 8*t≤k → (tm : t≤m) →
    (k:ℝ)*v ⟨k+t-1,by omega⟩≤84*H/Real.sqrt t+167*H*R/t
  intro t ht early tk tm
  change 256*R≤t at early
  have lt : l≤t := by exact_mod_cast (show (l:ℝ)≤t by linarith only [early,lw,rp])
  let h := ⌈3*Real.sqrt t⌉₊
  have hslo : 3*Real.sqrt (t:ℝ)≤h := Nat.le_ceil _
  have hshi := Nat.ceil_lt_add_one (show 0≤3*Real.sqrt (t:ℝ) by positivity)
  have hn : 0<h := Nat.ceil_pos.mpr (by have := (show (0:ℝ)<t by exact_mod_cast (by omega : 0<t)); positivity)
  let g := (t+(k-l))/(4*t)
  let e := (t+(k-l)+4*t-1)/(4*t)
  have ⟨g2,bal,dens⟩ := sharp_population_bounds (by omega : 0<t) lt tk sm
  have gp : 0<(g:ℝ) := by exact_mod_cast (show 0<g by change 2≤g at g2; omega)
  let w := v ⟨k+t-1,by omega⟩
  have line := sharp_spectral_prefix ht hn hslo tm lk lt (by omega) v vp hs lp
    (fun i => strong ⟨i.val,by omega⟩ i.isLt)
  change ((9/10:ℝ)*t/w⁻¹)*(((t-l:ℕ):ℝ)-h-2*(H/g)*(L⁻¹*e))≤
    (7/2:ℝ)*(H/g)*((t:ℝ)-(t-l:ℕ)+h+2*(H/g)*(L⁻¹*e)) at line
  rw [Nat.cast_sub lt,div_inv_eq_mul] at line
  have line' : ((9/10:ℝ)*t*w)*((t:ℝ)-l-h-2*(H/g)*(L⁻¹*e))≤
    (7/2:ℝ)*(H/g)*((l:ℝ)+h+2*(H/g)*(L⁻¹*e)) := by simpa only [sub_sub_cancel] using line
  exact sharp_quantile_arithmetic ht (by exact_mod_cast hk) gp lp hp (vp _) (by exact_mod_cast bal)
    dens corr.le ar early lw hshi.le line'

#print axioms large_direct_quantile
end VolumePaper.MultiEnd
