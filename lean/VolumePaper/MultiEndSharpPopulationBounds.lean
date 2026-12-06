import VolumePaper.MultiEndSharpHeadScreen

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Balanced integer replication retains coefficient 7/50 on the raw
Gram, and increases its ridge debit by at most 3/2. -/
theorem sharp_population_bounds {k t l : ℕ} (tp : 0<t) (lt : l≤t) (tk : 8*t≤k) (small : 1000*l≤k) :
    let g := (t+(k-l))/(4*t)
    let e := (t+(k-l)+4*t-1)/(4*t)
    2≤g ∧ 2*e≤3*g ∧ (7/50:ℝ)*k ≤ (9/10:ℝ)*t*g := by
  let N := 4*t
  let K := t+(k-l)
  let g := K/N
  let e := (K+N-1)/N
  have np : 0<N := by dsimp [N]; omega
  have g2 : 2≤g := (Nat.le_div_iff_mul_le np).mpr (by dsimp [N,K]; omega)
  have next : e≤g+1 := by
    calc (K+N-1)/N≤(K+N)/N := Nat.div_le_div_right (by omega)
         _ = g+1 := Nat.add_div_right _ np
  refine ⟨g2,show 2*e≤3*g by omega,?_⟩
  have mod := Nat.mod_lt K np
  have spec := Nat.div_add_mod K N
  change N*g+K%N=K at spec
  have loss : K≤N*g+N := by omega
  change t+(k-l)≤(4*t)*g+4*t at loss
  have cast := (show (t:ℝ)+(k-l:ℕ)≤(4*(t:ℝ))*g+4*t by exact_mod_cast loss)
  rw [Nat.cast_sub (by omega : l≤k)] at cast
  have tk' : 8*(t:ℝ)≤k := by exact_mod_cast tk
  have sm : 1000*(l:ℝ)≤k := by exact_mod_cast small
  change (7/50:ℝ)*k ≤ (9/10:ℝ)*t*g
  linarith only [cast,tk',sm]

/-- Once the Gaussian frame has been placed, this scalar supporting-line
calculation gives a summable pointwise bound on the actual tail atom. -/
theorem sharp_quantile_arithmetic {k t l h : ℕ} {g e H L R w : ℝ} (ht : 1600≤t)
    (kp : 0<(k:ℝ)) (gp : 0<g) (lp : 0<L) (hp : 0<H) (wp : 0<w)
    (balance : 2*e≤3*g) (density : (7/50:ℝ)*k≤(9/10:ℝ)*t*g)
    (root : H/L≤R) (rn : 1≤R) (early : 256*R≤t) (weak : (l:ℝ)≤2*R)
    (del : (h:ℝ)≤3*Real.sqrt t+1)
    (line : ((9/10:ℝ)*t*w)*((t:ℝ)-l-h-2*(H/g)*(L⁻¹*e))≤
      (7/2:ℝ)*(H/g)*((l:ℝ)+h+2*(H/g)*(L⁻¹*e))) :
    (k:ℝ)*w ≤ 84*H/Real.sqrt t+167*H*R/t := by
  let z := Real.sqrt (t:ℝ)
  let δ := (l:ℝ)+h+2*(H/g)*(L⁻¹*e)
  have zp : 0<z := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0<t))
  have tsq : z^2=t := Real.sq_sqrt (Nat.cast_nonneg t)
  have z40 : 40≤z := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg t)).mpr (by exact_mod_cast (by omega : 40^2≤t))
  have hl : 2*(H/g)*(L⁻¹*e)≤3*R := by
    calc 2*(H/g)*(L⁻¹*e) = (H/L)*(2*e/g) := by ring
         _ ≤ (H/L)*3 := mul_le_mul_of_nonneg_left ((div_le_iff₀ gp).mpr (by linarith only [balance])) (div_nonneg hp.le lp.le)
         _ ≤ _ := by linarith only [root]
  have dcap : δ≤3*z+6*R := by dsimp only [δ,z]; linarith only [hl,weak,del,rn]
  have q := mul_le_mul_of_nonneg_right z40 zp.le
  have dsmall : δ≤(t:ℝ)/10 := by nlinarith only [dcap,early,q,tsq]
  have space : 0≤(t:ℝ)-δ := by linarith only [dsmall,Nat.cast_nonneg (α:=ℝ) t]
  have fig := mul_le_mul_of_nonneg_right line gp.le
  have test : ((9/10:ℝ)*t*g)*w*((t:ℝ)-δ)≤7/2*H*δ := by
    convert fig using 1
    · dsimp only [δ]; ring
    · dsimp only [δ]; field_simp
  have bnd := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right density wp.le) space).trans test
  have dt : (9/10:ℝ)*t≤(t:ℝ)-δ := by linarith only [dsmall]
  have scale := (mul_le_mul_of_nonneg_left dt (show (0:ℝ)≤7/50*k*w by positivity)).trans bnd
  have upr := mul_le_mul_of_nonneg_left dcap (show 0≤7/2*H by positivity)
  have last := scale.trans upr
  change (k:ℝ)*w ≤ 84*H/z+167*H*R/t
  have tn : 0<(t:ℝ) := by exact_mod_cast (by omega : 0<t)
  apply (le_of_mul_le_mul_right (a:=(t:ℝ)) _ tn)
  have divz : 84*H/z*(t:ℝ)=84*H*z := by rw [←tsq]; field_simp
  rw [add_mul,divz,div_mul_cancel₀ _ tn.ne']
  nlinarith only [last,mul_nonneg hp.le zp.le,mul_nonneg hp.le (show 0≤R by linarith)]

#print axioms sharp_population_bounds
#print axioms sharp_quantile_arithmetic
end VolumePaper.MultiEnd
