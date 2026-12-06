import VolumePaper.MultiEndSharpReserveQuantile
import VolumePaper.MultiEndSharpThinSummation
import VolumePaper.MultiEndWeightScreen
import VolumePaper.MultiEndTailSplit
import VolumePaper.MultiEndFiniteRange

namespace VolumePaper.MultiEnd
open Finset Real Matrix VolumePaper.Model
open scoped BigOperators

/-- A harmonic reserve in the intermediate strong heads controls the true
prescribed spectrum in the thin-omission range. -/
theorem thin_normalized_omission {k m : ℕ} (hm : 1000000≤m) (thin : 16*m<k)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (hs : Antitone v) (norm : elementary v (k+1)=elementary v k) :
    1/999 < (x v k/k)*sqrt m := by
  by_contra! tiny
  let H := x v k
  let q := H/k
  let W := tailWeight v
  let S := ∑i : Fin m,v (i.natAdd k)
  let A := v ⟨k,by omega⟩
  change q*sqrt (m:ℝ)≤1/999 at tiny
  have hk : 0<k := by omega
  have mp : 0<m := by omega
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have mz : 0<(m:ℝ) := by exact_mod_cast mp
  have root : 0<sqrt (m:ℝ) := sqrt_pos.mpr mz
  have root1 : 1000≤sqrt (m:ℝ) := (Real.le_sqrt (by norm_num) mz.le).mpr (by exact_mod_cast hm)
  have msq := Real.sq_sqrt mz.le
  have S1 : 1≤S := (normalized_mass_bounds hk mp v vp norm).1
  have SH : S≤H := by
    apply x_lower_of_orientation (by omega) v vp 1 (by simp [Orthogonal,Parseval])
    exact fun I hi => pca_tail_floor v vp hs 1 (by simp [Orthogonal,Parseval]) I hi
  have HP : 0<H := by linarith only [S1,SH]
  have qp : 0<q := div_pos HP kp
  have hq : H=q*k := by dsimp only [q]; field_simp
  have wp : 0<W := (tail_weight_comparison mp v vp hs).1
  have WS : W≤S := (tail_weight_comparison mp v vp hs).2.1
  have qsmall : q≤1/900000 := by nlinarith only [mul_le_mul_of_nonneg_left root1 qp.le,tiny]
  have budget := coarse_weight_screen hk mp v vp hs norm (by norm_num : (0:ℝ)<1/999) (by
    rw [min_eq_right (by omega : m≤k)]
    exact (le_div_iff₀ root).mpr tiny)
  have wcap := budget.1
  simp only [min_eq_right (by omega : m≤k)] at wcap
  change W≤2+10*(1/999)*sqrt m at wcap
  have area : q*W≤1/50000 := by nlinarith only [mul_le_mul_of_nonneg_left wcap qp.le,qsmall,tiny]
  have big : 8*W<(k:ℝ) := by
    have tk : 16*(m:ℝ)<k := by exact_mod_cast thin
    have sm : sqrt (m:ℝ)≤m := (Real.sqrt_le_iff).mpr ⟨mz.le,by nlinarith only [mul_le_mul_of_nonneg_left (show (1:ℝ)≤m by exact_mod_cast mp) mz.le]⟩
    have base : (1000000:ℝ)≤m := by exact_mod_cast hm
    linarith only [tk,sm,wcap,base]
  have ap : 0<A := vp _
  have cap : A≤4*q*S := by
    have screen := first_tail_budget hk mp v vp hs norm
    change (k+1:ℝ)*A≤H*(W*(1+A)+1) at screen
    rw [hq] at screen
    have bound : A≤q*(W*(1+A)+1) := by
      apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
      nlinarith only [screen,ap]
    have amax := mul_le_mul_of_nonneg_right area ap.le
    have bmax := mul_le_mul_of_nonneg_left WS qp.le
    have qS := le_mul_of_one_le_right qp.le S1
    nlinarith only [bound,amax,bmax,qS,ap]
  have head := normalized_exclusion_budget hk mp v vp norm
  obtain ⟨l,lw,_,protect⟩ := sharp_reserved_quantile_budget (by omega : 16≤k) v vp hs (γ:=1) wp le_rfl head big
  let F := extendedTail (fun i : Fin m=>v (i.natAdd k))
  apply thin_sum_contradiction hm qp wp S1 WS qsmall area tiny F (extended_tail_total _).symm
  · intro j jm
    change extendedTail _ j≤_
    rw [extendedTail,dif_pos jm]
    exact (hs (show (⟨k,by omega⟩ : Fin (k+m))≤(⟨j,jm⟩ : Fin m).natAdd k by change k≤k+j; omega)).trans cap
  · intro j jm ht early
    let t := j+1
    let h := ⌈3*sqrt t⌉₊
    have tp : 0<(t:ℝ) := by dsimp only [t]; positivity
    have zu : 40≤sqrt (t:ℝ) := (Real.le_sqrt (by norm_num) tp.le).mpr (by exact_mod_cast ht)
    have sq := Real.sq_sqrt tp.le
    have hlo : 3*sqrt (t:ℝ)≤h := Nat.le_ceil _
    have hn : 0<h := Nat.ceil_pos.mpr (by positivity)
    have hu : (h:ℝ)≤3*sqrt t+1 := (Nat.ceil_lt_add_one (show 0≤3*sqrt (t:ℝ) by positivity)).le
    let P := (l:ℝ)+64*q*W+h
    have amount : P≤2*W+3*sqrt t+2 := by dsimp only [P]; nlinarith only [lw,area,hu]
    have room : 4*P≤t := by
      change 256*W≤(t:ℝ) at early
      nlinarith only [amount,early,mul_le_mul_of_nonneg_right zu (sqrt_nonneg (t:ℝ)),sq,
        show (1600:ℝ)≤t by exact_mod_cast ht]
    have net := protect t h ht (by dsimp only [t]; omega) (by dsimp only [t]; omega) hn hlo
    simp only [mul_one] at net
    have net' := net room
    change (t:ℝ)*v ⟨k+t-1,by dsimp only [t]; omega⟩≤125*q*P at net'
    have idx : (⟨k+t-1,by dsimp only [t]; omega⟩ : Fin (k+m))=(⟨j,jm⟩ : Fin m).natAdd k := Fin.ext (by simp [t])
    rw [idx] at net'
    change extendedTail _ j≤400*q/sqrt t+250*q*W/t
    rw [extendedTail,dif_pos jm]
    apply le_of_mul_le_mul_right (a:=(t:ℝ)) _ tp
    have divz : 400*q/sqrt t*(t:ℝ)=400*q*sqrt t := by nth_rw 2 [←sq]; field_simp
    rw [add_mul,divz,div_mul_cancel₀ _ tp.ne']
    have upp := mul_le_mul_of_nonneg_left amount (show 0≤125*q by positivity)
    nlinarith only [net',upp,mul_le_mul_of_nonneg_left zu qp.le,qp]

/-- The explicit 1/(1000√m) thin-omission clause of Theorem 8.3. -/
theorem physical_thin_omission_1000 {k m : ℕ} (hm : 0<m) (thin : 16*m<k)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) : 1/(1000*sqrt (m:ℝ))≤rho v k := by
  have hk : 0<k := by omega
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have pos := sqrt_pos.mpr mp
  by_cases low : m≤1000000
  · have ss : sqrt (m:ℝ)≤1000 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by exact_mod_cast low⟩
    have max := mul_le_mul_of_nonneg_right ss pos.le
    rw [←pow_two,sq_sqrt mp.le] at max
    exact (one_div_le_one_div_of_le mp max).trans (elementary_omission_floor hk hm v vp)
  obtain ⟨w,wp,hs,norm,ratio⟩ := normalized_sorted_representative (by omega : k<k+m) v vp
  have upper := thin_normalized_omission (by omega) thin w wp hs norm
  have eq : x w k/(k:ℝ)*sqrt (m:ℝ)=(x w k*sqrt m)/k := by ring
  rw [eq,lt_div_iff₀ kp] at upper
  have ek := universal_elementary_positive (Nat.le_add_right k m) w wp
  rw [←ratio,rho,show y w k=(k+1:ℝ) by simp [y,norm,ek.ne']]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have big : (999:ℝ)≤k := by exact_mod_cast (by omega : 999≤k)
  nlinarith only [upper,big]

#print axioms physical_thin_omission_1000
end VolumePaper.MultiEnd
