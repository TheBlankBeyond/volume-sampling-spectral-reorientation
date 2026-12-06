import VolumePaper.MultiEndGaussianSharpCounts

namespace VolumePaper.MultiEnd
open Finset Real
open scoped BigOperators

/-- The contiguous harmonic sum is bounded by one plus log of its natural
upper endpoint. The proof telescopes the scalar logarithm inequality. -/
theorem direct_harmonic_upper (n : ℕ) :
    (∑j∈range n,1/((j:ℝ)+1))≤1+log (max (n:ℝ) 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hn : n=0
    · subst n; norm_num
    have n1 : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
    have pos : 0<(n:ℝ) := by linarith
    have next : 0<(n:ℝ)+1 := by positivity
    have loglim := Real.log_le_sub_one_of_pos (div_pos pos next)
    rw [Real.log_div pos.ne' next.ne'] at loglim
    rw [max_eq_left n1] at ih
    rw [Nat.cast_add_one,max_eq_left (by linarith)]
    have identity : (n:ℝ)/(n+1)-1=-(1/(n+1)) := by field_simp; ring
    rw [identity] at loglim
    linarith

theorem direct_growth_log_budget {H S k : ℝ} (S1 : 1≤S) (SH : S≤H) (large : 202500*H^2≤k) :
    H*sqrt (H*S)*(1+log k)≤(24/202500:ℝ)*k*S := by
  let Y := sqrt H
  let D := k/(202500*H^2)
  have hp : 0<H := by linarith only [S1,SH]
  have sp : 0<S := by linarith only [S1]
  have hp2 := sq_pos_of_pos hp
  have yp : 0<Y := Real.sqrt_pos.mpr hp
  have Y1 : 1≤Y := (Real.le_sqrt (by norm_num) hp.le).mpr (by nlinarith only [S1,SH])
  have D1 : 1≤D := (one_le_div (by positivity)).mpr large
  have dp : 0<D := by linarith only [D1]
  have ys : Y^2=H := Real.sq_sqrt hp.le
  have krep : k=202500*H^2*D := by dsimp [D]; field_simp
  have mu : log (202500:ℝ)≤18 := by
    have cap := Real.log_le_log (by norm_num : 0<(202500:ℝ)) (by norm_num : (202500:ℝ)≤2^18)
    rw [Real.log_pow] at cap
    have ln := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at cap ln
    linarith
  have logeq : log k=log 202500+4*log Y+log D := by
    rw [krep,Real.log_mul (by positivity) dp.ne',Real.log_mul (by norm_num) (by positivity),
      ←ys,Real.log_pow,Real.log_pow]
    ring
  have ysmall : Y≤Y*D := le_mul_of_one_le_right yp.le D1
  have dsmall : D≤Y*D := le_mul_of_one_le_left dp.le Y1
  have both : 1≤Y*D := Y1.trans ysmall
  have logbound : 1+log k≤24*(Y*D) := by
    linarith only [logeq,mu,Real.log_le_sub_one_of_pos yp,Real.log_le_sub_one_of_pos dp,ysmall,dsmall,both]
  have rs : sqrt S≤S := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨sp.le,?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left S1 sp.le]
  have shift : sqrt (H*S)≤Y*S := by rw [Real.sqrt_mul hp.le]; exact mul_le_mul_of_nonneg_left rs yp.le
  have qty := mul_le_mul_of_nonneg_left logbound (show 0≤H*sqrt (H*S) by positivity)
  have qt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left shift hp.le) (show 0≤24*(Y*D) by positivity)
  apply (qty.trans qt).trans_eq
  rw [krep,←ys]
  ring

#print axioms direct_harmonic_upper
#print axioms direct_growth_log_budget
end VolumePaper.MultiEnd
