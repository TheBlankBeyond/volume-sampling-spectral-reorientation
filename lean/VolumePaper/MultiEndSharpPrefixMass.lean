import VolumePaper.MultiEndSharpLogBudget
import VolumePaper.MultiEndTailBudget

namespace VolumePaper.MultiEnd
open Real Finset
open scoped BigOperators

/-- The prefix accumulation retains its two distinct decay rates. -/
theorem direct_prefix_mass_arithmetic {n k : ℕ} {H S : ℝ} (S1 : 1≤S) (SH : S≤H)
    (large : 202500*H^2≤k) (nk : 8*n≤k) (F : ℕ→ℝ)
    (cap : ∀j<n,(k:ℝ)*F j≤2001/1000*H*S)
    (late : ∀j<n,1600≤j+1 → 256*sqrt (H*S)≤(j+1:ℕ) →
      (k:ℝ)*F j≤84*H/sqrt (j+1:ℕ)+167*H*sqrt (H*S)/(j+1:ℕ)) :
    (∑j∈range n,F j)≤18/100*S := by
  let R := sqrt (H*S)
  let N := 1600+⌈256*R⌉₊
  let C := 2001/1000*H*S
  have sp : 0<S := by linarith
  have hp : 0<H := by linarith
  have kp : 0<(k:ℝ) := by nlinarith only [large,sq_pos_of_pos hp]
  have k1 : 1≤(k:ℝ) := by nlinarith only [large,S1,SH,sq_nonneg (H-1)]
  have rp : 0<R := sqrt_pos.mpr (mul_pos hp sp)
  have cc : 0≤C := by dsimp [C]; positivity
  have rs : R^2=H*S := sq_sqrt (mul_pos hp sp).le
  have RH : R≤H := by nlinarith only [rs,mul_le_mul_of_nonneg_left SH hp.le,hp,rp]
  let term (j : ℕ) := (if j<N then C else 0)+84*H*(1/sqrt (j+1:ℕ))+167*H*R*(1/((j:ℝ)+1))
  have each (j : ℕ) (jn : j<n) : (k:ℝ)*F j≤term j := by
    by_cases early : j<N
    · dsimp only [term]
      rw [if_pos early]
      apply (cap j jn).trans
      change C≤C+84*H*(1/sqrt (j+1:ℕ))+167*H*R*(1/((j:ℝ)+1))
      linarith only [show 0≤84*H*(1/sqrt (j+1:ℕ)) by positivity,show 0≤167*H*R*(1/((j:ℝ)+1)) by positivity]
    · have ne : N≤j := by omega
      have ht : 1600≤j+1 := by dsimp only [N] at ne; omega
      have hr : 256*R≤(j+1:ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈256*R⌉₊≤j+1 by dsimp only [N] at ne; omega))
      simpa [term,early,div_eq_mul_inv] using late j jn ht hr
  have sum := sum_le_sum (s:=range n) (fun j jn => each j (mem_range.mp jn))
  simp only [term,sum_add_distrib,←mul_sum] at sum
  have initial : (∑j∈range n,if j<N then C else 0)≤(N:ℝ)*C := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ cc
    exact_mod_cast (card_le_card (show (range n).filter (fun j=>j<N)⊆range N from
      fun j hj=>mem_range.mpr (mem_filter.mp hj).2)).trans_eq (card_range N)
  have next := Nat.ceil_lt_add_one (show 0≤256*R by positivity)
  have Nbound : (N:ℝ)≤1601+256*R := by dsimp only [N]; push_cast; linarith only [next]
  have Hbd : H≤H^2 := by nlinarith only [mul_le_mul_of_nonneg_left (S1.trans SH) hp.le]
  have RHbd : R*H≤H^2 := by nlinarith only [mul_le_mul_of_nonneg_right RH hp.le]
  have first : (N:ℝ)*C≤(19/1000:ℝ)*(k:ℝ)*S := by
    have bound := mul_le_mul_of_nonneg_right Nbound cc
    have tmp : (1601+256*R)*(2001/1000*H)≤19/1000*(k:ℝ) := by nlinarith only [Hbd,RHbd,large,sq_nonneg H]
    exact bound.trans (by simpa [C,mul_assoc] using mul_le_mul_of_nonneg_right tmp sp.le)
  have sqk := sq_sqrt kp.le
  have sqn := sq_sqrt (Nat.cast_nonneg n)
  have krt : 450*H≤sqrt (k:ℝ) := (Real.le_sqrt (by positivity) kp.le).mpr (by nlinarith only [large])
  have roots : 14*sqrt (n:ℝ)≤5*sqrt (k:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    have fit : 8*(n:ℝ)≤k := by exact_mod_cast nk
    nlinarith only [sqn,sqk,fit,Nat.cast_nonneg (α:=ℝ) n]
  have scales := mul_le_mul krt roots (by positivity : 0≤14*sqrt (n:ℝ)) (sqrt_nonneg _)
  have kS := le_mul_of_one_le_right kp.le S1
  have middle := mul_le_mul_of_nonneg_left (root_prefix_sum n) (show 0≤84*H by positivity)
  have mlim : 84*H*(2*sqrt (n:ℝ))≤(134/1000:ℝ)*(k:ℝ)*S := by
    nlinarith only [scales,sqk,kS,kp]
  have ln : log (max (n:ℝ) 1)≤log k := Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _))
    (max_le (by exact_mod_cast (by omega : n≤k)) k1)
  have endsum := (direct_harmonic_upper n).trans (add_le_add (le_refl 1) ln)
  have last := mul_le_mul_of_nonneg_left endsum (show 0≤167*H*R by positivity)
  have lg := direct_growth_log_budget S1 SH large
  change H*R*(1+log k)≤_ at lg
  apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
  nlinarith only [sum,initial,first,middle,mlim,last,lg,mul_nonneg kp.le sp.le]

#print axioms direct_prefix_mass_arithmetic
end VolumePaper.MultiEnd
