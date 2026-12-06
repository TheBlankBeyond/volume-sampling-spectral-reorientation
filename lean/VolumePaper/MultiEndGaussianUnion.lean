import VolumePaper.MultiEndGaussianChiSquare
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace VolumePaper.MultiEnd
open Real Finset MeasureTheory
open scoped BigOperators

/-- Rational certificates for the Gaussian distance and whitening union
bounds in the finite positive-spectrum comparison. -/
theorem gaussian_union_rate :
    1/2 < 9*((7:ℝ)/2-1-log (7/2))/2-4*log 3-log 2 := by
  have l2 := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 6
  have l3 := Real.log_div_le_sum_range_add (x:=1/2) (by norm_num) (by norm_num) 8
  have l7 := Real.log_div_le_sum_range_add (x:=5/9) (by norm_num) (by norm_num) 9
  norm_num [sum_range_succ] at l2 l3 l7
  linarith

/-- The simultaneous Gaussian failure probability after combinatorial
counting. Each event has a tested codimension d at least the batch size
h, and h≥3√t. -/
theorem gaussian_many_tests {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t h : ℕ) (d : ι → ℕ)
    (span : ∀i,h≤d i) (size : 3*Real.sqrt t≤h)
    (tests : Fintype.card ι ≤ 3^(4*t)*2^t) (F : ι → Set Ω)
    (bad : ∀i,μ.real (F i) ≤ exp (-((h:ℝ)*(d i)*((7:ℝ)/2-1-log (7/2))/2))) :
    μ.real (⋃i,F i) ≤ exp (-(t:ℝ)/2) := by
  let b := (7:ℝ)/2-1-log (7/2)
  have bp : 0<b := by
    have : log ((7:ℝ)/2)<7/2-1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
    dsimp [b]; linarith
  have hs : 9*(t:ℝ)≤(h:ℝ)^2 := by
    have sq := pow_le_pow_left₀ (by positivity : 0≤3*Real.sqrt (t:ℝ)) size 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg t)] at sq
    linarith
  have each (i : ι) : μ.real (F i)≤exp (-(9*(t:ℝ)*b/2)) := by
    apply (bad i).trans (Real.exp_le_exp.mpr ?_)
    have hd : (h:ℝ)≤d i := by exact_mod_cast span i
    have mult := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg h)
    have sc : 9*(t:ℝ)≤(h:ℝ)*(d i) := hs.trans (by simpa [pow_two] using mult)
    change -((h:ℝ)*(d i)*b/2) ≤ -(9*(t:ℝ)*b/2)
    nlinarith only [mul_le_mul_of_nonneg_right sc bp.le]
  have summ := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_const,card_univ,nsmul_eq_mul] at summ
  have cnt : (Fintype.card ι:ℝ) ≤ (3:ℝ)^(4*t)*2^t := by exact_mod_cast tests
  have lip := mul_le_mul_of_nonneg_right cnt (Real.exp_pos (-(9*(t:ℝ)*b/2))).le
  apply ((measureReal_iUnion_fintype_le (μ:=μ) F).trans (summ.trans lip)).trans
  rw [←show exp (((4*t:ℕ):ℝ)*log 3)=(3:ℝ)^(4*t) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ←show exp ((t:ℝ)*log 2)=(2:ℝ)^t by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  push_cast
  have rate := gaussian_union_rate.le
  change 1/2 ≤ 9*b/2-4*log 3-log 2 at rate
  nlinarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg t)]

/-- The count failure estimate and the Davidson--Szarek lower singular
value failure estimate strictly sum to less than one for t≥64. -/
theorem gaussian_joint_failure_lt_one {t : ℕ} (ht : 64≤t) :
    exp (-(t:ℝ)/2)+exp (-((1-Real.sqrt (9/10))^2*t/2))<1 := by
  have t64 : (64:ℝ)≤t := by exact_mod_cast ht
  have root : Real.sqrt ((9:ℝ)/10)≤19/20 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/20)
    (by linarith : 1/20≤1-Real.sqrt (9/10)) 2
  have e1 : 32≤(t:ℝ)/2 := by linarith
  have e2 : 2/25≤(1-Real.sqrt ((9:ℝ)/10))^2*t/2 := by
    nlinarith only [mul_le_mul sq t64 (by norm_num : (0:ℝ)≤64) (sq_nonneg (1-Real.sqrt ((9:ℝ)/10)))]
  have inv (x a : ℝ) (ax : a≤x) (a0 : 0≤a) : exp (-x)≤1/(1+a) := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by linarith)
    have e := Real.add_one_le_exp x
    linarith
  have h1 := inv ((t:ℝ)/2) 32 e1 (by norm_num)
  have h2 := inv ((1-Real.sqrt ((9:ℝ)/10))^2*t/2) (2/25) e2 (by norm_num)
  rw [←neg_div] at h1
  linarith

#print axioms gaussian_union_rate
#print axioms gaussian_many_tests
#print axioms gaussian_joint_failure_lt_one
end VolumePaper.MultiEnd
