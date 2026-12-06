import VolumePaper.MultiEndGaussianUnion

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory

/-- Grouping the at most 2^t internal Gaussian tests before counting the
at most 3^(4t) physical pairs gives the same finite entropy cost. -/
theorem gaussian_grouped_tests {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t h : ℕ) (d v : ι → ℕ)
    (span : ∀i,h≤d i) (room : ∀i,v i≤t) (size : 3*sqrt t≤h)
    (count : Fintype.card ι≤3^(4*t)) (F : ι → Set Ω)
    (bad : ∀i, μ.real (F i) ≤ (2:ℝ)^(v i)*exp (-((h:ℝ)*(d i)*((7:ℝ)/2-1-log (7/2))/2))) :
    μ.real (⋃i,F i)≤exp (-(t:ℝ)/2) := by
  let b := (7:ℝ)/2-1-log (7/2)
  have bp : 0≤b := by
    exact sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by norm_num))
  have hs : 9*(t:ℝ)≤(h:ℝ)^2 := by
    have sq := pow_le_pow_left₀ (by positivity : 0≤3*Real.sqrt (t:ℝ)) size 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg t)] at sq
    linarith
  let c := exp (-(9*(t:ℝ)*b/2))
  have each (i : ι) : μ.real (F i)≤(2:ℝ)^t*c := by
    apply (bad i).trans
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (room i)) _ (exp_pos _).le (by positivity)
    apply Real.exp_le_exp.mpr
    have hd : (h:ℝ)≤d i := by exact_mod_cast span i
    have sc : 9*(t:ℝ)≤(h:ℝ)*(d i) := hs.trans
      (by simpa [pow_two] using mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg h))
    change -((h:ℝ)*(d i)*b/2) ≤ -(9*(t:ℝ)*b/2)
    nlinarith only [mul_le_mul_of_nonneg_right sc bp]
  have summed := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_const,card_univ,nsmul_eq_mul] at summed
  have cnt : (Fintype.card ι:ℝ)≤(3:ℝ)^(4*t) := by exact_mod_cast count
  have cost := mul_le_mul_of_nonneg_right cnt (show 0≤(2:ℝ)^t*c by dsimp [c]; positivity)
  apply ((measureReal_iUnion_fintype_le (μ:=μ) F).trans (summed.trans cost)).trans
  dsimp only [c]
  rw [←show exp (((4*t:ℕ):ℝ)*log 3)=(3:ℝ)^(4*t) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ←show exp ((t:ℝ)*log 2)=(2:ℝ)^t by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  push_cast
  have rate := gaussian_union_rate.le
  change 1/2 ≤ 9*b/2-4*log 3-log 2 at rate
  nlinarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg t)]

#print axioms gaussian_grouped_tests
end VolumePaper.MultiEnd
