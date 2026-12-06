import VolumePaper.MultiEndGaussianSharpCounts

namespace VolumePaper.MultiEnd
open Module Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem sharp_distance_union (t h : ℕ) (size : 3*sqrt t≤h) :
    let E := EuclideanSpace ℝ (Fin t)
    let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
    let bad (p : GaussianDistanceTest (4*t) t h) :=
      {x : Fin (4*t)→E | (fun i=>x (gaussianTestLabels p (.inr i)))∈simultaneousDistanceEvent
        (fun i=>x (gaussianTestLabels p (.inl i))) ((7/2:ℝ)*(t-p.val.1.card:ℕ))}
    μ.real (⋃p,bad p)≤exp (-2*t) := by
  classical
  let E := EuclideanSpace ℝ (Fin t)
  let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
  let d (p : GaussianDistanceTest (4*t) t h) := t-p.val.1.card
  let b := (7:ℝ)/2-1-log (7/2)
  let F (p : GaussianDistanceTest (4*t) t h) :=
    {x : Fin (4*t)→E | (fun i=>x (gaussianTestLabels p (.inr i)))∈simultaneousDistanceEvent
      (fun i=>x (gaussianTestLabels p (.inl i))) ((7/2:ℝ)*(d p))}
  have bp : 0≤b := sub_nonneg.mpr (Real.log_le_sub_one_of_pos (by norm_num))
  have hs : 9*(t:ℝ)≤(h:ℝ)^2 := by
    have sq := pow_le_pow_left₀ (by positivity : 0≤3*sqrt (t:ℝ)) size 2
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg t)] at sq
    linarith
  have each (p : GaussianDistanceTest (4*t) t h) : μ.real (F p)≤exp (-(9*(t:ℝ)*b/2)) := by
    have fit := p.property.2.2
    have dim : finrank ℝ E=t := by simp [E]
    have bound := gaussian_selected_distance_batch (E:=E) (gaussianTestLabels p)
      (by rw [dim]; omega) (7/2) (by norm_num)
    simp only [dim] at bound
    apply bound.trans (Real.exp_le_exp.mpr ?_)
    have dh : h≤d p := by dsimp only [d]; omega
    have sc : 9*(t:ℝ)≤(h:ℝ)*(d p) := hs.trans
      (by simpa [pow_two] using mul_le_mul_of_nonneg_left (show (h:ℝ)≤d p by exact_mod_cast dh) (Nat.cast_nonneg h))
    change -((h:ℝ)*(d p)*b/2)≤-(9*(t:ℝ)*b/2)
    nlinarith only [mul_le_mul_of_nonneg_right sc bp]
  have all := sum_le_sum (s:=univ) (fun p _ => each p)
  rw [sum_const,card_univ,nsmul_eq_mul] at all
  have count : (Fintype.card (GaussianDistanceTest (4*t) t h):ℝ) ≤ (2:ℝ)^(4*t)*2^t := by
    exact_mod_cast gaussian_first_test_count (4*t) t h
  apply ((measureReal_iUnion_fintype_le (μ:=μ) F).trans (all.trans
    (mul_le_mul_of_nonneg_right count (exp_pos _).le))).trans
  rw [←pow_add,←show exp (((4*t+t:ℕ):ℝ)*log 2)=(2:ℝ)^(4*t+t) by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)],
    ←Real.exp_add,Real.exp_le_exp]
  push_cast
  have rate : 2≤9*b/2-5*log 2 := gaussian_first_entropy.le
  nlinarith only [mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg t)]

#print axioms sharp_distance_union
end VolumePaper.MultiEnd
