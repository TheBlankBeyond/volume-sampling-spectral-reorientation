import VolumePaper.MultiEndWishartAugmentTransport
import VolumePaper.MultiEndWishartSpectralPresentation
import VolumePaper.MultiEndGaussianSharpCounts

namespace VolumePaper.MultiEnd
open Matrix Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

noncomputable def augmentedTraceBudget (w z H : ℝ) (k : ℕ) : ℝ :=
  let G := (1+z/w)*H
  2+G+(1+2*G)*(4*((w+z)*H)/k)

theorem conditional_gaussian_ridge_augmentation {r k : ℕ} (W : Square r) (ps : W.PosSemidef)
    {w z H : ℝ} (wp : 0<w) (zp : 0<z) (cap : (W+z • (1 : Square r))⁻¹.trace≤H)
    (large : 256≤k) (few : 64*((w+z)*H)≤(k:ℝ)) :
    ENNReal.ofReal (exp (-2*(k:ℝ))/2) ≤ standardArray k r (smallAugmented W (augmentedTraceBudget w z H k)) := by
  classical
  obtain ⟨t,m,e,Q,low,D,S,weak,hq,nn,ds,base,strong⟩ := spectral_cut_presentation W ps wp zp cap
  have fewr : (64:ℝ)*t≤k := by linarith only [weak,few]
  have fewn : 64*t≤k := by exact_mod_cast fewr
  have back : k-t+t=k := Nat.sub_add_cancel (by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  let a := sqrt (k:ℝ)/2
  have ap : 0<a := by dsimp [a]; positivity
  have p := spectral_block_augmentation e Q hq low nn D S ds W base (by norm_num : (0:ℝ)<1) ap
    (gaussian_augmentation_gap large fewn)
  rw [back] at p
  have prob : ENNReal.ofReal (exp (-2*(k:ℝ))/2) ≤
      ENNReal.ofReal (1-exp (-(1^2)/2))^(2*t)*ENNReal.ofReal (1/2) := by
    rw [div_eq_mul_inv,ENNReal.ofReal_mul (exp_pos _).le]
    apply mul_le_mul' _ (by norm_num)
    have c := pow_le_pow_left' (ENNReal.ofReal_le_ofReal chi_joint_rates.1.le) (2*t)
    norm_num only [one_pow] at *
    apply le_trans _ c
    rw [←ENNReal.ofReal_pow (exp_pos _).le,←Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [show (t:ℝ)≤k by exact_mod_cast (show t≤k by omega)]
  apply prob.trans (p.trans (measure_mono ?_))
  intro Z hZ
  change (W+Zᵀ*Z)⁻¹.trace≤_ at hZ ⊢
  apply hZ.trans
  have tb : (t:ℝ)/a^2≤4*((w+z)*H)/k := by
    have eq : a^2=(k:ℝ)/4 := by dsimp [a]; rw [div_pow,sq_sqrt kp.le]; norm_num
    rw [eq,div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ kp.le
    linarith only [weak]
  have Tn := (Matrix.posSemidef_conjTranspose_mul_self S).trace_nonneg
  change 0≤(Sᵀ*S).trace at Tn
  have prod := mul_le_mul (show 1+2*(Sᵀ*S).trace≤1+2*((1+z/w)*H) by linarith only [strong]) tb
    (by positivity : 0≤(t:ℝ)/a^2) (by linarith only [Tn,strong])
  dsimp only [augmentedTraceBudget]
  linarith only [prod,strong]

#print axioms conditional_gaussian_ridge_augmentation
end VolumePaper.MultiEnd
