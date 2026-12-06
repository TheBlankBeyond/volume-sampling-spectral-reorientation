import VolumePaper.MultiEndWishartTrialPower
import VolumePaper.MultiEndWishartIndependentBound
import VolumePaper.MultiEndWishartSmallTraceEvent

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory ProbabilityTheory Matrix VolumePaper.Model
open scoped BigOperators NNReal ENNReal

private noncomputable def nnExp (x : ℝ) : ℝ≥0 := ⟨exp x,(exp_pos _).le⟩

/-- An unconditional probability bound for the actual rectangular iid
Gaussian inverse Gram trace. The interval weights and integer moment
majorants are free deterministic parameters. -/
theorem gaussian_inverse_trace_chernoff (s r : ℕ) (w : Fin r→Fin r→ℝ) (wn : ∀i j,0≤w i j)
    (h t : ℝ) (tn : 0≤t) (p q : Fin r→ℕ)
    (diag : ∀i,t*chiDiagonalFlux w i≤p i) (sup : ∀i,t*chiSuperFlux w i≤q i)
    (room : ∀i,q i≠0→2*(q i:ℝ)<offDF r i.val) :
    standardArray (s+r) r (smallRawTrace (s+r) r h)≤
      ENNReal.ofReal (exp (t*(h-wishartTraceTangent w (chiNominal s r) (offNominal r))+
        ∑i : Fin r,(positiveChiCost (chiDF s r i.val) (p i)+negativeChiCost (offDF r i.val) (q i)))) := by
  let T := wishartTraceTangent w (chiNominal s r) (offNominal r)
  let a := nnExp (t*(h-T))
  let F (i : Fin r) := radialPower (chiDF s r i.val) (t*chiDiagonalFlux w i)
  let G (i : Fin r) := radialPower (offDF r i.val) (-(t*chiSuperFlux w i))
  let D (i : Fin r) := nnExp (positiveChiCost (chiDF s r i.val) (p i))
  let U (i : Fin r) := nnExp (negativeChiCost (offDF r i.val) (q i))
  have mb := independent_chi_product_bound s r F G D U
    (fun i=>by
      have mp : 0<chiDF s r i.val := by dsimp only [chiDF]; omega
      have b := chi_positive_factor_bound mp (mul_nonneg tn (chi_flux_nonneg wn i).1) (diag i)
      convert b using 1
      exact ENNReal.ofReal_coe_nnreal.symm)
    (fun i=>by
      have b := chi_negative_factor_bound (room i) (mul_nonneg tn (chi_flux_nonneg wn i).2) (sup i)
      convert b using 1
      exact ENNReal.ofReal_coe_nnreal.symm)
  rw [gaussian_small_trace_law]
  calc
    _ ≤ independentChiIntegral s r (fun d u=>(a : ℝ≥0∞)*∏i,((F i (d i)*G i (u i) : ℝ≥0) : ℝ≥0∞)) := by
      apply independent_chi_mono_ae
      intro d u dp up
      by_cases bad : rectangularChiStair s r d u ∈ smallRawTrace (s+r) r h
      · rw [Set.indicator_of_mem bad]
        have hr := chi_trial_small_trace dp up w wn tn bad
        change (1 : ℝ≥0∞)≤_
        exact_mod_cast (show (1:ℝ)≤(a:ℝ)*∏i,((F i (d i):ℝ)*(G i (u i):ℝ)) from hr)
      · rw [Set.indicator_of_notMem bad]
        exact zero_le
    _ ≤ (a:ℝ≥0∞)*∏i,((D i*U i : ℝ≥0) : ℝ≥0∞) := by
      rw [independent_chi_integral_const_mul]
      exact mul_le_mul_left' mb _
    _ = _ := by
      rw [←ENNReal.coe_finset_prod,←ENNReal.coe_mul,←ENNReal.ofReal_coe_nnreal]
      congr 1
      push_cast
      dsimp only [a,D,U,nnExp,T]
      rw [Real.exp_add,Real.exp_sum]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [Real.exp_add]
      rfl

#print axioms gaussian_inverse_trace_chernoff
end VolumePaper.MultiEnd

